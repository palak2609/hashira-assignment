import java.io.*;
import java.math.BigInteger;
import java.util.*;
import java.util.regex.Matcher;
import java.util.regex.Pattern;

public class HashiraPolynomialReconstruction {

    // ===== Fraction with BigInteger (exact arithmetic) =====
    static final class Fraction {
        BigInteger num; // numerator
        BigInteger den; // denominator (always > 0)

        Fraction(BigInteger n, BigInteger d) {
            if (d.signum() == 0) throw new ArithmeticException("Zero denominator");
            if (d.signum() < 0) { n = n.negate(); d = d.negate(); }
            BigInteger g = n.gcd(d);
            if (!g.equals(BigInteger.ONE)) { n = n.divide(g); d = d.divide(g); }
            this.num = n; this.den = d;
        }

        static Fraction of(long x) { return new Fraction(BigInteger.valueOf(x), BigInteger.ONE); }
        static Fraction of(BigInteger x) { return new Fraction(x, BigInteger.ONE); }
        static Fraction zero() { return new Fraction(BigInteger.ZERO, BigInteger.ONE); }
        static Fraction one() { return new Fraction(BigInteger.ONE, BigInteger.ONE); }

        Fraction add(Fraction o) {
            BigInteger n = this.num.multiply(o.den).add(o.num.multiply(this.den));
            BigInteger d = this.den.multiply(o.den);
            return new Fraction(n, d);
        }
        Fraction sub(Fraction o) {
            BigInteger n = this.num.multiply(o.den).subtract(o.num.multiply(this.den));
            BigInteger d = this.den.multiply(o.den);
            return new Fraction(n, d);
        }
        Fraction mul(Fraction o) {
            return new Fraction(this.num.multiply(o.num), this.den.multiply(o.den));
        }
        Fraction mul(BigInteger k) { return new Fraction(this.num.multiply(k), this.den); }
        Fraction div(Fraction o) {
            return new Fraction(this.num.multiply(o.den), this.den.multiply(o.num));
        }
        Fraction neg() { return new Fraction(this.num.negate(), this.den); }

        boolean isInteger() { return den.equals(BigInteger.ONE); }

        @Override public String toString() {
            return isInteger() ? num.toString() : (num.toString() + "/" + den.toString());
        }

        @Override public boolean equals(Object obj) {
            if (!(obj instanceof Fraction)) return false;
            Fraction o = (Fraction) obj;
            return this.num.equals(o.num) && this.den.equals(o.den);
        }
    }

    // ===== Point (x, y) =====
    static final class Point {
        BigInteger x;
        BigInteger y;
        Point(BigInteger x, BigInteger y) { this.x = x; this.y = y; }
    }

    // ===== Parse JSON (no external libs): extract n, k, and all points =====
    static final Pattern P_N = Pattern.compile("\"n\"\\s*:\\s*(\\d+)");
    static final Pattern P_K = Pattern.compile("\"k\"\\s*:\\s*(\\d+)");
    static final Pattern P_POINT = Pattern.compile(
            "\"(\\d+)\"\\s*:\\s*\\{\\s*\"base\"\\s*:\\s*\"(\\d+)\"\\s*,\\s*\"value\"\\s*:\\s*\"([0-9A-Za-z]+)\"\\s*\\}");

    static class ParsedInput {
        int n, k;
        List<Point> points = new ArrayList<>();
    }

    static ParsedInput parseJson(String json) {
        ParsedInput pi = new ParsedInput();

        Matcher mn = P_N.matcher(json);
        if (mn.find()) pi.n = Integer.parseInt(mn.group(1));
        else throw new RuntimeException("Missing n");

        Matcher mk = P_K.matcher(json);
        if (mk.find()) pi.k = Integer.parseInt(mk.group(1));
        else throw new RuntimeException("Missing k");

        Matcher mp = P_POINT.matcher(json);
        while (mp.find()) {
            String keyStr = mp.group(1);
            String baseStr = mp.group(2);
            String valStr = mp.group(3);

            BigInteger x = new BigInteger(keyStr); // x from the property name
            int base = Integer.parseInt(baseStr);
            // y from the value string in given base (supports 2..36)
            BigInteger y = new BigInteger(valStr, base);

            pi.points.add(new Point(x, y));
        }
        if (pi.points.size() < pi.k)
            throw new RuntimeException("Not enough points to reconstruct: have " + pi.points.size() + ", need k=" + pi.k);

        // sort by x (helps with stable subset selection)
        pi.points.sort(Comparator.comparing(p -> p.x));
        return pi;
    }

    // ===== Lagrange interpolation at x=0 (compute secret P(0)) =====
    static Fraction secretAtZero(List<Point> ptsK) {
        int k = ptsK.size();
        Fraction sum = Fraction.zero();
        for (int i = 0; i < k; i++) {
            BigInteger xi = ptsK.get(i).x;
            BigInteger yi = ptsK.get(i).y;
            BigInteger num = BigInteger.ONE;  // product of (-xj)
            BigInteger den = BigInteger.ONE;  // product of (xi - xj)
            for (int j = 0; j < k; j++) if (j != i) {
                BigInteger xj = ptsK.get(j).x;
                num = num.multiply(xj.negate());         // (-xj)
                den = den.multiply(xi.subtract(xj));     // (xi - xj)
            }
            Fraction term = new Fraction(yi.multiply(num), den);
            sum = sum.add(term);
        }
        return sum;
    }

    // ===== Build full coefficients a0..am via Lagrange expansion =====
    // Using: sum_i [ yi * (prod_{j!=i} (x - xj)) / (prod_{j!=i} (xi - xj)) ]
    static Fraction[] coefficients(List<Point> ptsK) {
        int k = ptsK.size();
        int m = k - 1;

        Fraction[] acc = new Fraction[m + 1];
        Arrays.setAll(acc, idx -> Fraction.zero());

        for (int i = 0; i < k; i++) {
            BigInteger xi = ptsK.get(i).x;
            BigInteger yi = ptsK.get(i).y;

            // numerator poly: prod_{j!=i} (x - xj)
            Fraction[] poly = new Fraction[1];
            poly[0] = Fraction.one(); // constant 1

            BigInteger denom = BigInteger.ONE; // prod_{j!=i} (xi - xj)

            for (int j = 0; j < k; j++) if (j != i) {
                BigInteger xj = ptsK.get(j).x;

                // multiply poly by (x - xj)
                Fraction[] next = new Fraction[poly.length + 1];
                Arrays.setAll(next, idx -> Fraction.zero());

                for (int t = 0; t < poly.length; t++) {
                    // constant term part: * (-xj)
                    next[t] = next[t].add(poly[t].mul(xj.negate()));
                    // x^1 shift part
                    next[t + 1] = next[t + 1].add(poly[t]);
                }
                poly = next;

                denom = denom.multiply(xi.subtract(xj));
            }

            // scale by yi / denom
            Fraction scale = new Fraction(yi, denom);
            for (int d = 0; d < poly.length; d++) {
                acc[d] = acc[d].add(poly[d].mul(scale));
            }
        }
        return acc; // a0..am
    }

    // ===== Evaluate polynomial with Fraction coefficients at integer x =====
    static Fraction evalFracPoly(Fraction[] a, BigInteger x) {
        Fraction acc = Fraction.zero();
        Fraction xp = Fraction.one(); // x^0
        for (Fraction coef : a) {
            acc = acc.add(coef.mul(xp));
            xp = xp.mul(x); // multiply as fraction (x is integer => Fraction.of(x))
        }
        return acc;
    }

    // ===== Utility: choose first k points; optionally you can brute force other k-subsets if you suspect noise =====
    static List<Point> chooseK(List<Point> all, int k) {
        return new ArrayList<>(all.subList(0, k));
    }

    // ===== Main =====
    public static void main(String[] args) throws Exception {
    if (args.length == 0) {
        System.out.println("Usage: java HashiraPolynomialReconstruction <input.json>");
        return;
    }

    // 1) Read JSON from the file path given as argument
    String json = new String(java.nio.file.Files.readAllBytes(
            java.nio.file.Paths.get(args[0])
    ));

    // 2) Parse
    ParsedInput pi = parseJson(json);
    int k = pi.k;
    int m = k - 1;

    // 3) Pick k points (first k, sorted by x)
    List<Point> ptsK = chooseK(pi.points, k);

    // 4) Compute secret P(0)
    Fraction secret = secretAtZero(ptsK);

    // 5) Compute all coefficients a0..am
    Fraction[] coeffs = coefficients(ptsK);

    // 6) Verify against all n points
    int ok = 0;
    for (Point p : pi.points) {
        Fraction val = evalFracPoly(coeffs, p.x);
        if (val.equals(Fraction.of(p.y))) ok++;
    }

    // 7) Print result
    System.out.println("k = " + k + ", degree m = " + m);
    System.out.println("Chosen k points (x, y_dec):");
    for (Point p : ptsK) {
        System.out.println("  (" + p.x + ", " + p.y + ")");
    }

    System.out.println("\nP(0) (secret) = " + secret);
    System.out.println("Coefficients a0..a" + m + " (lowest degree first):");
    for (int i = 0; i < coeffs.length; i++) {
        System.out.println("  a" + i + " = " + coeffs[i]);
    }

    System.out.println("\nVerification: matched " + ok + " / " + pi.points.size() + " points");
    if (ok != pi.points.size()) {
        System.out.println("Note: If there are noisy points, try other k-subsets and pick the polynomial that matches the most points.");
    }
}

    }

