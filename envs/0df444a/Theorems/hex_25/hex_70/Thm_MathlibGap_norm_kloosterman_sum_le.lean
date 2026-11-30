-- Prove2me | Theorems.hex_25.hex_70.Thm_MathlibGap_norm_kloosterman_sum_le
-- name    : MathlibGap.norm_kloosterman_sum_le
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-27T18:53:47.11912+00:00
-- url     : https://prove2.me/theorems/2570b101-66b6-44c0-9eef-93e02afbde55
-- title:
--   Kloosterman's bound for every modulus: $|S(m,n;c)|\le\kappa(c)\,c^{3/4}(m,n,c)^{1/4}$
-- statement:
--   For an integer $c\ge1$ and integers $m,n$, the Kloosterman sum is
--   $$S(m,n;c)=\sum_{x\in(\mathbb Z/c\mathbb Z)^\times}e\Big(\frac{mx+n\bar x}{c}\Big),$$
--   where $e(x)=e^{2\pi ix}$ and $\bar x$ is the inverse of $x$ modulo $c$. Let $\omega(c)$ be the number of distinct prime factors of $c$, let
--   $$\operatorname{sq}(c)=\prod_{p^2\mid c}p^{v_p(c)}$$
--   be the squarefull part of $c$, and put $\kappa(c)=3^{\omega(c)/4}\operatorname{sq}(c)^{1/4}$. Then
--   $$|S(m,n;c)|\le\kappa(c)\,c^{3/4}\,\gcd(m,n,c)^{1/4}.$$
--
--   For squarefree $c$ this is Kloosterman's classical $c^{3/4+\varepsilon}$ bound with the explicit loss $3^{\omega(c)/4}$. Prime moduli use $|S(m,n;p)|^4\le3p^3$ when $p\nmid(m,n)$, coprime moduli split by twisted multiplicativity, and higher prime powers use the trivial bound $|S|\le\varphi(c)$. In Lean, $e(x/c)$ is `ZMod.stdAddChar` on `ZMod c`, written as in `ZMod.norm_kloosterman_sum_pow_four_le`, and $\kappa(c)$ is written out in full.
-- source:
--   H. D. Kloosterman, On the representation of numbers in the form ax^2+by^2+cz^2+dt^2, Acta Math. 49 (1926), 407-464 (the fourth-moment bound at primes), extended to every modulus by twisted multiplicativity. Built on the platform theorems ZMod.norm_kloosterman_sum_pow_four_le (7d546b74) and ZMod.kloosterman_sum_crt (5ab331bd). Formalized for Prove2Me, Lindelöf hypothesis mission, milestone 17 (fourth moment of zeta).

import Mathlib

namespace MathlibGap

theorem norm_kloosterman_sum_le (c : ℕ) [NeZero c] (m n : ℤ) :
    ‖∑ x : (ZMod c)ˣ,
        ZMod.stdAddChar ((m : ZMod c) * (x : ZMod c) + (n : ZMod c) * (x : ZMod c)⁻¹)‖ ≤
      (3 : ℝ) ^ ((c.primeFactors.card : ℝ) / 4) *
        ((∏ p ∈ c.primeFactors.filter (fun p => 2 ≤ c.factorization p),
            p ^ c.factorization p : ℕ) : ℝ) ^ (1 / 4 : ℝ) *
        (c : ℝ) ^ (3 / 4 : ℝ) * (Nat.gcd (Int.gcd m n) c : ℝ) ^ (1 / 4 : ℝ) := by sorry

end MathlibGap
