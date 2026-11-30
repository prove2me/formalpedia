-- Prove2me | Theorems.hex_1d.hex_98.Thm_CityLWE_recovery_machine
-- name    : CityLWE.recovery_machine
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T22:58:35.423132+00:00
-- url     : https://prove2.me/theorems/1d98ac2d-f65f-5925-9b67-9183d330a2bb
-- title:
--   The recovery algorithm is one polynomial-time adversary activation
-- statement:
--   Let $q:\mathbb N\to\mathbb N$ be unary polynomial-time computable, with $q(n)$ prime and $q(n)\le c(n+1)^k$ for constants $c,k$. Let $m$ be a unary polynomial-time sample schedule, let $D$ be a valid (uniform polynomial-time) distinguisher, and let $a\in\mathbb N$. Then there exist $T,L_b,Q_s,P_{\mathrm{tot}}:\mathbb N\to\mathbb N$ and a valid search adversary $S$ with the following properties.
--   - The schedule $n\mapsto T(n)\,m(n)$ is unary polynomial-time.
--   - For every $n$:
--     - $q(n)\le Q_s(n)$;
--     - $16\,n^a m(n)q(n)\le 2^{L_b(n)}$;
--     - $128\,(nq(n)+1)\,n^{2a}\le T(n)$;
--     - $(nQ_s(n)+1)\,T(n)\,(m(n)L_b(n)+p_D(n))\le P_{\mathrm{tot}}(n)$.
--   - For every $n$ and every error law $\chi$ on $\mathbb Z_{q(n)}$:
--   $$\Pr\bigl[S \text{ recovers } s \text{ from } T(n)m(n) \text{ samples}\bigr]=\mathrm{recoverProb}\bigl(q(n),n,m(n),T(n),L_b(n),Q_s(n),n^a,D,P_{\mathrm{tot}}(n),\chi\bigr).$$
--
--   In words, the coordinate-guessing recovery algorithm with weight $W=n^a$ is implemented by a single activation of a uniform polynomial-time adversary, with polynomially many samples and coins. This is the machine half of the search-to-decision reduction.
-- source:
--   Oded Regev, On Lattices, Learning with Errors, Random Linear Codes, and Cryptography, JACM 56(6), 2009, Lemma 4.2. https://cims.nyu.edu/~regev/papers/qcrypto.pdf Child of CityLWE.searchHard_implies_decisionHard (mission Cryptology City I).

import Definitions.hex_4f.hex_e8.Def_CityLWE_RecoveryTest
open QAlgorithms.Complexity PPSLattice

namespace CityLWE
theorem recovery_machine (q : ℕ → ℕ)
    (hq_time : PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (q n)))
    (hq_prime : ∀ n, (q n).Prime)
    (hq_poly : ∃ c k : ℕ, ∀ n, q n ≤ c * (n + 1) ^ k)
    (m : ℕ → ℕ) (hm : PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (m n)))
    (D : RestrictedDec.Adversary) (hD : D.Valid) (a : ℕ) :
    ∃ T Lb Qs Ptot : ℕ → ℕ,
      PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (T n * m n)) ∧
      (∀ n, q n ≤ Qs n ∧ 16 * n ^ a * m n * q n ≤ 2 ^ Lb n ∧
        128 * (n * q n + 1) * (n ^ a) ^ 2 ≤ T n ∧
        (n * Qs n + 1) * T n * (m n * Lb n + D.p.eval n) ≤ Ptot n) ∧
      ∃ S : RestrictedDec.Adversary, S.Valid ∧
        ∀ n (χ : PMF (ZMod (q n))),
          searchProb (q n) n (T n * m n) n χ S =
            recoverProb (q n) n (m n) (T n) (Lb n) (Qs n) (n ^ a) D (Ptot n) χ := by sorry
end CityLWE
