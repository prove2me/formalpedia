-- Prove2me | Theorems.hex_42.hex_e6.Thm_CityLWE_agreement_machine
-- name    : CityLWE.agreement_machine
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T22:10:57.084654+00:00
-- url     : https://prove2.me/theorems/42e6b761-5d18-5c25-a24a-44e4e0d5e009
-- title:
--   Agreement test is a valid polynomial-time adversary
-- statement:
--   Let the prime modulus $q(n)$ be unary polynomial-time computable and polynomially bounded, let $m(n)$ be a unary polynomial-time sample count, and let $S$ be a valid search adversary. Then $n\mapsto 2m(n)$ is a unary polynomial-time sample count, and there are a mask length $L(n)$ with $q(n)^n\,2^n\le 2^{L(n)}$ and a valid (uniform, polynomial-time) decision adversary $D$ whose acceptance probability on every law of transcripts with $2m(n)$ samples equals that of the two-block masked agreement test built from $S$, with $2p_S(n)+2L(n)$ coins:
--   $$\Pr[D\text{ accepts}]=\mathrm{acc}^{\mathrm{agree}}_{q(n),n,m(n),p_S(n),L(n)}(S)\quad\text{for every }n\text{ and every input law.}$$
--
--   This is the implementation half of the reduction from decision LWE to search LWE: the agreement test is realized by one uniform polynomial-time machine that calls the solver's step function twice.
-- source:
--   Oded Regev, On Lattices, Learning with Errors, Random Linear Codes, and Cryptography, JACM 56(6), 2009, Section 4. https://cims.nyu.edu/~regev/papers/qcrypto.pdf Child of CityLWE.agreement_test_advantage (mission Cryptology City I).

import Definitions.hex_ff.hex_05.Def_CityLWE_AgreementTest
open QAlgorithms.Complexity PPSLattice

namespace CityLWE
theorem agreement_machine (q : ℕ → ℕ)
    (hq_time : PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (q n)))
    (hq_prime : ∀ n, (q n).Prime)
    (hq_poly : ∃ c k : ℕ, ∀ n, q n ≤ c * (n + 1) ^ k)
    (m : ℕ → ℕ) (hm : PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (m n)))
    (S : RestrictedDec.Adversary) (hS : S.Valid) :
    PolyTimeOn (fun n : ℕ => encNat n) (fun n => encNat (m n + m n)) ∧
    ∃ L : ℕ → ℕ, (∀ n, q n ^ n * 2 ^ n ≤ 2 ^ L n) ∧
    ∃ D : RestrictedDec.Adversary, D.Valid ∧
      ∀ n (views : PMF (Transcript (q n) n (m n + m n))),
        decisionAccept (q n) n (m n + m n) n D views =
          agreeAccept (q n) n (m n) (S.p.eval n) (L n) S.f views := by sorry
end CityLWE
