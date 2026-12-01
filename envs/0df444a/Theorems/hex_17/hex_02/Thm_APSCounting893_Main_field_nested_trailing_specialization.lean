-- Prove2me | Theorems.hex_17.hex_02.Thm_APSCounting893_Main_field_nested_trailing_specialization
-- name    : APSCounting893.Main.field_nested_trailing_specialization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T01:09:57.231081+00:00
-- url     : https://prove2.me/theorems/1702257f-f54a-5404-b36e-7700c2356dc9
-- title:
--   Nested trailing specialization stability in arbitrary characteristic
-- statement:
--   Let $K$ be an infinite field of any characteristic, and let
--   $$
--   R(\Theta,t_1,\ldots,t_k,T)\in K[\Theta,t_1,\ldots,t_k,T]
--   $$
--   be nonzero of total degree at most $D$. There are nonzero polynomials $A_1,\ldots,A_k\in K[\Theta]$, each of degree at most $D$, such that for any commutative target ring $L$, coefficient homomorphism $\phi:K\to L$ and parameter tuple $\theta$, nonvanishing of all $\phi(A_i)(\theta)$ implies
--   $$
--   \phi\!\left(\operatorname{TC}_{t_k}\cdots\operatorname{TC}_{t_1}R\right)(\theta,T)
--   =\operatorname{TC}_{t_k}\cdots\operatorname{TC}_{t_1}
--     \bigl(\phi(R)(\theta,t_1,\ldots,t_k,T)\bigr).
--   $$
--   This is Lemma 6.2 over an arbitrary infinite coefficient field. In particular it applies over algebraically closed fields in positive characteristic, with parameters sampled from finite subsets. The exceptional polynomials are witnesses for correctness and need not be computed by the algorithm.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Lemma 6.2, printed pp. 24–25, and the finite-field extension of the construction in Remark 6.7, printed p. 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
set_option autoImplicit false
open APSCounting893.Main MvPolynomial

theorem APSCounting893.Main.field_nested_trailing_specialization
    (K : Type) [Field K] [Infinite K] (s k D : ℕ)
    (R : MvPolynomial (Fin (s+(k+1))) K) (hR : R ≠ 0) (hDegree : R.totalDegree ≤ D) :
    ∃ A : Fin k → MvPolynomial (Fin s) K,
      (∀ i,A i ≠ 0 ∧ (A i).totalDegree ≤ D) ∧
      ∀ (L : Type) [CommRing L] (phi : K →+* L) (theta : Fin s → L),
        (∀ i,eval₂ phi theta (A i) ≠ 0) →
        (MvPolynomial.eval₂Hom (MvPolynomial.C.comp phi)
          (Fin.addCases (fun i => MvPolynomial.C (theta i)) MvPolynomial.X))
          (nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc.natAdd s)) R) =
        nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc))
          ((MvPolynomial.eval₂Hom (MvPolynomial.C.comp phi)
          (Fin.addCases (fun i => MvPolynomial.C (theta i)) MvPolynomial.X)) R) := by sorry
