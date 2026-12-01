-- Prove2me | Theorems.hex_36.hex_2a.Thm_APSCounting893_Main_finite_zero_resultant_factorization
-- name    : APSCounting893.Main.finite_zero_resultant_factorization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T22:53:07.305294+00:00
-- url     : https://prove2.me/theorems/362a74dc-08c8-523d-a1b0-4333bc947333
-- title:
--   Actual resultant factorization over a finite affine zero set
-- statement:
--   Let $K$ be algebraically closed, and let $f_1,\ldots,f_N\in K[x_1,\ldots,x_N]$, with $N\ge1$, have the actual finite common zero set $Z$. Choose positive exponents $d_i\ge\deg(f_i)$ and a linear form $\ell(z)=\sum_j\lambda_jz_j$.
--
--   Homogenize $f_i$ to degree $d_i$ and form
--   $$
--   G_i(t,X)=f_i^{\mathrm{hom}}(X)+tX_i^{d_i},\qquad
--   H_{w,T}(X)=TX_0^2-X_0\sum_j\lambda_jX_j+\sum_jw^jX_j^2.
--   $$
--   For the actual normalized homogeneous resultant
--   $$
--   R(t,w,T)=\operatorname{Res}(G_1(t),\ldots,G_N(t),H_{w,T}),
--   $$
--   there are $a\in K^\times$ and positive integer multiplicities $M_z$ for every $z\in Z$ such that
--   $$
--   \operatorname{TC}_w\operatorname{TC}_t R
--   =a\prod_{z\in Z}(T-\ell(z))^{M_z}.
--   $$
--
--   The parameter $t$ plays the role of the monomial perturbation parameter. All factors are indexed by actual original affine zeros, and every multiplicity is positive. The formula holds in arbitrary characteristic, including inseparable cases.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Lemma 5.2 and equation (5.4), printed pp. 21–22, and Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is the finite affine zero-set factorization after the perturbation and infinity-filter extractions. Its isolated-point coverage input is Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Definition 4.5 and Lemma 4.6, printed p. 25 (PDF p. 27), https://arxiv.org/abs/2602.17904.

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
set_option autoImplicit false
open APSCounting893.Main MvPolynomial

theorem APSCounting893.Main.finite_zero_resultant_factorization (K : Type) [Field K] [IsAlgClosed K] :
    ∀ (n : ℕ) (f : Fin (n+1) → MvPolynomial (Fin (n+1)) K)
      (d : Fin (n+1) → ℕ) (hd : ∀ i, 0 < d i)
      (hDegree : ∀ i, (f i).totalDegree ≤ d i)
      (Z : Finset (Fin (n+1) → K))
      (hZ : (Z : Set _) = {z | ∀ i, eval z (f i) = 0})
      (lam : Fin (n+1) → K),
    ∃ (M : (Fin (n+1) → K) → ℕ) (a : K), a ≠ 0 ∧
      (∀ z ∈ Z, 0 < M z) ∧
      trailingCoefficient (0 : Fin 2)
        (homogeneousResultant (Fin.lastCases 2 d)
            (Fin.lastCases (MvPolynomial.map
              (Polynomial.C : MvPolynomial (Fin 2) K →+* Polynomial (MvPolynomial (Fin 2) K))
              (MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) * MvPolynomial.X (0 : Fin (n+1+1)) ^ 2 -
              MvPolynomial.X 0 * (∑ j : Fin (n+1), MvPolynomial.C (MvPolynomial.C (lam j)) * MvPolynomial.X j.succ) +
              ∑ j : Fin (n+1), MvPolynomial.C (MvPolynomial.X (0 : Fin 2) ^ (j.val+1)) * MvPolynomial.X j.succ ^ 2))
              (fun i => MvPolynomial.map (Polynomial.mapRingHom
                (MvPolynomial.C : K →+* MvPolynomial (Fin 2) K)) (homogenizeAll (d i) (MvPolynomial.map Polynomial.C (f i)) +
                  MvPolynomial.C Polynomial.X * MvPolynomial.X i.succ ^ d i)))).trailingCoeff =
        (C a : MvPolynomial (Fin 2) K) *
          ∏ z ∈ Z, (X 1 - C (∑ j : Fin (n+1), lam j * z j)) ^ M z := by sorry
