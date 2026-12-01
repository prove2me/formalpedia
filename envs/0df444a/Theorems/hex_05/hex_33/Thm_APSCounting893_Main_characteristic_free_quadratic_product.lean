-- Prove2me | Theorems.hex_05.hex_33.Thm_APSCounting893_Main_characteristic_free_quadratic_product
-- name    : APSCounting893.Main.characteristic_free_quadratic_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T20:06:37.909204+00:00
-- url     : https://prove2.me/theorems/05336eba-af3b-5024-8bfb-1f98d1c4318e
-- title:
--   Characteristic-free quadratic resultant factorization with positive multiplicities
-- statement:
--   Let K be an algebraically closed field, and let G_1,...,G_n be homogeneous forms of positive degrees in n+1 variables. Suppose their common projective zeros have no point on $z_0=0$, and their affine solutions on $z_0=1$ form exactly a finite set S. There are a nonzero scalar c in K and positive integers $M_x$ for x in S such that, for every commutative K-algebra A and every homogeneous quadratic form H over A,
--   $$
--   \operatorname{Res}(\overline G_1,\ldots,\overline G_n,H)
--   =\overline c\prod_{x\in S}H(1,\overline x)^{M_x}.
--   $$
--   The bars denote the coefficient map from K to A. The scalar and exponents are fixed before A and H, and the resultant is the actual normalized universal integer resultant. No characteristic or separability restriction is imposed. Positive multiplicities preserve zero detection even when geometric roots are not simple; this is the finite affine product step underlying the perturbation factorization used for APS.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Section 5, equation (5.2), Lemma 5.2, and Remark 6.7, printed pp. 21–22, 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Finite affine product component of the resultant factorization; see Andrews–Garg–Schost, arXiv:2602.17904, Theorem 4.3 (Poisson formula) and Lemma 4.7, printed pp. 23, 25, https://arxiv.org/pdf/2602.17904.

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Mathlib.RingTheory.MvPolynomial.Homogeneous
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.characteristic_free_quadratic_product {K : Type} [Field K] [IsAlgClosed K]
    {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i,0<d i)
    (G : Fin n → MvPolynomial (Fin (n+1)) K)
    (hG : ∀ i,(G i).IsHomogeneous (d i))
    (hNoInfinity : ∀ z : Fin (n+1) → K,z 0=0 →
      (∀ i,MvPolynomial.eval z (G i)=0) → z=0)
    (S : Finset (Fin n → K))
    (hS : (S:Set _)={x | ∀ i,MvPolynomial.eval (Fin.cons 1 x) (G i)=0}) :
    ∃ (mu : (Fin n → K) → ℕ) (c : K),c≠0 ∧ (∀ x∈S,0 < mu x) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A]
        (H : MvPolynomial (Fin (n+1)) A),H.IsHomogeneous 2 →
        homogeneousResultant (Fin.lastCases 2 d)
          (Fin.lastCases H (fun i=>MvPolynomial.map (algebraMap K A) (G i)))=
        algebraMap K A c * ∏ x∈S,
          (MvPolynomial.eval (fun j=>algebraMap K A ((Fin.cons (1:K) x : Fin (n+1) → K) j)) H)^mu x := by sorry
