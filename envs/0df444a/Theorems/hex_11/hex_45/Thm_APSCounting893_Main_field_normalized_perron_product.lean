-- Prove2me | Theorems.hex_11.hex_45.Thm_APSCounting893_Main_field_normalized_perron_product
-- name    : APSCounting893.Main.field_normalized_perron_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:16:12.183257+00:00
-- url     : https://prove2.me/theorems/1145e02e-4a34-534c-be7a-5ebcbc474b3d
-- title:
--   Bounded Perron relations after normalization in arbitrary characteristic
-- statement:
--   Let $K$ be algebraically closed in arbitrary characteristic, let $F:K^n\to K^{n+1}$ have coordinate degrees at most $d\ge2$ and image closure of dimension $n\ge1$, and let $\pi_c$ be a finite surjective prescribed linear normalization of that closure. Set $\beta=\pi_c\circ F$. There are polynomials $Q_i(U,T)\in K[U_1,\ldots,U_n][T]$ with positive degree in $T$ such that
--   $$
--   Q_i(\beta(x),x_i)=0.
--   $$
--   Their leading coefficients have a nonzero product $b(U)$ satisfying
--   $$
--   b=\prod_{i=1}^n\operatorname{LC}_T Q_i,\qquad b\ne0,\qquad \deg b\le n d^n.
--   $$
--   This is the exceptional polynomial used to restrict the graph projection to a finite family in Proposition 4.1. The coordinate map and normalization are actual polynomial maps, and no separability assumption is imposed.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 4.1, printed p. 16, paragraph preceding Proposition 4.1 (Perron relations and product b of their leading coefficients), and Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf.

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
set_option autoImplicit false
open APSCounting893.Main MvPolynomial

theorem APSCounting893.Main.field_normalized_perron_product (K : Type) [Field K] [IsAlgClosed K] (F : FieldGeometry.ReducedMap K) (c : Affine K F.n)
    (hc : FieldGeometry.IsNormalization (imageClosure F.F) c) :
    ∃ (p : Fin F.n → Polynomial (Polynomials K F.n)) (b : Polynomials K F.n),
      b = ∏ i, (p i).leadingCoeff ∧ b ≠ 0 ∧ b.totalDegree ≤ F.n * F.d ^ F.n ∧
      (∀ i, 0 < (p i).natDegree) ∧
      (∀ i x, Polynomial.eval (x i) ((p i).map (eval (evaluate (FieldGeometry.betaPolynomials F c) x))) = 0) := by sorry
