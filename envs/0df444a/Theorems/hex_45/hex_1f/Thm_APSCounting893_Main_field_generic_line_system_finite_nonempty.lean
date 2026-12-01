-- Prove2me | Theorems.hex_45.hex_1f.Thm_APSCounting893_Main_field_generic_line_system_finite_nonempty
-- name    : APSCounting893.Main.field_generic_line_system_finite_nonempty
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T23:56:14.606159+00:00
-- url     : https://prove2.me/theorems/451fb193-0c7a-5267-a0e3-b05491449f2d
-- title:
--   Finite nonempty actual square line system over the algebraic Laurent closure
-- statement:
--   Let $K$ be algebraically closed in arbitrary characteristic, let $E=\overline{K((t))}$ carry fixed extended valuation data, and let $F:K^n\to K^{n+1}$ and the normalization, finite open family, and direction $\alpha$ satisfy the hypotheses of Sections 4.1–4.2. Then the actual square system
--   $$
--   y_i-F_i(x)=0\quad(1\le i\le n+1),\qquad
--   y_j-c_jy_{n+1}-\alpha_j t=0\quad(1\le j\le n)
--   $$
--   has a finite, nonempty solution set in $E^{2n+1}$. The formal equations are the specified polynomials over $K[t]$, evaluated under the actual canonical parameter embedding. This is the finite generic-fiber assertion following equations (4.1), in the algebraic Laurent closure required by Remark 6.7.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, equations (4.1) and the following paragraph, printed p. 17, Proposition 4.5, printed p. 18, and Remark 6.7, printed p. 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf.

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
set_option autoImplicit false
open APSCounting893.Main MvPolynomial

theorem APSCounting893.Main.field_generic_line_system_finite_nonempty
    (K : Type) [Field K] [IsAlgClosed K] (V : LaurentValuationData K)
    (F : FieldGeometry.ReducedMap K) (D : FieldGeometry.LineData F) :
    {z : Affine (AlgebraicLaurentField K) (F.n+(F.n+1)) |
      ∀ i, eval₂ (V.ring.subtype.comp V.polynomialMap) z
        (FieldGeometry.affineLineEquations F.toRawMap D.c D.alpha i) = 0}.Finite ∧
    {z : Affine (AlgebraicLaurentField K) (F.n+(F.n+1)) |
      ∀ i, eval₂ (V.ring.subtype.comp V.polynomialMap) z
        (FieldGeometry.affineLineEquations F.toRawMap D.c D.alpha i) = 0}.Nonempty := by sorry
