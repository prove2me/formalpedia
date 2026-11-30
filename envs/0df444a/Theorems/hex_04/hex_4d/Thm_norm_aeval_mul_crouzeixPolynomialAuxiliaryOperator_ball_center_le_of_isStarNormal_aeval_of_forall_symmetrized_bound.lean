-- Prove2me | Theorems.hex_04.hex_4d.Thm_norm_aeval_mul_crouzeixPolynomialAuxiliaryOperator_ball_center_le_of_isStarNormal_aeval_of_forall_symmetrized_bound
-- name    : norm_aeval_mul_crouzeixPolynomialAuxiliaryOperator_ball_center_le_of_isStarNormal_aeval_of_forall_symmetrized_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T14:49:33.362816+00:00
-- url     : https://prove2.me/theorems/044dd3cb-f0e1-5f1e-8d4f-268a4d11953b
-- title:
--   norm aeval mul crouzeix Polynomial Auxiliary Operator ball center le of is Star Normal aeval of forall symmetrized bound: norm aeval mul crouzeix Polynomial Auxiliary Operator ball center le of is Sta
-- statement:
--   Universal sharp symmetrization on an enclosing circle implies the literal
--   sharp auxiliary product bound for every polynomial whose individual value
--   `p(A)` is star-normal.  The ambient operator need not be star-normal.
--
--   Source: https://github.com/savarin/lean-operator-theory/blob/6f90bb7e6b056b54f56005e0416d77d6d7c2a478/Operator/Crouzeix/NormalProductSymmetrized.lean#L1211-L1242
-- source:
--   https://github.com/savarin/lean-operator-theory/blob/6f90bb7e6b056b54f56005e0416d77d6d7c2a478/Operator/Crouzeix/NormalProductSymmetrized.lean#L1211-L1242

import Definitions.hex_22.hex_98.Def_Operator_Crouzeix_ConvexRunge
import Definitions.hex_a2.hex_b9.Def_Operator_Crouzeix_NormalProduct
import Definitions.hex_7c.hex_59.Def_Operator_Crouzeix_SmoothSupportDomain
import Definitions.hex_5b.hex_3d.Def_Operator_NumericalRange_Convex
import Definitions.hex_ad.hex_bc.Def_Operator_NumericalRange_Nonempty
import Definitions.hex_2d.hex_68.Def_Operator_Crouzeix_NormalProductSymmetrized
set_option autoImplicit false
open Complex Polynomial Set
open scoped InnerProductSpace Pointwise
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

theorem norm_aeval_mul_crouzeixPolynomialAuxiliaryOperator_ball_center_le_of_isStarNormal_aeval_of_forall_symmetrized_bound
    (A : E →L[ℂ] E) (c : ℂ) {R : ℝ}
    (hA : ‖A - c • (1 : E →L[ℂ] E)‖ < R)
    (hsymm : ∀ q : Polynomial ℂ,
      ‖Polynomial.aeval A q +
          star (crouzeixPolynomialAuxiliaryOperator A
            (SmoothJordanDomain.ball c R
              ((norm_nonneg (A - c • 1)).trans_lt hA)) q)‖ ≤
        2 * polynomialSupNorm q (closure (numericalRange A)))
    (p : Polynomial ℂ) [IsStarNormal (Polynomial.aeval A p)] :
    ‖Polynomial.aeval A p *
        crouzeixPolynomialAuxiliaryOperator A
          (SmoothJordanDomain.ball c R
            ((norm_nonneg (A - c • 1)).trans_lt hA)) p‖ ≤
      polynomialSupNorm p (closure (numericalRange A)) ^ 2 := by sorry
