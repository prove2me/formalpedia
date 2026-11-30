-- Prove2me | solution 1 for norm_aeval_add_star_crouzeixPolynomialAuxiliaryOperator_le_two_mul_polynomialSupNorm_frontier_of_cauchy_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:41:49.907593+00:00
-- url     : https://prove2.me/submissions/9b8bea8b-28c5-4b86-b55c-6e41eac7309e

import Definitions.hex_ee.hex_68.Def_Operator_Crouzeix_ApproximationSupNorm
import Definitions.hex_1b.hex_7e.Def_Operator_Crouzeix_DoubleLayer
import Definitions.hex_8f.hex_f5.Def_Operator_Crouzeix_DoubleLayerIntegral
import Definitions.hex_af.hex_65.Def_Operator_Crouzeix_PositiveIntegral
import Definitions.hex_a4.hex_bb.Def_Operator_Crouzeix_ProductContour
import Definitions.hex_ed.hex_f2.Def_Operator_Crouzeix_SymmetrizedAuxiliary
import Definitions.hex_77.hex_98.Def_Operator_Crouzeix_SymmetrizedBound
import Definitions.hex_4f.hex_44.Def_Operator_Crouzeix_GeneralSymmetrized
import Theorems.hex_27.hex_cd.Thm_norm_eval_boundaryParam_le_polynomialSupNorm_frontier
import Theorems.hex_81.hex_34.Thm_norm_aeval_add_star_crouzeixPolynomialAuxiliaryOperator_le_two_mul_of_cauchy_support
import Theorems.hex_a4.hex_12.Thm_polynomialSupNorm_nonneg


set_option autoImplicit false
open Complex MeasureTheory Set
open scoped InnerProductSpace Interval Real
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
theorem _root_.solution
    (A : E →L[ℂ] E) (Omega : SmoothJordanDomain) (p : Polynomial ℂ)
    (hOmega : closure (numericalRange A) ⊆ Omega.carrier)
    (hCauchyP : Polynomial.aeval A p =
      (2 * (Real.pi : ℂ) * I)⁻¹ •
        contourIntegral (fun z => Polynomial.eval z p • resolvent A z)
          Omega.boundaryParam)
    (hCauchyOne : (∫ t in (0 : ℝ)..(2 * Real.pi),
      deriv Omega.boundaryParam t • resolvent A (Omega.boundaryParam t)) =
        (2 * (Real.pi : ℂ) * I) • (1 : E →L[ℂ] E))
    (hsupport : ∀ t ∈ Ioc (0 : ℝ) (2 * Real.pi),
      ∀ w ∈ numericalRange A,
        ((starRingEnd ℂ) (-I * deriv Omega.boundaryParam t) *
          (w - Omega.boundaryParam t)).re ≤ 0) :
    ‖Polynomial.aeval A p +
        star (crouzeixPolynomialAuxiliaryOperator A Omega p)‖ ≤
      2 * polynomialSupNorm p (frontier Omega.carrier) := by
  apply
    norm_aeval_add_star_crouzeixPolynomialAuxiliaryOperator_le_two_mul_of_cauchy_support
      A Omega p hOmega hCauchyP hCauchyOne hsupport
      (polynomialSupNorm_nonneg p _)
  intro t _
  exact norm_eval_boundaryParam_le_polynomialSupNorm_frontier Omega p t
