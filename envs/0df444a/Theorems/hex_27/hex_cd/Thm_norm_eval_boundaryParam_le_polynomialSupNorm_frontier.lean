-- Prove2me | Theorems.hex_27.hex_cd.Thm_norm_eval_boundaryParam_le_polynomialSupNorm_frontier
-- name    : norm_eval_boundaryParam_le_polynomialSupNorm_frontier
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:47:10.390158+00:00
-- url     : https://prove2.me/theorems/27cdfda2-7add-4303-9ac0-6ad0248ac5c6
-- title:
--   norm eval boundary Param le polynomial Sup Norm frontier: norm eval boundary Param le polynomial Sup Norm frontier
-- statement:
--   Every value of a polynomial on the parametrized boundary is bounded by
--   its polynomial sup norm on the domain frontier.
--
--   Source: https://github.com/savarin/lean-operator-theory/blob/6f90bb7e6b056b54f56005e0416d77d6d7c2a478/Operator/Crouzeix/GeneralSymmetrized.lean#L71-L78
-- source:
--   https://github.com/savarin/lean-operator-theory/blob/6f90bb7e6b056b54f56005e0416d77d6d7c2a478/Operator/Crouzeix/GeneralSymmetrized.lean#L71-L78

import Definitions.hex_ee.hex_68.Def_Operator_Crouzeix_ApproximationSupNorm
import Definitions.hex_1b.hex_7e.Def_Operator_Crouzeix_DoubleLayer
import Definitions.hex_8f.hex_f5.Def_Operator_Crouzeix_DoubleLayerIntegral
import Definitions.hex_af.hex_65.Def_Operator_Crouzeix_PositiveIntegral
import Definitions.hex_a4.hex_bb.Def_Operator_Crouzeix_ProductContour
import Definitions.hex_ed.hex_f2.Def_Operator_Crouzeix_SymmetrizedAuxiliary
import Definitions.hex_77.hex_98.Def_Operator_Crouzeix_SymmetrizedBound
import Definitions.hex_4f.hex_44.Def_Operator_Crouzeix_GeneralSymmetrized
set_option autoImplicit false
open Complex MeasureTheory Set
open scoped InnerProductSpace Interval Real
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

theorem norm_eval_boundaryParam_le_polynomialSupNorm_frontier
    (Omega : SmoothJordanDomain) (p : Polynomial ℂ) (t : ℝ) :
    ‖Polynomial.eval (Omega.boundaryParam t) p‖ ≤
      polynomialSupNorm p (frontier Omega.carrier) := by sorry
