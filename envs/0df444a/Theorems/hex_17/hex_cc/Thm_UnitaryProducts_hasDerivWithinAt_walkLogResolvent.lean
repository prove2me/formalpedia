-- Prove2me | Theorems.hex_17.hex_cc.Thm_UnitaryProducts_hasDerivWithinAt_walkLogResolvent
-- name    : UnitaryProducts.hasDerivWithinAt_walkLogResolvent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:18:43.265882+00:00
-- url     : https://prove2.me/theorems/17cc53bf-56ce-5511-a86c-024c49bb1cdc
-- title:
--   Unitary Products: has Deriv Within At walk Log Resolvent
-- statement:
--   $\partial_s Z_u(V(s)) = -u\,Z_uV'Z_u$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L167-L176
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L167-L176

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem UnitaryProducts.hasDerivWithinAt_walkLogResolvent {V : ℝ → A} {D : A} {s t : ℝ}
    {S : Set ℝ} (hV : HasDerivWithinAt V D S s)
    (hu : IsUnit (1 + t • (V s - 1))) :
    HasDerivWithinAt (fun r ↦ walkLogResolvent (V r) t)
      (-t • (walkLogResolvent (V s) t * D * walkLogResolvent (V s) t)) S s := by sorry
