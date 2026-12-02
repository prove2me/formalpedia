-- Prove2me | Theorems.hex_33.hex_78.Thm_UnitaryProducts_hasDerivWithinAt_ringInverse_path
-- name    : UnitaryProducts.hasDerivWithinAt_ringInverse_path
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:50.637701+00:00
-- url     : https://prove2.me/theorems/3378e3c2-c96a-588d-a67f-aad59695217d
-- title:
--   Unitary Products: has Deriv Within At ring Inverse path
-- statement:
--   The inverse derivative in a form convenient for a real matrix path.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L155-L164
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L155-L164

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

theorem UnitaryProducts.hasDerivWithinAt_ringInverse_path {V : ℝ → A} {D : A} {s : ℝ}
    {S : Set ℝ} (hV : HasDerivWithinAt V D S s) (hu : IsUnit (V s)) :
    HasDerivWithinAt (fun r ↦ Ring.inverse (V r))
      (-(Ring.inverse (V s) * D * Ring.inverse (V s))) S s := by sorry
