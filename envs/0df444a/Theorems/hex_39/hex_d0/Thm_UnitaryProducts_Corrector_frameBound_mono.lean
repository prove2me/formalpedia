-- Prove2me | Theorems.hex_39.hex_d0.Thm_UnitaryProducts_Corrector_frameBound_mono
-- name    : UnitaryProducts.Corrector.frameBound_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:11:18.059451+00:00
-- url     : https://prove2.me/theorems/39d0d85b-5f9f-57c2-adf1-9edb4c89d38d
-- title:
--   Corrector: frame Bound mono
-- statement:
--   The nonnegative coefficient series is increasing on `[0,2π)`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L96-L100
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L96-L100

module
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

theorem UnitaryProducts.Corrector.frameBound_mono {w v : ℝ} (hw0 : 0 ≤ w) (hwv : w ≤ v) (hv : v < 2 * π) :
    frameBound w ≤ frameBound v := by sorry
