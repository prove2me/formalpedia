-- Prove2me | Theorems.hex_47.hex_bd.Thm_UnitaryProducts_Corrector_summable_frameLip_majorant
-- name    : UnitaryProducts.Corrector.summable_frameLip_majorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:07:15.65839+00:00
-- url     : https://prove2.me/theorems/47bd9edb-6db4-5387-bc98-82c394808ae1
-- title:
--   Corrector: summable frame Lip majorant
-- statement:
--   Derivative summability follows from the standard holomorphic series theorem,
--   using a slightly larger circle inside the convergence disc.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L55-L77
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L55-L77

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

theorem UnitaryProducts.Corrector.summable_frameLip_majorant {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 2 * π) :
    Summable (fun n : ℕ ↦ frameCoeff n * n * r ^ (n - 1)) := by sorry
