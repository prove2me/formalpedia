-- Prove2me | Theorems.hex_15.hex_c0.Thm_UnitaryProducts_Prose_isGreatest_norm_walkLogResolvent
-- name    : UnitaryProducts.Prose.isGreatest_norm_walkLogResolvent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:29.792087+00:00
-- url     : https://prove2.me/theorems/15c00efa-6c8c-5529-9f65-156db50793e7
-- title:
--   Prose: is Greatest norm walk Log Resolvent
-- statement:
--   Section 4, the first equality in the resolvent maximum display: normality gives an
--   attained spectral maximum, not merely an upper bound.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L155-L168
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L155-L168

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.isGreatest_norm_walkLogResolvent (V : 𝕄) [IsStarNormal V]
    (hV : spectrum ℂ V ⊆ Complex.slitPlane) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsGreatest ((fun z : ℂ ↦ ‖(1 + u • (z - 1))⁻¹‖) '' spectrum ℂ V)
      ‖walkLogResolvent V u‖ := by sorry
