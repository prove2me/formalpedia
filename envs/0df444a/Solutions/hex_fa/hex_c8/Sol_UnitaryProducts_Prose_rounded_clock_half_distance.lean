-- Prove2me | solution 1 for UnitaryProducts.Prose.rounded_clock_half_distance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:41:35.573406+00:00
-- url     : https://prove2.me/submissions/086abbd1-815c-42a6-b1d1-64f0c92cacf1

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
namespace UnitaryProducts.Prose
theorem _root_.solution (x : ℝ) :
    |x - (⌊x + 1 / 2⌋ : ℤ)| ≤ 1 / 2 := by
  have hl := Int.floor_le (x + 1 / 2)
  have hr := Int.lt_floor_add_one (x + 1 / 2)
  rw [abs_le]
  constructor <;> linarith
end UnitaryProducts.Prose
