-- Prove2me | Theorems.hex_3f.hex_fc.Thm_UnitaryProducts_Prose_unit_rhs_le_step_polynomial
-- name    : UnitaryProducts.Prose.unit_rhs_le_step_polynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:37.649584+00:00
-- url     : https://prove2.me/theorems/3ffce466-c437-546b-b462-d6e599bff9d9
-- title:
--   Prose: unit rhs le step polynomial
-- statement:
--   Section 5, the one-size scalar comparison bound is uniformly bounded in total time
--   by a polynomial in the step length, using `N ≥ 2`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L234-L242
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L234-L242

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

theorem UnitaryProducts.Prose.unit_rhs_le_step_polynomial {T N A B h : ℝ} (hT : 0 < T) (hN : 2 ≤ N)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hh : 0 ≤ h) :
    T / N ^ 2 * (A * h + B * T * h ^ 2 / N) ≤
      (A * h * (T / N) + B * h ^ 2 * (T / N) ^ 2) / 2 := by sorry
