-- Prove2me | Theorems.hex_21.hex_09.Thm_UnitaryProducts_Paper_rounded_clock_error_and_tie
-- name    : UnitaryProducts.Paper.rounded_clock_error_and_tie
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:28:01.478212+00:00
-- url     : https://prove2.me/theorems/2109c57d-283a-5728-95ce-46ed160a170b
-- title:
--   Paper: rounded clock error and tie
-- statement:
--   Section 1, the definition of the rounded clock: the rounding error is at most one half,
--   and the half-integer tie is rounded upward.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Introduction.lean#L51-L57
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Introduction.lean#L51-L57

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_86.hex_f2.Def_UnitaryProducts_Spectral_WidthAndGap
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.rounded_clock_error_and_tie (t : ℝ) :
    |(⌊t + 1 / 2⌋ : ℝ) - t| ≤ 1 / 2 ∧
      ∀ n : ℤ, ⌊(n : ℝ) + 1 / 2 + 1 / 2⌋ = n + 1 := by sorry
