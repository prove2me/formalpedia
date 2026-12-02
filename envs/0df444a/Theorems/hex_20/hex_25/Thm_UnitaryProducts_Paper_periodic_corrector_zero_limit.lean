-- Prove2me | Theorems.hex_20.hex_25.Thm_UnitaryProducts_Paper_periodic_corrector_zero_limit
-- name    : UnitaryProducts.Paper.periodic_corrector_zero_limit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:28:06.458513+00:00
-- url     : https://prove2.me/theorems/202548c1-e212-52cd-8227-e3efcdf457db
-- title:
--   Paper: periodic corrector zero limit
-- statement:
--   Section 1, the zero-frequency selection is the limit of the endpoint multiplier. The
--   corresponding
--   normalized solution is (tau^2/2 - 1/24)a and its common endpoint value is a/12.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Introduction.lean#L321-L338
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Introduction.lean#L321-L338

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

theorem UnitaryProducts.Paper.periodic_corrector_zero_limit (a : ℂ) :
    Tendsto (fun x : ℝ ↦ (UnitaryProducts.Corrector.frameMult x : ℂ) * a)
      (𝓝[≠] 0) (𝓝 (a / 12)) ∧
    (∀ τ : ℝ, HasDerivAt (fun t : ℝ ↦ ((t : ℂ) ^ 2 / 2 - 1 / 24) * a)
      ((τ : ℂ) * a) τ) ∧
    ((1 / 2 : ℂ) ^ 2 / 2 - 1 / 24) * a = a / 12 ∧
    ((-1 / 2 : ℂ) ^ 2 / 2 - 1 / 24) * a = a / 12 := by sorry
