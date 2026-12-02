-- Prove2me | Theorems.hex_35.hex_85.Thm_UnitaryProducts_Prose_truncation_error_sparsity_le_nonzero
-- name    : UnitaryProducts.Prose.truncation_error_sparsity_le_nonzero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:04:30.062615+00:00
-- url     : https://prove2.me/theorems/358551c6-29b0-5c04-98c1-738d55fe80ae
-- title:
--   Prose: truncation error sparsity le nonzero
-- statement:
--   Following Example 3.2: the maximal changed-entry count is bounded by maximal row sparsity.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L111-L125
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L111-L125

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.truncation_error_sparsity_le_nonzero (H : ℝ → 𝕄) (k : ℕ) :
    (⨆ s : Icc (0 : ℝ) 1, ⨆ i : Fin d,
      (Finset.univ.filter fun j ↦ truncHerm k (H s) i j ≠ H s i j).card) ≤
    (⨆ s : Icc (0 : ℝ) 1, ⨆ i : Fin d,
      (Finset.univ.filter fun j ↦ H s i j ≠ 0).card) := by sorry
