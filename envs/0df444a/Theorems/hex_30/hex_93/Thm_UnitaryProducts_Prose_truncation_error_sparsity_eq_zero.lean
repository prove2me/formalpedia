-- Prove2me | Theorems.hex_30.hex_93.Thm_UnitaryProducts_Prose_truncation_error_sparsity_eq_zero
-- name    : UnitaryProducts.Prose.truncation_error_sparsity_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:05:04.582199+00:00
-- url     : https://prove2.me/theorems/3093accd-2fda-5b67-8784-64ab25e5173c
-- title:
--   Prose: truncation error sparsity eq zero
-- statement:
--   Following Example 3.2: a path fixed by truncation has zero changed-entry count, regardless
--   of its density. Only equality on the path's parameter interval is needed.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L129-L135
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L129-L135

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

theorem UnitaryProducts.Prose.truncation_error_sparsity_eq_zero (H : ℝ → 𝕄) (k : ℕ)
    (hfix : ∀ s ∈ Icc (0 : ℝ) 1, truncHerm k (H s) = H s) :
    (⨆ s : Icc (0 : ℝ) 1, ⨆ i : Fin d,
      (Finset.univ.filter fun j ↦ truncHerm k (H s) i j ≠ H s i j).card) = 0 := by sorry
