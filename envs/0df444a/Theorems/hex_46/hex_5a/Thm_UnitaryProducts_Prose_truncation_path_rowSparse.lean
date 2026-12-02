-- Prove2me | Theorems.hex_46.hex_5a.Thm_UnitaryProducts_Prose_truncation_path_rowSparse
-- name    : UnitaryProducts.Prose.truncation_path_rowSparse
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:04:15.810999+00:00
-- url     : https://prove2.me/theorems/465aa1ba-6b2a-5beb-a50c-7aaf5cca7e5c
-- title:
--   Prose: truncation path row Sparse
-- statement:
--   Example 3.2: the largest changed-entry count along the path bounds the
--   number of nonzero entries in every row of every truncation error.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L75-L92
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L75-L92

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

theorem UnitaryProducts.Prose.truncation_path_rowSparse (H : ℝ → 𝕄) (k : ℕ)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    RowSparse (⨆ t : Icc (0 : ℝ) 1, ⨆ i : Fin d,
      (Finset.univ.filter fun j ↦ truncHerm k (H t) i j ≠ H t i j).card)
      (H s - truncHerm k (H s)) := by sorry
