-- Prove2me | Theorems.hex_23.hex_e9.Thm_PvsNP_WeightedCutAccounting_weighted_spans_ge_dense_cuts
-- name    : PvsNP.WeightedCutAccounting.weighted_spans_ge_dense_cuts
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T16:36:00.718824+00:00
-- url     : https://prove2.me/theorems/23e999db-9c27-517c-8359-0bf91c063e6d
-- title:
--   Dense cuts force large weighted interval span
-- statement:
--   Consider finitely many weighted half-open intervals of natural cut indices. If each cut in a distinguished finite set is crossed by intervals of total weight at least c, then the sum of weight times length over the intervals is at least c times the number of distinguished cuts. Intervals may overlap and weights may differ.
-- source:
--   Finite double counting of crossing charges in one-tape movement and circuit layouts.

import Mathlib
set_option autoImplicit false

theorem PvsNP.WeightedCutAccounting.weighted_spans_ge_dense_cuts {Edge : Type} (edges : Finset Edge)
    (start finish weight : Edge → ℕ) (limit charge : ℕ) (cuts : Finset ℕ)
    (contained : ∀ e ∈ edges, finish e ≤ limit)
    (inRange : cuts ⊆ Finset.range limit)
    (dense : ∀ cut ∈ cuts, charge ≤ ∑ e ∈ edges,
      if start e ≤ cut ∧ cut < finish e then weight e else 0) :
    cuts.card * charge ≤ ∑ e ∈ edges, weight e * (finish e - start e) := by sorry
