-- Prove2me | Theorems.hex_03.hex_ac.Thm_ShapleyFair_capped_concave_upper_bound
-- name    : ShapleyFair.capped_concave_upper_bound
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:20.122673+00:00
-- url     : https://prove2.me/theorems/03ac18bc-ccfd-5aef-8136-dcc507148544
-- title:
--   Section 3.2 — capped concave ln D + 2 upper bound
-- statement:
--   For every capped concave instance with at least one item and $\sum_i d_i(e)>1$ for every item, letting $D=\max_e\sum_i d_i(e)$, there is a feasible $(\ln D+2)$-SVF allocation.
--
--   Differences from the source:
--   - encoding: $D$ is a maximum over the item set → $m\ge1$ is explicit and $D$ is the supremum of the finite range; reason: this equals the source maximum and excludes only the undefined maximum over no items.
-- source:
--   arXiv:2606.16743v1, capped concave upper bound, p. 12

import Definitions.hex_cd.hex_ec.Def_ShapleyFair_CappedModel

noncomputable section

namespace ShapleyFair

/-- The unlabelled Section 3.2 upper bound, retaining the paper's aggregate-demand hypothesis. -/
theorem capped_concave_upper_bound {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (I : Instance n m) (hI : IsConcaveInstance I) (C : CappedData I)
    (hC : DemandsExceedSupply C) :
    ∃ x : Allocation n m, Feasible x ∧
      IsSVF I (Real.log (maxAggregateDemand C) + 2) x := by sorry

end ShapleyFair
