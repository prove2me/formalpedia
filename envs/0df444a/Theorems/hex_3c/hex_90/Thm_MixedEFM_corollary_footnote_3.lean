-- Prove2me | Theorems.hex_3c.hex_90.Thm_MixedEFM_corollary_footnote_3
-- name    : MixedEFM.corollary_footnote_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T16:25:18.501856+00:00
-- url     : https://prove2.me/theorems/3c90bbbf-89c2-5f51-86cc-b7888767961b
-- title:
--   Footnote 3 corollary — objective chores and cake admit EFM
-- statement:
--   Every finite objective-chore instance together with a cake having non-negative measurable integrable densities admits an EFM allocation.
--
--   Differences from the source:
--   - generalization: cake utilities under the standing 0/1 normalization → all valid non-negative integrable cake densities; reason: EFM is invariant under positive per-agent scaling and zero-valued agents need no scaling, so this specializes to the normalized corollary.
--   - encoding: a non-negative density f_i on [0,1] with u_i(X) = ∫_X f_i a real number → density measurable, IntegrableOn [0,1] and non-negative on [0,1]; reason: the paper's cake utilities are finite reals, and Lean's integral would silently be 0 for a non-integrable density.
-- source:
--   arXiv:2511.04891v2, unnumbered corollary in footnote 3, p. 12

import Definitions.hex_ca.hex_67.Def_MixedEFM_Model

namespace MixedEFM

/-- Footnote 3, p.12: objective chores together with any valid cake admit EFM. -/
theorem corollary_footnote_3 {Agent Item : Type} [Fintype Agent] [Nonempty Agent]
    [DecidableEq Agent] [Fintype Item] [DecidableEq Item]
    (I : Model Agent Item) (C : Cake Agent) (hC : C.Valid)
    (hchores : ∀ i g, I.value i g < 0) :
    ∃ A : MixedAllocation Agent Item, Fairness.EFM I C A := by sorry

end MixedEFM
