-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.bridges_visited_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:31:54.571588+00:00
-- url     : https://prove2.me/submissions/c42aadba-cfab-4bb2-9df5-945404046702

import Definitions.hex_dc.hex_7a.Def_SquareMaximality_ClosedWalk_Marked
import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Theorems.hex_4c.hex_b6.Thm_SquareMaximality_ClosedWalk_bridgeSubtype_visited_sum

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (a : ℕ) :
    ∑ γ ∈ bridges (2 * a), (oneVisited γ).card = 2 ^ (2 * a) := by
  calc
    (∑ γ ∈ bridges (2 * a), (oneVisited γ).card) =
        ∑ γ : { γ : OneWord (2 * a) // γ ∈ bridges (2 * a) },
          (oneVisited γ.1).card := (Finset.sum_coe_sort _ _).symm
    _ = ∑ γ : { γ : OneWord (2 * a) // IsBridge γ },
          (oneVisited γ.1).card := by
      symm
      apply Fintype.sum_equiv (bridgeSubtypeEquivMem (2 * a))
      intro γ
      rfl
    _ = 2 ^ (2 * a) := bridgeSubtype_visited_sum a
end SquareMaximality.ClosedWalk
