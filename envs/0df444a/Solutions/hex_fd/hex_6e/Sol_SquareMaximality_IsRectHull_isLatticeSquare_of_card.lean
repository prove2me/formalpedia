-- Prove2me | solution 1 for SquareMaximality.IsRectHull.isLatticeSquare_of_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:55:40.077167+00:00
-- url     : https://prove2.me/submissions/6a0704d9-12e6-4611-be69-15de98ce35fb

import Mathlib
import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
attribute [local simp] SquareMaximality.rectangle_card

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
namespace IsRectHull
theorem _root_.solution
    {S : Finset Point} {a b : ℤ} {n : ℕ}
    (hHull : IsRectHull S a b n n)
    (hcard : S.card = n ^ 2) :
    IsLatticeSquare S n := by
  refine ⟨a, b, ?_⟩
  apply Finset.eq_of_subset_of_card_le hHull.2.2.1
  rw [rectangle_card, hcard, pow_two]
end IsRectHull
end SquareMaximality
