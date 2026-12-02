-- Prove2me | solution 1 for SquareMaximality.rectangle_sdiff_card_of_card_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:56:33.073048+00:00
-- url     : https://prove2.me/submissions/ea6bc830-b2c2-4b51-b530-750ca35f3aaa

import Mathlib
import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Theorems.hex_48.hex_d9.Thm_SquareMaximality_rectangle_sdiff_card_of_subset

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution
    {S : Finset Point} {a b : ℤ} {r s n : ℕ}
    (hS : S ⊆ rectangle a b r s)
    (hcard : S.card = n ^ 2) :
    (rectangle a b r s \ S).card = r * s - n ^ 2 := by
  rw [rectangle_sdiff_card_of_subset hS, hcard]
end SquareMaximality
