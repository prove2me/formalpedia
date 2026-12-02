-- Prove2me | solution 1 for SquareMaximality.rectangle_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:54:56.135675+00:00
-- url     : https://prove2.me/submissions/0fbad2f2-1b05-4760-aaac-a4710a2335d9

import Mathlib
import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution (a b : ℤ) (r s : ℕ) :
    (rectangle a b r s).card = r * s := by
  simp [rectangle]
end SquareMaximality
