-- Prove2me | solution 1 for Nikodym.LowerBound.mul_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:47:56.484603+00:00
-- url     : https://prove2.me/submissions/7bee3fce-be60-49ce-8329-0043d9d9a950

import Mathlib
import Definitions.hex_33.hex_63.Def_Nikodym_LowerBound_Arithmetic_Multiplicity

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
namespace Nikodym.LowerBound
theorem _root_.solution (a M L : ℕ) :
    (a * M / L + 1) * L ≤ a * M + L := by
  rw [add_one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
end Nikodym.LowerBound
