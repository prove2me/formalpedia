-- Prove2me | solution 1 for N4Code.count_replace_1_3_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:09:18.83237+00:00
-- url     : https://prove2.me/submissions/a7ef6a6d-7504-40be-a6fc-92dc755b057b

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_05.hex_d0.Thm_N4Code_count_replace_inc


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (ht : C t = col1) :
    count (replaceColumn C t col3) 3 = count C 3 + 1 := by
  exact count_replace_inc C t col3 3 (by rw [ht]; decide) (by decide)
end N4Code
