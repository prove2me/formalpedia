-- Prove2me | solution 1 for N4Code.linear_col_type
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:05:21.614864+00:00
-- url     : https://prove2.me/submissions/43efc18f-b1e7-45f2-894a-f8f4b075624c

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_43.hex_41.Thm_N4Code_colVal_col3
import Theorems.hex_a7.hex_bd.Thm_N4Code_colVal_col5
import Theorems.hex_81.hex_6e.Thm_N4Code_colVal_col6

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (t : Fin (n3 + n5 + n6)) :
    colVal (linearCode n3 n5 n6 t) = 3 ∨ colVal (linearCode n3 n5 n6 t) = 5 ∨
      colVal (linearCode n3 n5 n6 t) = 6 := by
  by_cases h1 : t.val < n3
  · left
    simp [linearCode, h1, colVal_col3]
  · by_cases h2 : t.val < n3 + n5
    · right; left
      simp [linearCode, h1, h2, colVal_col5]
    · right; right
      simp [linearCode, h1, h2, colVal_col6]
end N4Code
