-- Prove2me | solution 1 for N4Code.totalCounts_16_of_columns07
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:30:00.658615+00:00
-- url     : https://prove2.me/submissions/8b62688d-87b8-486e-bf1a-99135ad429e1

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_20.hex_1e.Thm_N4Code_Columns07_sum_counts
import Theorems.hex_da.hex_ce.Thm_N4Code_sum_Icc0_7


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h07 : Columns07 C)
    (h0 : count C 0 = 0) (h7 : count C 7 = 0) : totalCounts C {1,2,3,4,5,6} = n := by
  have hsum := Columns07_sum_counts C h07
  rw [sum_Icc0_7 (count C)] at hsum
  simp [totalCounts, Finset.sum_insert]
  omega
end N4Code
