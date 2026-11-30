-- Prove2me | solution 1 for N4Code.hcol_mem_3456_of_16
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:41.103493+00:00
-- url     : https://prove2.me/submissions/dd7b4b44-c017-4d93-8bc9-9b3528233695

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_4d.hex_ed.Thm_N4Code_colVal_mem_of_totalCounts
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h : totalCounts C {1,2,3,4,5,6} = n)
    (hc1 : count C 1 = 0) (hc2 : count C 2 = 0) (t : Fin n) :
    colVal (C t) ∈ ({3,4,5,6} : Finset ℕ) := by
  have hm := colVal_mem_of_totalCounts C {1,2,3,4,5,6} h t
  simp [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h1 | h2 | h3 | h4 | h5 | h6
  · exfalso; have hp := count_pos_of_colVal C t h1; omega
  · exfalso; have hp := count_pos_of_colVal C t h2; omega
  · simp [h3]
  · simp [h4]
  · simp [h5]
  · simp [h6]
end N4Code
