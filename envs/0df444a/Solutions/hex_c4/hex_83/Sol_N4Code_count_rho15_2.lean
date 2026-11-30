-- Prove2me | solution 1 for N4Code.count_rho15_2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:39.728408+00:00
-- url     : https://prove2.me/submissions/b006b003-705a-4a85-b978-99023aa9e34b

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_4d.hex_ed.Thm_N4Code_colVal_mem_of_totalCounts
import Theorems.hex_1a.hex_c3.Thm_N4Code_count_rowPermutedCode_of

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h : totalCounts C {1,2,3,4,5,6} = n) :
    count (rowPermutedCode rho15 C) 2 = count C 4 := by
  apply count_rowPermutedCode_of rho15 C 2 4
  · intro t; exact colVal_mem_of_totalCounts C {1,2,3,4,5,6} h t
  · intro v hv
    simp [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h1 | h2 | h3 | h4 | h5 | h6 <;> subst v <;> decide
end N4Code
