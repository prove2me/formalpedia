-- Prove2me | solution 1 for N4Code.totalCounts_rowPermutedCode_rho15
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:26:19.43419+00:00
-- url     : https://prove2.me/submissions/31406e69-30f2-4bd3-802d-27629ce71dd9

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_4d.hex_ed.Thm_N4Code_colVal_mem_of_totalCounts
import Theorems.hex_c1.hex_9a.Thm_N4Code_totalCounts_rowPermutedCode_eq

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h : totalCounts C {1,2,3,4,5,6} = n) :
    totalCounts (rowPermutedCode rho15 C) {1,2,3,4,5,6} = n := by
  rw [totalCounts_rowPermutedCode_eq rho15 C {1,2,3,4,5,6}]
  · exact h
  · intro t; exact colVal_mem_of_totalCounts C {1,2,3,4,5,6} h t
  · intro v hv
    simp [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h1 | h2 | h3 | h4 | h5 | h6 <;> subst v <;> decide
end N4Code
