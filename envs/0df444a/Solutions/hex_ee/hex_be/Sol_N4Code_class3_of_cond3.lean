-- Prove2me | solution 1 for N4Code.class3_of_cond3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:18.669418+00:00
-- url     : https://prove2.me/submissions/94f7231e-d249-4c52-a4c5-536cbf61ec01

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_89.hex_6c.Thm_N4Code_count_swapRows01Code
import Theorems.hex_3a.hex_8b.Thm_N4Code_swapRows01Code_equiv
import Theorems.hex_c1.hex_cd.Thm_N4Code_totalCounts_swapRows01Code_1356
import Theorems.hex_8b.hex_18.Thm_N4Code_count_247_zero_of_1356
import Theorems.hex_c4.hex_a6.Thm_N4Code_swapVal01_1
import Theorems.hex_cb.hex_75.Thm_N4Code_swapVal01_3
import Theorems.hex_76.hex_64.Thm_N4Code_swapVal01_5
import Theorems.hex_6e.hex_16.Thm_N4Code_swapVal01_6
import Theorems.hex_80.hex_fa.Thm_N4Code_swapVal01_7

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h07 : Columns07 C)
    (htot : totalCounts C {1,3,5,6} = n)
    (h1 : count C 1 = 1) (h6 : count C 6 = 0)
    (h3o : Odd (count C 3)) (h5o : Odd (count C 5)) :
    ∃ C' : Code n, Equivalent C C' ∧ ClassIII C' := by
  let C' : Code n := swapRows01Code C
  have hEq : Equivalent C C' := swapRows01Code_equiv C
  refine ⟨C', hEq, ?_⟩
  have h247 := count_247_zero_of_1356 C htot  -- count 2=4=7=0
  have htot' : totalCounts C' {1,3,5,6} = n := totalCounts_swapRows01Code_1356 C h07 htot
  have hc1 : count C' 1 = 1 := by
    rw [count_swapRows01Code C h07 1, swapVal01_1]
    exact h1
  have hc5 : count C' 5 = 0 := by
    rw [count_swapRows01Code C h07 5, swapVal01_5]
    exact h6
  have hc7 : count C' 7 = 0 := by
    rw [count_swapRows01Code C h07 7, swapVal01_7]
    exact h247.2.1
  have hc3o : Odd (count C' 3) := by
    rw [count_swapRows01Code C h07 3, swapVal01_3]
    exact h3o
  have hc6o : Odd (count C' 6) := by
    rw [count_swapRows01Code C h07 6, swapVal01_6]
    exact h5o
  constructor
  · -- totalCounts C' {1,3,5,6,7} = n
    simp [totalCounts, Finset.sum_insert] at htot' ⊢
    omega
  · right
    exact ⟨hc1, hc5, hc7, hc3o, hc6o⟩
end N4Code
