-- Prove2me | solution 1 for sudoku16_xor_weight55_panel13_excludes_1c82
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T22:36:48.328056+00:00
-- url     : https://prove2.me/submissions/846c48d5-5b19-43ac-8bdc-aa49b851c931

import Definitions.hex_08.hex_e7.Def_sudoku16_xor_weight55_panel13_1c82_refutation
import Theorems.hex_b4.hex_ea.Thm_sudoku16_xor_weight55_first_deduction_block
import Theorems.hex_66.hex_da.Thm_sudoku16_xor_weight55_panel13_1c82_refutation_20496_23120
import Theorems.hex_3f.hex_47.Thm_sudoku16_xor_weight55_panel13_1c82_refutation_23120_25744
import Theorems.hex_14.hex_45.Thm_sudoku16_xor_weight55_panel13_1c82_refutation_25744_28370

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048
open Exclude1c82 Weight55Panels
theorem solution : ∀ a : Nat → Bool, Weight55Panels.Matches a 13 0x1c82 → ¬ (∀ j < 16854, FastRUP.Sat a (Xor55Public.inputDb j)) := by
  intro a matchw core
  have base : ∀ j < 20496, FastRUP.Sat a (db j) := by
    intro j hj
    rw [db,if_pos hj,inputs]
    split
    next lt => exact sudoku16_xor_weight55_first_deduction_block a core j lt
    next ge =>
      have bound : j-20480 < 16 := by omega
      have bit := matchw ⟨j-20480,bound⟩
      refine ⟨selectedLit (j-20480),by simp,?_⟩
      change a (index 13 (j-20480)) = (0x1c82 : Nat).testBit (j-20480) at bit
      cases h : (0x1c82 : Nat).testBit (j-20480) <;>
        simp_all [FastRUP.holds, selectedLit,Nat.add_div]
  have all := sudoku16_xor_weight55_panel13_1c82_refutation_25744_28370 a (sudoku16_xor_weight55_panel13_1c82_refutation_23120_25744 a (sudoku16_xor_weight55_panel13_1c82_refutation_20496_23120 a base))
  obtain ⟨i,impossible,_⟩ := all 28369 (by decide)
  have last : db 28369 = 0 := by decide +kernel
  simp [last] at impossible
