-- Prove2me | solution 1 for Casey2026.example1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T21:15:08.461545+00:00
-- url     : https://prove2.me/submissions/c94d9be7-51f6-4fce-880c-0be9c05f6ddc

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib
open Casey2026

theorem solution :
    BPI (⟨![{0, 1}, {0, 2}], 3⟩ : Election (Fin 2) (Fin 5)) {0, 3, 4} ∧ ¬ Core (⟨![{0, 1}, {0, 2}], 3⟩ : Election (Fin 2) (Fin 5)) {0, 3, 4} := by
  constructor
  · intro c hc
    have h01 : (({0, 1} : Finset (Fin 5)) ∩ {0, 3, 4}).card = 1 := by decide
    have h02 : (({0, 2} : Finset (Fin 5)) ∩ {0, 3, 4}).card = 1 := by decide
    fin_cases c <;> simp at hc <;> simp [approversIn, sat, quota, Finset.sum_filter, Fin.sum_univ_two, h01, h02] <;> norm_num
  · intro hcore
    apply hcore Finset.univ {0, 1, 2}
    refine ⟨Finset.univ_nonempty, ?_, ?_⟩
    · simp [quota]; norm_num
    · intro i _
      fin_cases i <;> decide


