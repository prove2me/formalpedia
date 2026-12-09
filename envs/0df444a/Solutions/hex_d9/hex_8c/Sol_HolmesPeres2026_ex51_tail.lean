-- Prove2me | solution 1 for HolmesPeres2026.ex51_tail
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T17:55:10.321627+00:00
-- url     : https://prove2.me/submissions/8ea4f1ab-7e97-4888-8052-86a8d19f7be7

import Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
import Mathlib

open HolmesPeres2026

theorem solution (q : ℝ) : coverTail (lazy alt q) 0 ![3, 1] 3 = 1 - q + q ^ 3 := by
  have hfilter : Finset.univ.filter (fun ω : Fin (3 + 1) → Fin 2 => ω 0 = 0 ∧ ¬ Covered ![3, 1] ω)
      = {![0, 0, 0, 0], ![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 1, 1, 0], ![0, 1, 1, 1]} := by
    decide
  unfold coverTail
  rw [hfilter]
  simp [pathWeight, lazy, alt, Fin.prod_univ_three]
  ring
