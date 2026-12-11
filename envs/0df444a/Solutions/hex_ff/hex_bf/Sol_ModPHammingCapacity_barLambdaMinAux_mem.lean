-- Prove2me | solution 1 for ModPHammingCapacity.barLambdaMinAux_mem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:29:17.556822+00:00
-- url     : https://prove2.me/submissions/27b75ad6-342e-4344-8ed3-97dbcc1c50f0

import Mathlib
import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
open ModPHammingCapacity

theorem solution (n : Nat) :
    ∀ m : Nat, 1 ≤ m → ∃ k : Nat, 1 ≤ k ∧ k ≤ m ∧ barLambdaMinAux n m = barLambdaP3 n k := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    cases m with
    | zero => exact ⟨1, le_rfl, le_rfl, by simp [barLambdaMinAux]⟩
    | succ m =>
      simp only [barLambdaMinAux, intMin]
      split_ifs with hc
      · obtain ⟨k, h1, h2, h3⟩ := ih (by omega)
        exact ⟨k, h1, by omega, h3⟩
      · exact ⟨m + 2, by omega, le_rfl, rfl⟩
