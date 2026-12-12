-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.sumPairs_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:20:15.141484+00:00
-- url     : https://prove2.me/submissions/f17b700d-8446-47c5-aa7e-c9085fba43d5

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8
import Theorems.hex_6e.hex_a6.Thm_QuadraturePeanoGrussEuler_sum1_le
import Theorems.hex_d7.hex_0e.Thm_QuadraturePeanoGrussEuler_sum1_zero

open QuadraturePeanoGrussEuler

theorem solution {g : Nat → Nat → Int}
    (hg : ∀ i j, 1 ≤ i → i < j → 0 ≤ g i j) : ∀ n : Nat, 0 ≤ sumPairs g n
  | 0 => by simp [sumPairs]
  | n + 1 => by
    simp only [sumPairs]
    have h1 := solution hg n
    have h2 : 0 ≤ sum1 (fun i => g i (n + 1)) n := by
      rw [← sum1_zero n]
      exact sum1_le n (fun i hi1 hin => hg i (n + 1) hi1 (by omega))
    omega
