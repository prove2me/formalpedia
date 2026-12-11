-- Prove2me | solution 1 for ModPHammingCapacity.barLambdaMinAux_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:28:38.180206+00:00
-- url     : https://prove2.me/submissions/5d93ff2c-d9fe-475b-b565-7b7d81cc1259

import Mathlib
import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
open ModPHammingCapacity

theorem solution (n : Nat) :
    ∀ m k : Nat, 1 ≤ k → k ≤ m → barLambdaMinAux n m ≤ barLambdaP3 n k := by
  intro m
  induction m with
  | zero => intro k h1 h2; omega
  | succ m ih =>
    intro k h1 h2
    cases m with
    | zero =>
      have : k = 1 := by omega
      subst this
      simp [barLambdaMinAux]
    | succ m =>
      simp only [barLambdaMinAux, intMin]
      rcases Nat.lt_or_ge k (m + 2) with h | h
      · have := ih k h1 (by omega)
        split_ifs with hc <;> omega
      · obtain rfl : k = m + 1 + 1 := by omega
        split_ifs with hc <;> omega
