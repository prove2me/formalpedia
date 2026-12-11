-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.hadamard_krawtchouk_tightness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:10:05.487936+00:00
-- url     : https://prove2.me/submissions/4d45c0f8-014f-4f3a-8ea5-12122f7805c9

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (m : Nat) :
    sumBinom (2 ^ m - 1) 1 = 2 ^ m := by
  have b1 : ∀ N : Nat, binom N 1 = N := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih =>
      show binom N 0 + binom N 1 = N + 1
      have : binom N 0 = 1 := by cases N <;> rfl
      omega
  have b0 : ∀ N : Nat, binom N 0 = 1 := by intro N; cases N <;> rfl
  have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  show binom (2 ^ m - 1) 0 + binom (2 ^ m - 1) 1 = 2 ^ m
  rw [b0, b1]
  omega
