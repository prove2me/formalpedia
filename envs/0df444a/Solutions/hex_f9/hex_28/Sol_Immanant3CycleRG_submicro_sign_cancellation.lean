-- Prove2me | solution 1 for Immanant3CycleRG.submicro_sign_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:58:13.626217+00:00
-- url     : https://prove2.me/submissions/f38df020-1ba1-4ad4-883d-0797f2a7780c

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution (v j : Nat) :
    (-1 : Int) ^ (v + j) * (-1 : Int) ^ (v + 2 * j) * (-1 : Int) ^ (2 * v + 3 * j) = 1 := by
  rw [← Int.pow_add, ← Int.pow_add]
  have heven : v + j + (v + 2 * j) + (2 * v + 3 * j) = 2 * (2 * v + 3 * j) := by omega
  rw [heven]
  have h2m : ∀ m : Nat, (-1 : Int) ^ (2 * m) = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      have hs : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [hs, Int.pow_succ, Int.pow_succ, ih]
      decide
  exact h2m (2 * v + 3 * j)
