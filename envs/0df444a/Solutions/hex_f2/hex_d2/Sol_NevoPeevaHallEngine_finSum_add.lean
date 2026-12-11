-- Prove2me | solution 1 for NevoPeevaHallEngine.finSum_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:52:19.118931+00:00
-- url     : https://prove2.me/submissions/dc948696-5f7a-4aab-a238-b9ccde6fd154

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution :
    ∀ (n : Nat) (f g : Fin n → Int),
      finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  intro n
  induction n with
  | zero => intro f g; simp [finSum]
  | succ k ih =>
    intro f g
    simp only [finSum]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    omega
