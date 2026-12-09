-- Prove2me | solution 1 for TwoAdicNegacyclicSubPyramidCore.closingFactor_zero_iff_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:56:54.064886+00:00
-- url     : https://prove2.me/submissions/3f6c50e6-4525-495c-b1bf-491d3dc7143f

import Definitions.hex_ae.hex_4c.Def_TwoAdicNegacyclicSubPyramidCore_8D4T6V

open TwoAdicNegacyclicSubPyramidCore

theorem solution (n : Nat) :
    closingFactor n = 0 ↔ n % 2 = 0 := by
  unfold closingFactor altSign
  cases h : n % 2 with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ m =>
    constructor
    · intro h0
      simp at h0
    · intro h0
      exact False.elim (Nat.succ_ne_zero m h0)
