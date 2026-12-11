-- Prove2me | solution 2 for CoadjointFlagSync.real_flag_c5_mode_pi5_trace_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:32:08.395195+00:00
-- url     : https://prove2.me/submissions/98142492-fb2a-4470-9e4a-28a89484ccb1

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (D g : Int) (hD : 0 < D) (hg : 0 ≤ g) :
    0 ≤ g * (D + g) ∧ (5 : Int) * 1 * 1 < 5 * 5 := by
  have h1 : 0 ≤ D + g := by omega
  exact ⟨Int.mul_nonneg hg h1, by omega⟩
