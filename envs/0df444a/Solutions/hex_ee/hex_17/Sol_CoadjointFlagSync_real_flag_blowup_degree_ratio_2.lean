-- Prove2me | solution 2 for CoadjointFlagSync.real_flag_blowup_degree_ratio
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:33:04.565263+00:00
-- url     : https://prove2.me/submissions/1cc49a3c-a2b2-4f79-8868-05b7a767b443

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (m : Int) (hm : 1 ≤ m) :
    5 * (3 * m - 1) = 3 * (5 * m) - 5 ∧ 0 < 5 * m ∧ 0 < 3 * m - 1 :=
  ⟨by omega, by omega, by omega⟩
