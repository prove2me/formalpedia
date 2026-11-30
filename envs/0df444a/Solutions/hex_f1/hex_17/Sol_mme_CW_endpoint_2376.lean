-- Prove2me | solution 1 for mme_CW_endpoint_2376
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-08-23T23:43:22.280469+00:00
-- url     : https://prove2.me/submissions/751bb6fc-10d3-4072-a9e3-7c4597212126

import Definitions.hex_30.hex_f5.Def_mme_CW_auxiliary_RHS
import Theorems.hex_4f.hex_e8.Thm_mme_CW_auxiliary_mono
import Theorems.hex_6c.hex_e6.Thm_mme_CW_auxiliary_numeric_2376

open MME

theorem solution
    (w : ℝ)
    (haux :
      auxiliaryRHS 6 (w / 3) cw2376_a cw2376_b cw2376_c cw2376_d ≤ 64) :
    w < 297 / 125 := by
  have hnumeric :
      (64 : ℝ) <
        auxiliaryRHS 6 (99 / 125) cw2376_a cw2376_b cw2376_c cw2376_d := by
    rw [auxiliaryRHS, cw2376_a, cw2376_b, cw2376_c, cw2376_d]
    rw [show (2 : ℝ) * ((6 : ℕ) : ℝ) = 12 by norm_num,
      show (((6 : ℕ) : ℝ) ^ (2 : ℕ)) + 2 = 38 by norm_num,
      show (616627 : ℝ) / 3000000 = 616627 / (3 * 1000000) by norm_num]
    exact mme_CW_auxiliary_numeric_2376
  by_contra hw
  rw [not_lt] at hw
  have htau : (99 / 125 : ℝ) ≤ w / 3 := by linarith
  have hmono := mme_CW_auxiliary_mono (99 / 125) (w / 3) htau
  linarith
