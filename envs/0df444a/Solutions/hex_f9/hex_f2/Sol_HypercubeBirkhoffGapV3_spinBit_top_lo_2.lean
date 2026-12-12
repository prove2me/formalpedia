-- Prove2me | solution 2 for HypercubeBirkhoffGapV3.spinBit_top_lo
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:34:08.402966+00:00
-- url     : https://prove2.me/submissions/f2c4a3be-94b6-469b-8fb9-bf9757cd8c72

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution (k L : Nat) (hk : k < 2 ^ L) : spinBit k L = 1 := by
  unfold spinBit
  have : k / 2 ^ L = 0 := Nat.div_eq_of_lt hk
  rw [this]; rfl
