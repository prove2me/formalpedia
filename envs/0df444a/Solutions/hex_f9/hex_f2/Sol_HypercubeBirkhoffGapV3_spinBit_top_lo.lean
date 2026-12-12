-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.spinBit_top_lo
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:31:20.461189+00:00
-- url     : https://prove2.me/submissions/0b060d65-1b7c-4577-9845-6437f89c191d

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
open HypercubeBirkhoffGapV3

theorem solution (k L : Nat) (hk : k < 2 ^ L) : spinBit k L = 1 := by
  unfold spinBit; rw [Nat.div_eq_of_lt hk]; simp

