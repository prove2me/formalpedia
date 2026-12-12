-- Prove2me | solution 2 for EdgeReconV2.fact_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:27:46.462739+00:00
-- url     : https://prove2.me/submissions/a59d9492-eb74-40d3-be88-13c4bf1f170d

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85

open EdgeReconV2 EdgeReconV2.Perm

theorem solution (R : Nat) : 0 < fact R := by
  induction R with
  | zero => exact Nat.zero_lt_one
  | succ R ih => exact Nat.mul_pos (Nat.succ_pos R) ih
