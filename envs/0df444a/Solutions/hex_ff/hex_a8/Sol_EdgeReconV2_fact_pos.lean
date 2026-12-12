-- Prove2me | solution 1 for EdgeReconV2.fact_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:25:26.757285+00:00
-- url     : https://prove2.me/submissions/b045632a-2934-486e-adaa-140af4ab563f

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85

open EdgeReconV2 EdgeReconV2.Perm

theorem solution (R : Nat) : 0 < fact R := by
  induction R with
  | zero => simp [fact]
  | succ n ih => simp [fact]; exact ih
