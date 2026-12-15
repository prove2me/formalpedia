-- Prove2me | solution 1 for YangMills.twoState_gap
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T02:03:54.818981+00:00
-- url     : https://prove2.me/submissions/319a0f72-d19e-41fd-9938-c6f5b29c71dd

import Definitions.hex_9e.hex_cf.Def_YangMillsTwoState_Defs
open scoped BigOperators
open YangMills
open YangMills.VacuumTransfer


theorem solution (x : EuclideanSpace ℂ (Fin 2)) :
    ‖twoStateTransfer.T (twoStateTransfer.Q x)‖ ≤
      (1 / 2 : ℝ) * ‖twoStateTransfer.Q x‖ := by
  rw [twoState_gap_apply]
  simp [norm_smul]
