-- Prove2me | solution 1 for StabilizerExtentGeometry.d2_phase2_primal_dual_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:04:09.942543+00:00
-- url     : https://prove2.me/submissions/ceecfca3-cd63-43f5-b719-32031f953a16

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem solution (a1 S : Int) (h1 : S ≤ 3 * a1) (h2 : 2 * a1 ≤ S) :
    let t := 3 * a1 - S
    let b1 := S - 2 * a1
    0 ≤ t ∧ 0 ≤ b1 ∧ S - 2 * t = 3 * b1 ∧ (3 * a1 = S → t = 0) ∧ (2 * a1 = S → b1 = 0) := by
  omega
