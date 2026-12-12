-- Prove2me | solution 1 for CliffordSchurWeyl.thm18_o6_mantel_global_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:31:54.963488+00:00
-- url     : https://prove2.me/submissions/f0a4c9c1-9a57-48fa-a5d3-71b959b797de

import Definitions.hex_b0.hex_a9.Def_CliffordSchurWeyl_99ETTD

open CliffordSchurWeyl

theorem solution :
    (53 * 1 ≤ 9 * 6) ∧
    (48 < 53) ∧
    (4 * 53 - 9 * 48 = -220) ∧
    (-220 * 36 = -11 * (15 * 48)) ∧
    (-11 * 3 > -1 * 36) ∧
    (-11 * 25 < -7 * 36) := by
  decide
