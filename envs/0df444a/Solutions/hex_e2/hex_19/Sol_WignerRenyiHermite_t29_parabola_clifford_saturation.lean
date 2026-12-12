-- Prove2me | solution 1 for WignerRenyiHermite.t29_parabola_clifford_saturation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:25:35.473886+00:00
-- url     : https://prove2.me/submissions/18e9bd21-1c31-4ed3-9ff7-0a41d9957015

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (N : Int) :
    N * (N - 1) * 1 + N * 0 = (N - 1) * N := by ring
