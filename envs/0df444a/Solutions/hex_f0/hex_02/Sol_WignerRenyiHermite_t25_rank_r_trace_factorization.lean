-- Prove2me | solution 1 for WignerRenyiHermite.t25_rank_r_trace_factorization
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:25:38.33759+00:00
-- url     : https://prove2.me/submissions/4b55c660-34dc-4b8d-867b-f6174a8d0e59

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr

theorem solution (d r : Int) :
    (d - 2 * r) ^ 2 - 1 = (d - 2 * r - 1) * (d - 2 * r + 1) := by ring
