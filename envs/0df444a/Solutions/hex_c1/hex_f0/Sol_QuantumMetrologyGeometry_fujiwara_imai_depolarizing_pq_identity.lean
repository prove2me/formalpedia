-- Prove2me | solution 1 for QuantumMetrologyGeometry.fujiwara_imai_depolarizing_pq_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:26:49.200147+00:00
-- url     : https://prove2.me/submissions/68f241ac-82ca-4aaf-8030-033968ec0377

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Ring.Int
import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution (s : Int) :
    (1 + s) * (1 + s) - (1 + 3 * s) * (1 - s) = 4 * s * s := by ring
