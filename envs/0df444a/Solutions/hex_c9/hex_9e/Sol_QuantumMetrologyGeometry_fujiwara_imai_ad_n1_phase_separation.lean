-- Prove2me | solution 1 for QuantumMetrologyGeometry.fujiwara_imai_ad_n1_phase_separation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:29:59.821414+00:00
-- url     : https://prove2.me/submissions/23657615-379f-408a-b74e-d7617a6b79f2

import Mathlib
import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution (t b : Int) (ht : 0 < t) (htb : t < b) :
    (b + t) * (b + t) - (4 * b * b - 3 * (b * b - t * t)) = 2 * t * (b - t) ∧
    0 < 2 * t * (b - t) := by
  exact ⟨by ring, by have : 0 < b - t := by omega
                     positivity⟩
