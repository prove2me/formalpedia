-- Prove2me | solution 2 for QuantumMetrologyGeometry.fujiwara_imai_ad_n1_phase_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:30:40.133166+00:00
-- url     : https://prove2.me/submissions/c45a4896-5deb-4438-83b5-83e9a5f25aee

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution (t b : Int) (ht : 0 < t) (htb : t < b) :
    (b + t) * (b + t) - (4 * b * b - 3 * (b * b - t * t)) = 2 * t * (b - t) ∧
    0 < 2 * t * (b - t) := by
  constructor
  · grind
  · exact Int.mul_pos (by omega) (by omega)
