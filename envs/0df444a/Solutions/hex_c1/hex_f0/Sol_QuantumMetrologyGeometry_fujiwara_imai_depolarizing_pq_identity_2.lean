-- Prove2me | solution 2 for QuantumMetrologyGeometry.fujiwara_imai_depolarizing_pq_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:30:23.608105+00:00
-- url     : https://prove2.me/submissions/d77582cf-9a15-4e8e-8c12-9363601bc17b

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution (s : Int) :
    (1 + s) * (1 + s) - (1 + 3 * s) * (1 - s) = 4 * s * s := by
  grind
