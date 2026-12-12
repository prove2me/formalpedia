-- Prove2me | solution 1 for QuantumMetrologyGeometry.intAbs_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:25:23.422898+00:00
-- url     : https://prove2.me/submissions/4268f291-4bd3-4d6e-a4c9-0fbb989fe402

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution (x : Int) : 0 ≤ intAbs x := by
  unfold intAbs
  split <;> omega
