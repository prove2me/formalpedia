-- Prove2me | solution 1 for QuantumMetrologyGeometry.fujiwara_imai_erasure_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:29:28.571957+00:00
-- url     : https://prove2.me/submissions/ff83ad42-f925-47a3-a181-c287a7690fed

import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry

theorem solution (N a b y yd : Int) :
    let den := b + (N - 1) * a
    let obj_scaled :=
      N * ((b - a) * yd * yd + a * y * y) * b +
      N * (N - 1) * (a * y - (b - a) * yd) * (a * y - (b - a) * yd)
    let opt_scaled := N * N * (b - a) * b * yd * yd
    den * obj_scaled - b * opt_scaled =
      N * a * (den * y - (N - 1) * (b - a) * yd) * (den * y - (N - 1) * (b - a) * yd) := by
  dsimp only
  grind
