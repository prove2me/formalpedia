-- Prove2me | solution 1 for ProjectiveCayleyBacharachRicci.kd_sos_eigenvalue_gap_all_d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T08:04:45.130272+00:00
-- url     : https://prove2.me/submissions/39437630-c7a6-4b01-9149-6e3d796c6fdf

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem solution (d : Int) (hd : 2 ≤ d) :
    d * d * (d + 2) - (d * d * d - d * d + 4 * d - 1) = (3 * d - 1) * (d - 1) ∧
    0 < (3 * d - 1) * (d - 1) := by
  constructor
  · grind
  · exact Int.mul_pos (by omega) (by omega)
