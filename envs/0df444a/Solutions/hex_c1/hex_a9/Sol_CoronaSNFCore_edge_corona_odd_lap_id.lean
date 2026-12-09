-- Prove2me | solution 1 for CoronaSNFCore.edge_corona_odd_lap_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:07:46.664952+00:00
-- url     : https://prove2.me/submissions/891e4a81-0ad7-4888-8a7e-3a7a532a6ac4

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT
import Theorems.hex_53.hex_cf.Thm_CoronaSNFCore_edge_corona_even_lap_id

open CoronaSNFCore

theorem solution (L D r : Int) :
    L + (2 * r + 1) * D - r * (2 * D - L) = (r + 1) * L + D := by
  rw [Int.add_mul, Int.one_mul]
  have hev := edge_corona_even_lap_id L D r
  omega
