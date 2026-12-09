-- Prove2me | solution 1 for CoronaSNFCore.edge_corona_odd_signless_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:08:19.873339+00:00
-- url     : https://prove2.me/submissions/85888a3c-90fb-400e-8f17-e051850de2f4

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT
import Theorems.hex_66.hex_48.Thm_CoronaSNFCore_edge_corona_even_signless_id

open CoronaSNFCore

theorem solution (Q D r : Int) :
    Q + (2 * r + 1) * D - r * Q = Q + r * (2 * D - Q) + D := by
  rw [Int.add_mul, Int.one_mul]
  have hev := edge_corona_even_signless_id Q D r
  omega
