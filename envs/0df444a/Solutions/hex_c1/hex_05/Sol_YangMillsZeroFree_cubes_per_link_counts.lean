-- Prove2me | solution 1 for YangMillsZeroFree.cubes_per_link_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:59:12.796399+00:00
-- url     : https://prove2.me/submissions/47f04c8c-bd9e-4889-a897-90dcbcc250db

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution :
    4 * natChoose 2 2 = 4 ∧
    4 * natChoose 3 2 = 12 ∧
    4 * natChoose 4 2 = 24 ∧
    4 * natChoose 5 2 = 40 := by
  decide +kernel
