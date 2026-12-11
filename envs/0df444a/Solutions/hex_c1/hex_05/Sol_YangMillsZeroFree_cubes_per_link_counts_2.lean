-- Prove2me | solution 2 for YangMillsZeroFree.cubes_per_link_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:00:40.503506+00:00
-- url     : https://prove2.me/submissions/bed85136-9c11-4bfd-ac36-1550c8243cb0

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution :
    4 * natChoose 2 2 = 4 ∧
    4 * natChoose 3 2 = 12 ∧
    4 * natChoose 4 2 = 24 ∧
    4 * natChoose 5 2 = 40 := by
  decide
