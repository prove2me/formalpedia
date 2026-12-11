-- Prove2me | solution 2 for ExteriorOperatorJensen.nonsym_circulant_m2_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:12:37.560929+00:00
-- url     : https://prove2.me/submissions/3c211fff-7f53-45e3-bc73-dadd1548a55d

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution :
    5 * 192 = 960 ∧ 324 * 192 = 62208 ∧ 1061 > 960 ∧ 1061 - 960 = 101 := by
  decide
