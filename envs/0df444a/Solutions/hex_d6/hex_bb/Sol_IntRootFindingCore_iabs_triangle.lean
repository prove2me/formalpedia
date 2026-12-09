-- Prove2me | solution 1 for IntRootFindingCore.iabs_triangle
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:54:28.280173+00:00
-- url     : https://prove2.me/submissions/148cb676-bfcc-43e1-b1b5-5ea95648f0c4

import Definitions.hex_96.hex_ad.Def_IntRootFindingCore_9PVRQA

open IntRootFindingCore

theorem solution (a b : Int) : iabs (a + b) ≤ iabs a + iabs b := by
  unfold iabs; split <;> split <;> split <;> omega
