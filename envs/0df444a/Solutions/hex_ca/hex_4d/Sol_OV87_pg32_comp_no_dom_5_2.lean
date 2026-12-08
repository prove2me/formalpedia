-- Prove2me | solution 2 for OV87.pg32_comp_no_dom_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:51:48.792749+00:00
-- url     : https://prove2.me/submissions/7f287254-2261-4306-819c-af5741ff8bb6

import Definitions.hex_dd.hex_68.Def_OV87

open OV87
theorem solution : no5DomCompPG32 = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
