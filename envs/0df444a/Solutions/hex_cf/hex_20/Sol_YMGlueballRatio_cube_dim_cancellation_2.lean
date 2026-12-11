-- Prove2me | solution 2 for YMGlueballRatio.cube_dim_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:24:39.964104+00:00
-- url     : https://prove2.me/submissions/4cd9424b-ffaf-41e1-aabd-e71eaab9751c

import Definitions.hex_59.hex_c4.Def_GlueballRatioCerts_8YMAN6

open YMGlueballRatio

theorem solution (d r : Nat) : (d^4 * r) = d^4 * r := rfl
