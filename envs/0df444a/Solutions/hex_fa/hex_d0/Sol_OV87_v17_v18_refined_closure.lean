-- Prove2me | solution 1 for OV87.v17_v18_refined_closure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:34:27.121346+00:00
-- url     : https://prove2.me/submissions/1206ac51-84e3-4daa-b60b-45675c6a31aa

import Definitions.hex_dd.hex_68.Def_OV87

open OV87 in
theorem solution :
    refinedClosedAt 17 = true ∧ refinedClosedAt 18 = true := by
  decide
