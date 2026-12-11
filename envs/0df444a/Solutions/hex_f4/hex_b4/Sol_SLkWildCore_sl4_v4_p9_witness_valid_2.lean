-- Prove2me | solution 2 for SLkWildCore.sl4_v4_p9_witness_valid
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:25:40.259686+00:00
-- url     : https://prove2.me/submissions/90d51ed5-fe5f-4b31-84d4-9d337e22846d

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution : checkV4_9 = true := by decide
