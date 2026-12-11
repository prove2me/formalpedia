-- Prove2me | solution 2 for SLkWildCore.v20_pure_even_sl2_valid_and_wild
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:22:06.52155+00:00
-- url     : https://prove2.me/submissions/ac0bade2-8f82-42a1-88ad-5e7c8c6ab711

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem solution : checkV20 = true := by decide
