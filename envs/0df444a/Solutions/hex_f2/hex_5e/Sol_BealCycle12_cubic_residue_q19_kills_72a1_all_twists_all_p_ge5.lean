-- Prove2me | solution 1 for BealCycle12.cubic_residue_q19_kills_72a1_all_twists_all_p_ge5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:49:01.26212+00:00
-- url     : https://prove2.me/submissions/539660c6-4bbc-4380-b359-3cdf5c163043

import Definitions.hex_53.hex_40.Def_BealCycle12_974SEE

open BealCycle12

theorem solution :
    checkCubicFrobeniusGapQ19Nat = true := by
  decide
