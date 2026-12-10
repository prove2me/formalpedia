-- Prove2me | solution 1 for GoodSlopesFiniteRingsCore.cert_F3_dual_swap_clique3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:14:57.656209+00:00
-- url     : https://prove2.me/submissions/0e118c8f-6dae-4aa9-943c-6a8f77341592

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S

open GoodSlopesFiniteRingsCore

theorem solution :
    let gs := goodSlopeList 9 f3DualAdd f3DualMul f3DualSwap
    gs.length == 6 &&
    verifyUnitClique gs [0, 4, 7] f3DualUnitDiff 3 &&
    verifyUnitClique gs [1, 5, 8] f3DualUnitDiff 3 = true := by
  decide
