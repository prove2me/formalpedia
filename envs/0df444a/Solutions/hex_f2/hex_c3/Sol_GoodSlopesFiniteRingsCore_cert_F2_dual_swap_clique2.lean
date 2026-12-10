-- Prove2me | solution 1 for GoodSlopesFiniteRingsCore.cert_F2_dual_swap_clique2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:14:41.025262+00:00
-- url     : https://prove2.me/submissions/5ad74ae0-f494-4c17-9ac2-ed6dd763de3e

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S

open GoodSlopesFiniteRingsCore

theorem solution :
    let gs := goodSlopeList 4 f2DualAdd f2DualMul f2DualSwap
    gs.length == 2 &&
    verifyUnitClique gs [0, 3] f2DualUnitDiff 2 = true := by
  decide
