-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.result_10_8_refuted
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T12:54:42.381718+00:00
-- url     : https://prove2.me/submissions/450723f0-7470-4298-a117-b5099feab172

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Theorems.hex_63.hex_8c.Thm_Kyprianou_Ch10_Bridges_originalBoundedSupremumScaleCounterexample

set_option autoImplicit false
open Kyprianou.Ch10

/-- The faithful Corollary 10.8 is refuted, not proved.  The proposition
`Kyprianou.Ch10.StageD1Certificates.certCorollary10_8` is exactly the
proposition of the faithful card
`Kyprianou.Ch10.Draft.result_10_8`, and the Proved donor
`Kyprianou.Ch10.Bridges.originalBoundedSupremumScaleCounterexample`
states its negation.  No new mathematics. -/
theorem solution : ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_8 := by
  exact Kyprianou.Ch10.Bridges.originalBoundedSupremumScaleCounterexample
