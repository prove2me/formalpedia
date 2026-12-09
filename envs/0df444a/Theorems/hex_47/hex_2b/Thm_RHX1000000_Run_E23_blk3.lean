-- Prove2me | Theorems.hex_47.hex_2b.Thm_RHX1000000_Run_E23_blk3
-- name    : RHX1000000.Run.E23.blk3
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T02:57:52.665446+00:00
-- url     : https://prove2.me/theorems/472bc626-ac7b-4704-bae4-c31a8e79a429
-- title:
--   Evaluator run at the centre of edge piece 23 at height 1000000, block 3
-- statement:
--   The framework's offline Euler–Maclaurin evaluator with the configuration of edge piece 23 at height $10^6$, run for $30000$ steps from the state `S18`, ends in the state `S24` (states from the definitions `RHX1E6_RunE23`).
-- source:
--   Computational certificate extending the kernel-checked verification of the Riemann hypothesis on prove2.me (published ArdaRH65K framework, Proved to height 65000; extended to height 100000 by the RHX100000 problems) to height 1000000; data produced by an exact integer Rust port of the framework checkers and checked by the Lean kernel.

import Definitions.hex_66.hex_77.Def_ArdaRH65K_Turing121_H11K_EdgeSplit
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Definitions.hex_0e.hex_57.Def_RHX1E6_RunE23
import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_73.hex_cf.Def_RHX_RunChain
import Definitions.hex_2c.hex_0f.Def_RHX_RunSplit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open ArbEcon.Off

namespace RHX1000000.Run.E23

theorem blk3 : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨41, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 30000 S18 = S24 := by
  sorry

end RHX1000000.Run.E23
