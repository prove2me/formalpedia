-- Prove2me | Theorems.hex_38.hex_7f.Thm_RHX1000000_Run_E14_blk4
-- name    : RHX1000000.Run.E14.blk4
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T02:03:14.461735+00:00
-- url     : https://prove2.me/theorems/387f6eb9-27b2-4243-8cbe-a071dff273bc
-- title:
--   Evaluator run at the centre of edge piece 14 at height 1000000, block 4
-- statement:
--   The framework's offline Euler–Maclaurin evaluator with the configuration of edge piece 14 at height $10^6$, run for $30000$ steps from the state `S24`, ends in the state `S30` (states from the definitions `RHX1E6_RunE14`).
-- source:
--   Computational certificate extending the kernel-checked verification of the Riemann hypothesis on prove2.me (published ArdaRH65K framework, Proved to height 65000; extended to height 100000 by the RHX100000 problems) to height 1000000; data produced by an exact integer Rust port of the framework checkers and checked by the Lean kernel.

import Definitions.hex_66.hex_77.Def_ArdaRH65K_Turing121_H11K_EdgeSplit
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Definitions.hex_a9.hex_ca.Def_RHX1E6_RunE14
import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_73.hex_cf.Def_RHX_RunChain
import Definitions.hex_2c.hex_0f.Def_RHX_RunSplit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open ArbEcon.Off

namespace RHX1000000.Run.E14

theorem blk4 : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨25, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 30000 S24 = S30 := by
  sorry

end RHX1000000.Run.E14
