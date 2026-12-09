-- Prove2me | Theorems.hex_0e.hex_7d.Thm_RHX1000000_Run_C00_blk5
-- name    : RHX1000000.Run.C00.blk5
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T08:14:53.901726+00:00
-- url     : https://prove2.me/theorems/0e7d4142-04d5-4d52-8e47-b53e0c2082d6
-- title:
--   Evaluator run at the centre of slab cell 0 at height 1000000, block 5
-- statement:
--   The framework's offline Euler–Maclaurin evaluator with the configuration of slab cell 0 at height $10^6$, run for $30000$ steps from the state `S30`, ends in the state `S36` (states from the definitions `RHX1E6_RunC00`).
-- source:
--   Computational certificate extending the kernel-checked verification of the Riemann hypothesis on prove2.me (published ArdaRH65K framework, Proved to height 65000; extended to height 100000 by the RHX100000 problems) to height 1000000; data produced by an exact integer Rust port of the framework checkers and checked by the Lean kernel.

import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Definitions.hex_6e.hex_95.Def_RHX1E6_RunC00
import Definitions.hex_73.hex_cf.Def_RHX_RunChain
import Definitions.hex_2c.hex_0f.Def_RHX_RunSplit
import Definitions.hex_69.hex_82.Def_RHX_Slab1000000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open ArbEcon.Off

namespace RHX1000000.Run.C00

theorem blk5 : runO (ArbEcon.OrderK.cfg64 16384000025 14) (⟨21, 0, 40, 2 ^ 2560, 256⟩ : ArbEcon.Off.OCfg) 30000 S30 = S36 := by
  sorry

end RHX1000000.Run.C00
