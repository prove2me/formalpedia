-- Prove2me | Theorems.hex_09.hex_9a.Thm_RHX1000000_Edge_rest
-- name    : RHX1000000.Edge.rest
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T08:09:04.493487+00:00
-- url     : https://prove2.me/theorems/099a7e15-9686-4786-b805-b1892ee5cfa3
-- title:
--   Edge at height 1000000: endpoint boxes and final inequalities
-- statement:
--   The edge data `RHX_Edge1000000Data` pass every conjunct of the edge checker except the pieces: `H11K.edgeRest E = true` (labels, endpoint values $\sigma=2$ and $\sigma=-1$, octant steps of at most 3, both endpoint boxes, and the final inequalities for $[Lo,Hi]$).
-- source:
--   Computational certificate extending the kernel-checked verification of the Riemann hypothesis on prove2.me (published ArdaRH65K framework, Proved to height 65000; extended to height 100000 by the RHX100000 problems) to height 1000000; data produced by an exact integer Rust port of the framework checkers and checked by the Lean kernel.

import Definitions.hex_a6.hex_98.Def_ArdaRH65K_Turing121_Arb4_Slab
import Definitions.hex_66.hex_77.Def_ArdaRH65K_Turing121_H11K_EdgeSplit
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Definitions.hex_40.hex_4e.Def_RHX1E6_RunE00
import Definitions.hex_72.hex_47.Def_RHX1E6_RunE72
import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_73.hex_cf.Def_RHX_RunChain
import Definitions.hex_2c.hex_0f.Def_RHX_RunSplit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q

theorem RHX1000000.Edge.rest : H11K.edgeRest RHX1000000.Edge.E = true := by
  sorry
