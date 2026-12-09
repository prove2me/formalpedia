-- Prove2me | Theorems.hex_2a.hex_8a.Thm_RHX1000000_Edge_piece_29
-- name    : RHX1000000.Edge.piece_29
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T03:33:55.551299+00:00
-- url     : https://prove2.me/theorems/2a8adada-979f-40ed-9fcc-3589cd8dfd37
-- title:
--   Edge piece 29 at height 1000000 passes the piece checker
-- statement:
--   Octant piece 29 of the edge data `RHX_Edge1000000Data` passes the framework's piece checker:
--
--   $$
--   \texttt{H11K.pieceJ}\ E\ 29=\texttt{true},
--   $$
--
--   that is, the Euler–Maclaurin evaluation of $\zeta$ at the piece centre with $N=300000$ terms, the octant check of the Taylor model on the piece disc, the remainder and budget side conditions, and both breakpoints inside the piece radius.
-- source:
--   Computational certificate extending the kernel-checked verification of the Riemann hypothesis on prove2.me (published ArdaRH65K framework, Proved to height 65000; extended to height 100000 by the RHX100000 problems) to height 1000000; data produced by an exact integer Rust port of the framework checkers and checked by the Lean kernel.

import Definitions.hex_66.hex_77.Def_ArdaRH65K_Turing121_H11K_EdgeSplit
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Definitions.hex_7b.hex_0b.Def_RHX1E6_RunE29
import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_73.hex_cf.Def_RHX_RunChain
import Definitions.hex_2c.hex_0f.Def_RHX_RunSplit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open ArbEcon.Off

theorem RHX1000000.Edge.piece_29 : H11K.pieceJ RHX1000000.Edge.E 29 = true := by
  sorry
