-- Prove2me | Theorems.hex_36.hex_34.Thm_RHX1000000_Edge_piece_28
-- name    : RHX1000000.Edge.piece_28
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T03:30:22.328847+00:00
-- url     : https://prove2.me/theorems/3634bfd7-1853-425c-b87e-194fa2a4518f
-- title:
--   Edge piece 28 at height 1000000 passes the piece checker
-- statement:
--   Octant piece 28 of the edge data `RHX_Edge1000000Data` passes the framework's piece checker:
--
--   $$
--   \texttt{H11K.pieceJ}\ E\ 28=\texttt{true},
--   $$
--
--   that is, the Euler–Maclaurin evaluation of $\zeta$ at the piece centre with $N=300000$ terms, the octant check of the Taylor model on the piece disc, the remainder and budget side conditions, and both breakpoints inside the piece radius.
-- source:
--   Computational certificate extending the kernel-checked verification of the Riemann hypothesis on prove2.me (published ArdaRH65K framework, Proved to height 65000; extended to height 100000 by the RHX100000 problems) to height 1000000; data produced by an exact integer Rust port of the framework checkers and checked by the Lean kernel.

import Definitions.hex_66.hex_77.Def_ArdaRH65K_Turing121_H11K_EdgeSplit
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Definitions.hex_f3.hex_31.Def_RHX1E6_RunE28
import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_73.hex_cf.Def_RHX_RunChain
import Definitions.hex_2c.hex_0f.Def_RHX_RunSplit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open ArbEcon.Off

theorem RHX1000000.Edge.piece_28 : H11K.pieceJ RHX1000000.Edge.E 28 = true := by
  sorry
