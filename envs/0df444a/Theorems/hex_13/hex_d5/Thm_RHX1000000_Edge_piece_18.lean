-- Prove2me | Theorems.hex_13.hex_d5.Thm_RHX1000000_Edge_piece_18
-- name    : RHX1000000.Edge.piece_18
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T02:32:08.525687+00:00
-- url     : https://prove2.me/theorems/13d50c74-6583-4ee5-88ac-9b70f79e1fbc
-- title:
--   Edge piece 18 at height 1000000 passes the piece checker
-- statement:
--   Octant piece 18 of the edge data `RHX_Edge1000000Data` passes the framework's piece checker:
--
--   $$
--   \texttt{H11K.pieceJ}\ E\ 18=\texttt{true},
--   $$
--
--   that is, the Euler–Maclaurin evaluation of $\zeta$ at the piece centre with $N=300000$ terms, the octant check of the Taylor model on the piece disc, the remainder and budget side conditions, and both breakpoints inside the piece radius.
-- source:
--   Computational certificate extending the kernel-checked verification of the Riemann hypothesis on prove2.me (published ArdaRH65K framework, Proved to height 65000; extended to height 100000 by the RHX100000 problems) to height 1000000; data produced by an exact integer Rust port of the framework checkers and checked by the Lean kernel.

import Definitions.hex_66.hex_77.Def_ArdaRH65K_Turing121_H11K_EdgeSplit
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Definitions.hex_85.hex_91.Def_RHX1E6_RunE18
import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_73.hex_cf.Def_RHX_RunChain
import Definitions.hex_2c.hex_0f.Def_RHX_RunSplit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open ArbEcon.Off

theorem RHX1000000.Edge.piece_18 : H11K.pieceJ RHX1000000.Edge.E 18 = true := by
  sorry
