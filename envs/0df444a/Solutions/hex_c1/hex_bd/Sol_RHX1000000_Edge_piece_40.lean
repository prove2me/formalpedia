-- Prove2me | solution 1 for RHX1000000.Edge.piece_40
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T04:53:18.6725+00:00
-- url     : https://prove2.me/submissions/9eb16a24-c5f7-403c-ada9-d820397d894a

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_15.hex_0f.Thm_RHX1000000_Run_E40_blk0
import Theorems.hex_8a.hex_7a.Thm_RHX1000000_Run_E40_blk1
import Theorems.hex_b6.hex_fc.Thm_RHX1000000_Run_E40_blk2
import Theorems.hex_db.hex_24.Thm_RHX1000000_Run_E40_blk3
import Theorems.hex_8a.hex_28.Thm_RHX1000000_Run_E40_blk4
import Theorems.hex_32.hex_b0.Thm_RHX1000000_Run_E40_blk5
import Theorems.hex_cc.hex_c4.Thm_RHX1000000_Run_E40_blk6
import Theorems.hex_ef.hex_15.Thm_RHX1000000_Run_E40_blk7
import Theorems.hex_76.hex_6d.Thm_RHX1000000_Run_E40_blk8
import Theorems.hex_da.hex_61.Thm_RHX1000000_Run_E40_blk9
import Theorems.hex_8f.hex_01.Thm_RHX1000000_Run_E40_run
import Theorems.hex_93.hex_54.Thm_RHX_accBeq_eq
import Theorems.hex_05.hex_a8.Thm_RHX_accsBeq_eq
import Theorems.hex_22.hex_be.Thm_RHX_boxOK_of_run
import Theorems.hex_fd.hex_63.Thm_RHX_cellOK_of_run
import Theorems.hex_89.hex_99.Thm_RHX_pieceJ_of
import Theorems.hex_dd.hex_3a.Thm_RHX_pieceOK_of
import Theorems.hex_14.hex_7a.Thm_RHX_pieceOK_of_run
import Theorems.hex_71.hex_2a.Thm_RHX_runO_add
import Theorems.hex_4a.hex_49.Thm_RHX_runO_chain
import Theorems.hex_ae.hex_a7.Thm_RHX_runO_succ
import Theorems.hex_4e.hex_19.Thm_RHX_stoBeq_eq
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open ArbEcon.Off

namespace RHX1000000.Edge.P40
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 40) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E40.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 40) (RHX1000000.Edge.E.pc 40) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (40 + 1)) (RHX1000000.Edge.E.pc 40) = true := by decide +kernel
end RHX1000000.Edge.P40

theorem RHX1000000.Edge.piece_40 : H11K.pieceJ RHX1000000.Edge.E 40 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P40.ok RHX1000000.Edge.P40.i1 RHX1000000.Edge.P40.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 40 = true := by
  apply RHX1000000.Edge.piece_40 <;> assumption
