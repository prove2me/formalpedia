-- Prove2me | solution 1 for RHX1000000.Edge.piece_13
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T02:18:10.658384+00:00
-- url     : https://prove2.me/submissions/07b8c0b6-a89d-4cd3-bf29-a6f1bcd698f4

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_e4.hex_86.Thm_RHX1000000_Run_E13_blk0
import Theorems.hex_3e.hex_1c.Thm_RHX1000000_Run_E13_blk1
import Theorems.hex_32.hex_66.Thm_RHX1000000_Run_E13_blk2
import Theorems.hex_43.hex_b6.Thm_RHX1000000_Run_E13_blk3
import Theorems.hex_d0.hex_60.Thm_RHX1000000_Run_E13_blk4
import Theorems.hex_4a.hex_14.Thm_RHX1000000_Run_E13_blk5
import Theorems.hex_5c.hex_43.Thm_RHX1000000_Run_E13_blk6
import Theorems.hex_ec.hex_c1.Thm_RHX1000000_Run_E13_blk7
import Theorems.hex_7b.hex_64.Thm_RHX1000000_Run_E13_blk8
import Theorems.hex_81.hex_0b.Thm_RHX1000000_Run_E13_blk9
import Theorems.hex_bd.hex_bd.Thm_RHX1000000_Run_E13_run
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

namespace RHX1000000.Edge.P13
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 13) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E13.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 13) (RHX1000000.Edge.E.pc 13) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (13 + 1)) (RHX1000000.Edge.E.pc 13) = true := by decide +kernel
end RHX1000000.Edge.P13

theorem RHX1000000.Edge.piece_13 : H11K.pieceJ RHX1000000.Edge.E 13 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P13.ok RHX1000000.Edge.P13.i1 RHX1000000.Edge.P13.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 13 = true := by
  apply RHX1000000.Edge.piece_13 <;> assumption
