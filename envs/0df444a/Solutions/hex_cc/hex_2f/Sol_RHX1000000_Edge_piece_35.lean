-- Prove2me | solution 1 for RHX1000000.Edge.piece_35
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T04:24:30.877586+00:00
-- url     : https://prove2.me/submissions/6772bf7a-c9a4-4245-8b3e-f7e335e29b31

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_35.hex_85.Thm_RHX1000000_Run_E35_blk0
import Theorems.hex_c6.hex_e9.Thm_RHX1000000_Run_E35_blk1
import Theorems.hex_c9.hex_2e.Thm_RHX1000000_Run_E35_blk2
import Theorems.hex_af.hex_bc.Thm_RHX1000000_Run_E35_blk3
import Theorems.hex_35.hex_3d.Thm_RHX1000000_Run_E35_blk4
import Theorems.hex_bc.hex_59.Thm_RHX1000000_Run_E35_blk5
import Theorems.hex_08.hex_58.Thm_RHX1000000_Run_E35_blk6
import Theorems.hex_1d.hex_b7.Thm_RHX1000000_Run_E35_blk7
import Theorems.hex_07.hex_1c.Thm_RHX1000000_Run_E35_blk8
import Theorems.hex_a2.hex_f5.Thm_RHX1000000_Run_E35_blk9
import Theorems.hex_e7.hex_47.Thm_RHX1000000_Run_E35_run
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

namespace RHX1000000.Edge.P35
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 35) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E35.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 35) (RHX1000000.Edge.E.pc 35) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (35 + 1)) (RHX1000000.Edge.E.pc 35) = true := by decide +kernel
end RHX1000000.Edge.P35

theorem RHX1000000.Edge.piece_35 : H11K.pieceJ RHX1000000.Edge.E 35 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P35.ok RHX1000000.Edge.P35.i1 RHX1000000.Edge.P35.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 35 = true := by
  apply RHX1000000.Edge.piece_35 <;> assumption
