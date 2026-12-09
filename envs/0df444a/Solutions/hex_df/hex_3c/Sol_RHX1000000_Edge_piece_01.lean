-- Prove2me | solution 1 for RHX1000000.Edge.piece_01
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T01:09:46.808141+00:00
-- url     : https://prove2.me/submissions/e903011b-fb8d-4a9f-9b46-cfd163e42554

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_8e.hex_05.Thm_RHX1000000_Run_E01_blk0
import Theorems.hex_89.hex_ed.Thm_RHX1000000_Run_E01_blk1
import Theorems.hex_d7.hex_a1.Thm_RHX1000000_Run_E01_blk2
import Theorems.hex_51.hex_68.Thm_RHX1000000_Run_E01_blk3
import Theorems.hex_08.hex_16.Thm_RHX1000000_Run_E01_blk4
import Theorems.hex_79.hex_b0.Thm_RHX1000000_Run_E01_blk5
import Theorems.hex_ba.hex_e2.Thm_RHX1000000_Run_E01_blk6
import Theorems.hex_04.hex_65.Thm_RHX1000000_Run_E01_blk7
import Theorems.hex_59.hex_fe.Thm_RHX1000000_Run_E01_blk8
import Theorems.hex_13.hex_07.Thm_RHX1000000_Run_E01_blk9
import Theorems.hex_8a.hex_17.Thm_RHX1000000_Run_E01_run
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

namespace RHX1000000.Edge.P01
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 1) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E01.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 1) (RHX1000000.Edge.E.pc 1) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (1 + 1)) (RHX1000000.Edge.E.pc 1) = true := by decide +kernel
end RHX1000000.Edge.P01

theorem RHX1000000.Edge.piece_01 : H11K.pieceJ RHX1000000.Edge.E 1 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P01.ok RHX1000000.Edge.P01.i1 RHX1000000.Edge.P01.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 1 = true := by
  apply RHX1000000.Edge.piece_01 <;> assumption
