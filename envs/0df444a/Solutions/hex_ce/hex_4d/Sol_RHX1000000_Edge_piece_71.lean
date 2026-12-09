-- Prove2me | solution 1 for RHX1000000.Edge.piece_71
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T08:20:59.811338+00:00
-- url     : https://prove2.me/submissions/3424ef3c-15c7-4d0a-877e-8a69659aa510

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_e4.hex_da.Thm_RHX1000000_Run_E71_blk0
import Theorems.hex_06.hex_ae.Thm_RHX1000000_Run_E71_blk1
import Theorems.hex_70.hex_d5.Thm_RHX1000000_Run_E71_blk2
import Theorems.hex_e1.hex_ad.Thm_RHX1000000_Run_E71_blk3
import Theorems.hex_6d.hex_ef.Thm_RHX1000000_Run_E71_blk4
import Theorems.hex_82.hex_17.Thm_RHX1000000_Run_E71_blk5
import Theorems.hex_10.hex_6d.Thm_RHX1000000_Run_E71_blk6
import Theorems.hex_f7.hex_3a.Thm_RHX1000000_Run_E71_blk7
import Theorems.hex_41.hex_f7.Thm_RHX1000000_Run_E71_blk8
import Theorems.hex_21.hex_78.Thm_RHX1000000_Run_E71_blk9
import Theorems.hex_99.hex_0f.Thm_RHX1000000_Run_E71_run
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

namespace RHX1000000.Edge.P71
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 71) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E71.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 71) (RHX1000000.Edge.E.pc 71) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (71 + 1)) (RHX1000000.Edge.E.pc 71) = true := by decide +kernel
end RHX1000000.Edge.P71

theorem RHX1000000.Edge.piece_71 : H11K.pieceJ RHX1000000.Edge.E 71 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P71.ok RHX1000000.Edge.P71.i1 RHX1000000.Edge.P71.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 71 = true := by
  apply RHX1000000.Edge.piece_71 <;> assumption
