-- Prove2me | solution 1 for RHX1000000.Edge.piece_26
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T03:32:48.464282+00:00
-- url     : https://prove2.me/submissions/9874618e-4f5f-4a19-956f-5b17638e590f

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_e2.hex_6c.Thm_RHX1000000_Run_E26_blk0
import Theorems.hex_b7.hex_90.Thm_RHX1000000_Run_E26_blk1
import Theorems.hex_d8.hex_08.Thm_RHX1000000_Run_E26_blk2
import Theorems.hex_fc.hex_10.Thm_RHX1000000_Run_E26_blk3
import Theorems.hex_87.hex_9c.Thm_RHX1000000_Run_E26_blk4
import Theorems.hex_ae.hex_5b.Thm_RHX1000000_Run_E26_blk5
import Theorems.hex_3a.hex_3b.Thm_RHX1000000_Run_E26_blk6
import Theorems.hex_a5.hex_48.Thm_RHX1000000_Run_E26_blk7
import Theorems.hex_99.hex_66.Thm_RHX1000000_Run_E26_blk8
import Theorems.hex_34.hex_6d.Thm_RHX1000000_Run_E26_blk9
import Theorems.hex_7b.hex_c7.Thm_RHX1000000_Run_E26_run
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

namespace RHX1000000.Edge.P26
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 26) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E26.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 26) (RHX1000000.Edge.E.pc 26) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (26 + 1)) (RHX1000000.Edge.E.pc 26) = true := by decide +kernel
end RHX1000000.Edge.P26

theorem RHX1000000.Edge.piece_26 : H11K.pieceJ RHX1000000.Edge.E 26 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P26.ok RHX1000000.Edge.P26.i1 RHX1000000.Edge.P26.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 26 = true := by
  apply RHX1000000.Edge.piece_26 <;> assumption
