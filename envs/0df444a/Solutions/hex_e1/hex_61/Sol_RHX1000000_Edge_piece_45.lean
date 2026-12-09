-- Prove2me | solution 1 for RHX1000000.Edge.piece_45
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T05:30:32.774986+00:00
-- url     : https://prove2.me/submissions/087409c7-ce23-4980-a574-2a1d37604ae8

import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_99.hex_4e.Thm_RHX1000000_Run_E45_blk0
import Theorems.hex_29.hex_4c.Thm_RHX1000000_Run_E45_blk1
import Theorems.hex_49.hex_dc.Thm_RHX1000000_Run_E45_blk2
import Theorems.hex_83.hex_8f.Thm_RHX1000000_Run_E45_blk3
import Theorems.hex_25.hex_4e.Thm_RHX1000000_Run_E45_blk4
import Theorems.hex_b7.hex_b6.Thm_RHX1000000_Run_E45_blk5
import Theorems.hex_3a.hex_20.Thm_RHX1000000_Run_E45_blk6
import Theorems.hex_33.hex_09.Thm_RHX1000000_Run_E45_blk7
import Theorems.hex_8b.hex_fc.Thm_RHX1000000_Run_E45_blk8
import Theorems.hex_af.hex_cb.Thm_RHX1000000_Run_E45_blk9
import Theorems.hex_ea.hex_68.Thm_RHX1000000_Run_E45_run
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

namespace RHX1000000.Edge.P45
theorem ok : Arb4.pieceOK 1000000 0 300000 RHX1000000.Edge.E.L (RHX1000000.Edge.E.pc 45) = true :=
  RHX.pieceOK_of_run _ _ _ _ _ _ RHX1000000.Run.E45.run (by decide +kernel)
theorem i1 : Arb4.inRad (RHX1000000.Edge.E.x 45) (RHX1000000.Edge.E.pc 45) = true := by decide +kernel
theorem i2 : Arb4.inRad (RHX1000000.Edge.E.x (45 + 1)) (RHX1000000.Edge.E.pc 45) = true := by decide +kernel
end RHX1000000.Edge.P45

theorem RHX1000000.Edge.piece_45 : H11K.pieceJ RHX1000000.Edge.E 45 = true := RHX.pieceJ_of _ _ RHX1000000.Edge.P45.ok RHX1000000.Edge.P45.i1 RHX1000000.Edge.P45.i2
open ArbEcon.Off in
theorem solution : H11K.pieceJ RHX1000000.Edge.E 45 = true := by
  apply RHX1000000.Edge.piece_45 <;> assumption
