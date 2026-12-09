-- Prove2me | solution 1 for RHX1000000.Run.E34.run
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T04:11:46.264472+00:00
-- url     : https://prove2.me/submissions/b040cd10-4738-4d5f-93f4-ed5eaf3c8317

import Theorems.hex_07.hex_2a.Thm_RHX1000000_Run_E34_blk0
import Theorems.hex_7e.hex_fe.Thm_RHX1000000_Run_E34_blk1
import Theorems.hex_04.hex_ea.Thm_RHX1000000_Run_E34_blk2
import Theorems.hex_d7.hex_66.Thm_RHX1000000_Run_E34_blk3
import Theorems.hex_f2.hex_af.Thm_RHX1000000_Run_E34_blk4
import Theorems.hex_71.hex_e2.Thm_RHX1000000_Run_E34_blk5
import Theorems.hex_01.hex_04.Thm_RHX1000000_Run_E34_blk6
import Theorems.hex_53.hex_04.Thm_RHX1000000_Run_E34_blk7
import Theorems.hex_3a.hex_8e.Thm_RHX1000000_Run_E34_blk8
import Theorems.hex_12.hex_dc.Thm_RHX1000000_Run_E34_blk9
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

namespace RHX1000000.Run.E34

theorem run : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨15, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 299998 (StO.init (ArbEcon.OrderK.cfg64 1000000 0) 5) = S60 := by
  have g0 := blk0
  have g1 := RHX.runO_chain _ _ g0 blk1
  have g2 := RHX.runO_chain _ _ g1 blk2
  have g3 := RHX.runO_chain _ _ g2 blk3
  have g4 := RHX.runO_chain _ _ g3 blk4
  have g5 := RHX.runO_chain _ _ g4 blk5
  have g6 := RHX.runO_chain _ _ g5 blk6
  have g7 := RHX.runO_chain _ _ g6 blk7
  have g8 := RHX.runO_chain _ _ g7 blk8
  have g9 := RHX.runO_chain _ _ g8 blk9
  exact g9

end RHX1000000.Run.E34
open ArbEcon.Off RHX1000000 RHX1000000.Run RHX1000000.Run.E34 in
theorem solution : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨15, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 299998 (StO.init (ArbEcon.OrderK.cfg64 1000000 0) 5) = S60 := by
  apply RHX1000000.Run.E34.run <;> assumption
