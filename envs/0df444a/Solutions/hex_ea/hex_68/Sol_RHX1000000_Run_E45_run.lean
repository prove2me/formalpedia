-- Prove2me | solution 1 for RHX1000000.Run.E45.run
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T05:25:18.72564+00:00
-- url     : https://prove2.me/submissions/4165ca4a-b5f5-4476-8bd8-755fd5204e94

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

namespace RHX1000000.Run.E45

theorem run : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨19, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 299998 (StO.init (ArbEcon.OrderK.cfg64 1000000 0) 5) = S60 := by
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

end RHX1000000.Run.E45
open ArbEcon.Off RHX1000000 RHX1000000.Run RHX1000000.Run.E45 in
theorem solution : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨19, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 299998 (StO.init (ArbEcon.OrderK.cfg64 1000000 0) 5) = S60 := by
  apply RHX1000000.Run.E45.run <;> assumption
