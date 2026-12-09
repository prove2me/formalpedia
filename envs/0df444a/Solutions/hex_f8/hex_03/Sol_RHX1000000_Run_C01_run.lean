-- Prove2me | solution 1 for RHX1000000.Run.C01.run
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T08:37:00.55833+00:00
-- url     : https://prove2.me/submissions/61d4653a-ca4b-42ae-9719-e306a28a6f60

import Theorems.hex_80.hex_4f.Thm_RHX1000000_Run_C01_blk0
import Theorems.hex_67.hex_0c.Thm_RHX1000000_Run_C01_blk1
import Theorems.hex_0f.hex_2d.Thm_RHX1000000_Run_C01_blk2
import Theorems.hex_08.hex_c2.Thm_RHX1000000_Run_C01_blk3
import Theorems.hex_f8.hex_f3.Thm_RHX1000000_Run_C01_blk4
import Theorems.hex_07.hex_cd.Thm_RHX1000000_Run_C01_blk5
import Theorems.hex_42.hex_cf.Thm_RHX1000000_Run_C01_blk6
import Theorems.hex_4d.hex_89.Thm_RHX1000000_Run_C01_blk7
import Theorems.hex_02.hex_d3.Thm_RHX1000000_Run_C01_blk8
import Theorems.hex_f4.hex_5d.Thm_RHX1000000_Run_C01_blk9
import Theorems.hex_93.hex_54.Thm_RHX_accBeq_eq
import Theorems.hex_05.hex_a8.Thm_RHX_accsBeq_eq
import Theorems.hex_22.hex_be.Thm_RHX_boxOK_of_run
import Theorems.hex_fd.hex_63.Thm_RHX_cellOK_of_run
import Theorems.hex_14.hex_7a.Thm_RHX_pieceOK_of_run
import Theorems.hex_71.hex_2a.Thm_RHX_runO_add
import Theorems.hex_4a.hex_49.Thm_RHX_runO_chain
import Theorems.hex_ae.hex_a7.Thm_RHX_runO_succ
import Theorems.hex_4e.hex_19.Thm_RHX_stoBeq_eq
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open ArbEcon.Off

namespace RHX1000000.Run.C01

theorem run : runO (ArbEcon.OrderK.cfg64 16384000025 14) (⟨23, 0, 40, 2 ^ 2560, 256⟩ : ArbEcon.Off.OCfg) 299999 (StO.init (ArbEcon.OrderK.cfg64 16384000025 14) 5) = S60 := by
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

end RHX1000000.Run.C01
open ArbEcon.Off RHX1000000 RHX1000000.Run RHX1000000.Run.C01 in
theorem solution : runO (ArbEcon.OrderK.cfg64 16384000025 14) (⟨23, 0, 40, 2 ^ 2560, 256⟩ : ArbEcon.Off.OCfg) 299999 (StO.init (ArbEcon.OrderK.cfg64 16384000025 14) 5) = S60 := by
  apply RHX1000000.Run.C01.run <;> assumption
