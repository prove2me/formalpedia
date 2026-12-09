-- Prove2me | solution 1 for RHX1000000.Slab.cell_01
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T08:43:28.572673+00:00
-- url     : https://prove2.me/submissions/5d1c11ef-be30-48ec-b760-f1180cdd4126

import Definitions.hex_69.hex_82.Def_RHX_Slab1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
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
import Theorems.hex_f8.hex_03.Thm_RHX1000000_Run_C01_run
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

namespace RHX1000000.Slab.C01
end RHX1000000.Slab.C01

theorem RHX1000000.Slab.cell_01 : Arb4.cellOK RHX1000000.Slab.S 1 = true :=
  RHX.cellOK_of_run _ _ _ RHX1000000.Run.C01.run (by decide +kernel)
open ArbEcon.Off in
theorem solution : Arb4.cellOK RHX1000000.Slab.S 1 = true := by
  apply RHX1000000.Slab.cell_01 <;> assumption
