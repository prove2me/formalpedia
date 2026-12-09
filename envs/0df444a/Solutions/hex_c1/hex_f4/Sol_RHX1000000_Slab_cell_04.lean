-- Prove2me | solution 1 for RHX1000000.Slab.cell_04
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T08:59:19.633806+00:00
-- url     : https://prove2.me/submissions/fc698a16-59c1-42e3-8769-54634004ebab

import Definitions.hex_69.hex_82.Def_RHX_Slab1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Theorems.hex_a2.hex_24.Thm_RHX1000000_Run_C04_blk0
import Theorems.hex_19.hex_8f.Thm_RHX1000000_Run_C04_blk1
import Theorems.hex_b5.hex_ed.Thm_RHX1000000_Run_C04_blk2
import Theorems.hex_fa.hex_2d.Thm_RHX1000000_Run_C04_blk3
import Theorems.hex_ee.hex_8b.Thm_RHX1000000_Run_C04_blk4
import Theorems.hex_1a.hex_6c.Thm_RHX1000000_Run_C04_blk5
import Theorems.hex_4c.hex_a8.Thm_RHX1000000_Run_C04_blk6
import Theorems.hex_9d.hex_4d.Thm_RHX1000000_Run_C04_blk7
import Theorems.hex_40.hex_4e.Thm_RHX1000000_Run_C04_blk8
import Theorems.hex_ca.hex_3b.Thm_RHX1000000_Run_C04_blk9
import Theorems.hex_0d.hex_85.Thm_RHX1000000_Run_C04_run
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

namespace RHX1000000.Slab.C04
end RHX1000000.Slab.C04

theorem RHX1000000.Slab.cell_04 : Arb4.cellOK RHX1000000.Slab.S 4 = true :=
  RHX.cellOK_of_run _ _ _ RHX1000000.Run.C04.run (by decide +kernel)
open ArbEcon.Off in
theorem solution : Arb4.cellOK RHX1000000.Slab.S 4 = true := by
  apply RHX1000000.Slab.cell_04 <;> assumption
