-- Prove2me | solution 1 for RHX1000000.Run.E13.blk4
-- status  : ACCEPTED   (prove)
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T02:02:05.841008+00:00
-- url     : https://prove2.me/submissions/925ab054-6421-48f0-aae3-bcec7e84d6df

import Definitions.hex_99.hex_32.Def_RHX1E6_RunE13
import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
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

namespace RHX1000000.Run.E13
theorem c25 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨51, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 5000 S24) S25 = true := by decide +kernel
theorem c26 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨51, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 5000 S25) S26 = true := by decide +kernel
theorem c27 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨51, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 5000 S26) S27 = true := by decide +kernel
theorem c28 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨51, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 5000 S27) S28 = true := by decide +kernel
theorem c29 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨51, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 5000 S28) S29 = true := by decide +kernel
theorem c30 : RHX.stoBeq (runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨51, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 5000 S29) S30 = true := by decide +kernel

theorem blk4 : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨51, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 30000 S24 = S30 := by
  have h25 := RHX.stoBeq_eq c25
  have h26 := RHX.runO_chain _ _ (a := 5000) (b := 5000) h25 (RHX.stoBeq_eq c26)
  have h27 := RHX.runO_chain _ _ (a := 10000) (b := 5000) h26 (RHX.stoBeq_eq c27)
  have h28 := RHX.runO_chain _ _ (a := 15000) (b := 5000) h27 (RHX.stoBeq_eq c28)
  have h29 := RHX.runO_chain _ _ (a := 20000) (b := 5000) h28 (RHX.stoBeq_eq c29)
  have h30 := RHX.runO_chain _ _ (a := 25000) (b := 5000) h29 (RHX.stoBeq_eq c30)
  exact h30

end RHX1000000.Run.E13
open ArbEcon.Off RHX1000000 RHX1000000.Run RHX1000000.Run.E13 in
theorem solution : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨51, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 30000 S24 = S30 := by
  apply RHX1000000.Run.E13.blk4 <;> assumption
