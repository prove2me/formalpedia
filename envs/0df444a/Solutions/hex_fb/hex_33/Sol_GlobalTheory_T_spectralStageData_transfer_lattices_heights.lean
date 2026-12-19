-- Prove2me | solution 1 for GlobalTheory.T.spectralStageData_transfer_lattices_heights
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T09:04:50.611798+00:00
-- url     : https://prove2.me/submissions/36be1d14-69f2-4438-a60f-207a769b4a4f

import Mathlib
import Definitions.hex_c7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpectralStageDataTransferLatticesHeights
import Definitions.hex_65.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_UpLReStage
import Definitions.hex_a8.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpectralStageDataTransferLatticesHeightsStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_95.hex_4d.Thm_GlobalTheory_Mem_SRe_SxPass_sxMv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Mem.SRe.SxMv := by
  first | exact @GlobalTheory.Mem.SRe.SxPass.sxMv | exact GlobalTheory.Mem.SRe.SxPass.sxMv | (intros; apply GlobalTheory.Mem.SRe.SxPass.sxMv <;> assumption)
end _root_.GlobalTheory.T
