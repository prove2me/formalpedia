-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfM.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:46:22.639422+00:00
-- url     : https://prove2.me/submissions/1ac80fc4-72d8-4693-a361-95d441a6215d

import Definitions.hex_86.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_GammaZetaNablaCancel
import Definitions.hex_05.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_DetGelfandMatrixEq
import Theorems.hex_59.hex_35.Thm_PositivityTheory_Rg_BcB_F_gamma_zeta_nabla_cancel_GelfM_det_rank_one
import Theorems.hex_a5.hex_18.Thm_PositivityTheory_Rg_BcB_F_gamma_zeta_nabla_cancel_GelfM_det_M
import Theorems.hex_83.hex_74.Thm_PositivityTheory_Rg_BcB_F_gamma_zeta_nabla_cancel_GelfM_det_gelfand_matrix_eq
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Matrix
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel
open PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfM
open PowerSeries
variable {n : ℕ}
namespace PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfM
theorem _root_.solution (l : Fin n → ℂ) :
    Polynomial.coeToPowerSeries.ringHom (GelfH.qm (GelfH.sh (Finset.univ.val.map l))) =
      Polynomial.coeToPowerSeries.ringHom (GelfH.qm (Finset.univ.val.map l)) * (1 - PowerSeries.X * mk (tot (Formalism.REAL.Amat l))) := by
  rw [← det_gelfand_matrix_eq, M1, det_rank_one, det_M]
end PositivityTheory.Rg.BcB.F.gamma_zeta_nabla_cancel.GelfM
