-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.norm_psiStar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:06:19.11647+00:00
-- url     : https://prove2.me/submissions/0ebbf09e-c238-4917-aebc-a03665123144

import Definitions.hex_3e.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiCStarMul
import Definitions.hex_75.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceContOn
import Definitions.hex_07.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChiLIntegrable
import Theorems.hex_cb.hex_4d.Thm_Formalism_FourierDecayAlt_P_PBM_norm_psi
import Theorems.hex_0c.hex_5d.Thm_Formalism_FourierDecayAlt_P_PBM_norm_Gpsi
import Theorems.hex_e9.hex_cf.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Lim_norm_psi
import Theorems.hex_dc.hex_7b.Thm_Formalism_FourierDecayAlt_P_MeanNormSquaredBound_norm_psi
import Theorems.hex_0d.hex_7b.Thm_Formalism_FourierDecayAlt_P_PBM_psiStar_zero
import Theorems.hex_e2.hex_e3.Thm_Formalism_FourierDecayAlt_P_SmoothnessOnGoodSet_norm_psi
import Theorems.hex_5e.hex_50.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_norm_psi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (σ : Equiv.Perm (Fin r)) (z z' : Fin (2 * (r + 0 + 0) + k + 1) → ℂ) (ξ : U.Xi k r 0 0 σ) :
    ‖U.psiStar k 0 σ z z' ξ‖ = 1 := by
  rw [psiStar_zero, norm_mul, norm_mul, norm_psi, norm_star, norm_psi, norm_Gpsi]; norm_num
end Formalism.FourierDecayAlt.P.PBM
