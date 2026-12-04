-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.StepB.cell_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:21:39.069615+00:00
-- url     : https://prove2.me/submissions/3e84d9df-a87b-4757-8606-85341ee9873b

import Definitions.hex_1f.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepBRules
import Definitions.hex_e9.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialRaisingTopOfParts
import Definitions.hex_dd.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasDerivAtNormPow
import Definitions.hex_c8.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRStepB
import Theorems.hex_90.hex_9c.Thm_Formalism_FourierDecayAlt_P_Qx3_glev_mono
import Theorems.hex_87.hex_2e.Thm_Formalism_FourierDecayAlt_P_Qx3_glev_mul
import Theorems.hex_cc.hex_c7.Thm_Formalism_FourierDecayAlt_P_Qx3_wlist_glev
import Theorems.hex_6c.hex_8a.Thm_Formalism_FourierDecayAlt_P_Qx4_glev_mul
import Theorems.hex_e8.hex_7e.Thm_Formalism_FourierDecayAlt_Q_EabLie_glev_mul
import Theorems.hex_2e.hex_b8.Thm_Formalism_FourierDecayAlt_Q_TPresLie_glev_mul
import Theorems.hex_52.hex_4e.Thm_QmCapCommW_glev_mul
import Theorems.hex_d4.hex_d7.Thm_QnRdSkewW_glev_mul
import Theorems.hex_30.hex_7f.Thm_QnYLeibnizW_glev_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.StepB
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.Qx2 Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open scoped ContDiff
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Mx k r)} (hD : IsOpen D)
namespace Formalism.FourierDecayAlt.P.CutMP.StepB
theorem _root_.solution {c : Fin r → ℂ} (hc : c ∈ OmX r) {g : Mx k r} (hg : g ∈ Glev k r (Fin.last r)) :
    wCell k r (Fin.last r) c * g ∈ Glev k r 0 :=
  Formalism.FourierDecayAlt.P.Qx3.glev_mul (Formalism.FourierDecayAlt.P.Qx3.wlist_glev hc _) (Formalism.FourierDecayAlt.P.Qx3.glev_mono (Fin.zero_le _) hg)
end Formalism.FourierDecayAlt.P.CutMP.StepB
