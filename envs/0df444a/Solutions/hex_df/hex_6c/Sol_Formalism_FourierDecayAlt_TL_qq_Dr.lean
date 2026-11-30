-- Prove2me | solution 1 for Formalism.FourierDecayAlt.TL.qq_Dr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:47:00.519636+00:00
-- url     : https://prove2.me/submissions/14184dd9-061a-4f57-8406-41aab9e5a941

import Definitions.hex_52.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FnComm
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
import Theorems.hex_b3.hex_0c.Thm_Formalism_FourierDecayAlt_P_RuleGD_Drbi_Drb
import Theorems.hex_6d.hex_3d.Thm_Formalism_FourierDecayAlt_P_RuleGD_Dri_Dr
import Theorems.hex_26.hex_69.Thm_Formalism_FourierDecayAlt_P_RuleGD_comm_Dr
import Theorems.hex_72.hex_ad.Thm_Formalism_FourierDecayAlt_P_RuleGD_comm_Drb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}
namespace Formalism.FourierDecayAlt.TL
theorem _root_.solution {L : LevelData A r} {st : Start A} (h : AHyp L st) (Y : ℂ) (i j : Fin 2) :
    cDr L (st.QQ Y i j) = st.QQ Y i j ∧ cDrb L (st.QQ Y i j) = st.QQ Y i j := by
  have hc : ∀ m, st.QQ Y i j * L.c m = L.c m * st.QQ Y i j := fun m => h.qq_site Y i j _ (by simp [siteOps])
  have hcb : ∀ m, st.QQ Y i j * L.cb m = L.cb m * st.QQ Y i j := fun m => h.qq_site Y i j _ (by simp [siteOps])
  refine ⟨?_, ?_⟩
  · show L.Dri * st.QQ Y i j * L.Dr = _
    rw [mul_assoc, Formalism.FourierDecayAlt.P.RuleGD.comm_Dr L hc, ← mul_assoc, Formalism.FourierDecayAlt.P.RuleGD.Dri_Dr, one_mul]
  · show L.Drbi * st.QQ Y i j * L.Drb = _
    rw [mul_assoc, Formalism.FourierDecayAlt.P.RuleGD.comm_Drb L hcb, ← mul_assoc, Formalism.FourierDecayAlt.P.RuleGD.Drbi_Drb, one_mul]
end Formalism.FourierDecayAlt.TL
