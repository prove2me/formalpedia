-- Prove2me | solution 1 for Formalism.FourierDecayAlt.TL.eff_Drb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:46:45.080065+00:00
-- url     : https://prove2.me/submissions/2e1c2d65-d2c5-4d4e-a6a5-291c7d224bce

import Definitions.hex_52.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FnComm
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
import Theorems.hex_cd.hex_d0.Thm_Formalism_FourierDecayAlt_TL_vecP
import Theorems.hex_f0.hex_fe.Thm_Formalism_FourierDecayAlt_TL_vecM
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_b3.hex_0c.Thm_Formalism_FourierDecayAlt_P_RuleGD_Drbi_Drb
import Theorems.hex_72.hex_ad.Thm_Formalism_FourierDecayAlt_P_RuleGD_comm_Drb
import Theorems.hex_7f.hex_5a.Thm_Formalism_FourierDecayAlt_P_RuleGD_fns_Drb
import Theorems.hex_8b.hex_f3.Thm_Formalism_FourierDecayAlt_P_RuleGD_pb_Drb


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
theorem _root_.solution (L : LevelData A r) : Eff L (cDrb L) 0 1 := by
  have hfix : ∀ x, x * L.Drb = L.Drb * x → cDrb L x = x := fun x hx => by
    show L.Drbi * x * L.Drb = x
    rw [mul_assoc, hx, ← mul_assoc, Formalism.FourierDecayAlt.P.RuleGD.Drbi_Drb L, one_mul]
  have hal : ∀ z, cDrb L (algebraMap ℂ A z) = algebraMap ℂ A z := fun z => hfix _ (Algebra.commutes z L.Drb)
  have hf : ∀ x ∈ L.fns, cDrb L x = x := fun x hx => hfix _ (Formalism.FourierDecayAlt.P.RuleGD.fns_Drb L hx)
  have hp : ∀ l, cDrb L (L.p l) = L.p l + algebraMap ℂ A 0 := by
    intro l
    simp only [map_zero, add_zero]
    exact hfix _ (Formalism.FourierDecayAlt.P.RuleGD.comm_Drb L (fun m => L.p_cb l m))
  have hpb : ∀ l, cDrb L (L.pb l) = L.pb l + algebraMap ℂ A 1 := by
    intro l
    show L.Drbi * _ * L.Drb = _
    rw [mul_assoc, Formalism.FourierDecayAlt.P.RuleGD.pb_Drb, one_mul, mul_add, ← mul_assoc, Formalism.FourierDecayAlt.P.RuleGD.Drbi_Drb, one_mul, map_one]
  exact ⟨hal, hf, fun Y => vecP L (cDrb L) 0 hal hp hf Y, fun Y => vecM L (cDrb L) 1 hal hpb hf Y⟩
end Formalism.FourierDecayAlt.TL
