-- Prove2me | solution 1 for Formalism.FourierDecayAlt.TL.eff_Zb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:46:48.356098+00:00
-- url     : https://prove2.me/submissions/4fc6db7a-6972-4d20-af3d-7a3488223b3a

import Definitions.hex_52.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FnComm
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
import Theorems.hex_cd.hex_d0.Thm_Formalism_FourierDecayAlt_TL_vecP
import Theorems.hex_f0.hex_fe.Thm_Formalism_FourierDecayAlt_TL_vecM
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero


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
theorem _root_.solution (L : LevelData A r) : Eff L (cZb L) 0 0 := by
  have hfix : ∀ x, x * L.ζb = L.ζb * x → cZb L x = x := fun x hx => by
    show L.ζbi * x * L.ζb = x
    rw [mul_assoc, hx, ← mul_assoc, L.ζbi_ζb, one_mul]
  have hal : ∀ z, cZb L (algebraMap ℂ A z) = algebraMap ℂ A z := fun z => hfix _ (Algebra.commutes z L.ζb)
  have hf : ∀ x ∈ L.fns, cZb L x = x := fun x hx => hfix _ (L.fns_comm x hx L.ζb (by simp))
  have hp : ∀ l, cZb L (L.p l) = L.p l + algebraMap ℂ A 0 := by
    intro l
    simp only [map_zero, add_zero]
    exact hfix _ (L.p_ζb l)
  have hpb : ∀ l, cZb L (L.pb l) = L.pb l + algebraMap ℂ A 0 := by
    intro l
    simp only [map_zero, add_zero]
    exact hfix _ (L.pb_ζb l)
  exact ⟨hal, hf, fun Y => vecP L (cZb L) 0 hal hp hf Y, fun Y => vecM L (cZb L) 0 hal hpb hf Y⟩
end Formalism.FourierDecayAlt.TL
