-- Prove2me | solution 1 for Formalism.FourierDecayAlt.TL.eff_Dr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:46:48.643835+00:00
-- url     : https://prove2.me/submissions/fba3743f-5b7d-48ce-9d8b-810e7b9c69d6

import Definitions.hex_52.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FnComm
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
import Theorems.hex_cd.hex_d0.Thm_Formalism_FourierDecayAlt_TL_vecP
import Theorems.hex_f0.hex_fe.Thm_Formalism_FourierDecayAlt_TL_vecM
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_6d.hex_3d.Thm_Formalism_FourierDecayAlt_P_RuleGD_Dri_Dr
import Theorems.hex_26.hex_69.Thm_Formalism_FourierDecayAlt_P_RuleGD_comm_Dr
import Theorems.hex_84.hex_79.Thm_Formalism_FourierDecayAlt_P_RuleGD_fns_Dr
import Theorems.hex_05.hex_65.Thm_Formalism_FourierDecayAlt_P_RuleGD_p_Dr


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
theorem _root_.solution (L : LevelData A r) : Eff L (cDr L) 1 0 := by
  have hfix : ∀ x, x * L.Dr = L.Dr * x → cDr L x = x := fun x hx => by
    show L.Dri * x * L.Dr = x
    rw [mul_assoc, hx, ← mul_assoc, Formalism.FourierDecayAlt.P.RuleGD.Dri_Dr L, one_mul]
  have hal : ∀ z, cDr L (algebraMap ℂ A z) = algebraMap ℂ A z := fun z => hfix _ (Algebra.commutes z L.Dr)
  have hf : ∀ x ∈ L.fns, cDr L x = x := fun x hx => hfix _ (Formalism.FourierDecayAlt.P.RuleGD.fns_Dr L hx)
  have hp : ∀ l, cDr L (L.p l) = L.p l + algebraMap ℂ A 1 := by
    intro l
    show L.Dri * _ * L.Dr = _
    rw [mul_assoc, Formalism.FourierDecayAlt.P.RuleGD.p_Dr, one_mul, mul_add, ← mul_assoc, Formalism.FourierDecayAlt.P.RuleGD.Dri_Dr, one_mul, map_one]
  have hpb : ∀ l, cDr L (L.pb l) = L.pb l + algebraMap ℂ A 0 := by
    intro l
    simp only [map_zero, add_zero]
    exact hfix _ (Formalism.FourierDecayAlt.P.RuleGD.comm_Dr L (fun m => L.pb_c l m))
  exact ⟨hal, hf, fun Y => vecP L (cDr L) 1 hal hp hf Y, fun Y => vecM L (cDr L) 0 hal hpb hf Y⟩
end Formalism.FourierDecayAlt.TL
