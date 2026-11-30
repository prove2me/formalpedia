-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.nd_aT_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:59:55.995059+00:00
-- url     : https://prove2.me/submissions/9c6ad646-8c74-4f1a-8419-805befbe3a8e

import Definitions.hex_68.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdLszLe
import Definitions.hex_1e.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdBNonneg
import Theorems.hex_27.hex_e8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_x_ge
import Theorems.hex_3d.hex_b8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nd_k_ge
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (t : D.host.TT) : (L.aT t : ℝ) ≤ 2 * L.sc.a := by
  have hw := (L.aT_win t).2
  have hx : (1 : ℝ) ≤ L.sc.x := nd_x_ge
  have ha : 0 ≤ L.sc.a := by
    unfold Scale.a Scale.b
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have hk : (1 : ℝ) ≤ (D.R.k : ℝ) := by have := nd_k_ge (D := D); linarith
  have hp : (1 : ℝ) ≤ L.sc.x ^ (Scale.A / 2) := Real.one_le_rpow hx (by unfold Scale.A; norm_num)
  have hd : L.sc.a / ((D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2)) ≤ L.sc.a :=
    div_le_self ha (one_le_mul_of_one_le_of_one_le hk hp)
  linarith
end Formalism.MainNotions.FormalGroupSystem.Pf
