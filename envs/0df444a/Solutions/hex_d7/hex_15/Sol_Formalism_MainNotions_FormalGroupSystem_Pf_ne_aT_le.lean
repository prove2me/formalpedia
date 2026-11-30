-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ne_aT_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:00:04.012602+00:00
-- url     : https://prove2.me/submissions/e8daea0e-3725-461b-bcf9-b69b0ac4394a

import Definitions.hex_e6.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PriceBoundLargePrimes
import Definitions.hex_e3.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NeSumLe
import Theorems.hex_1d.hex_55.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ne_k_pos
import Theorems.hex_54.hex_07.Thm_Formalism_BasicNotions_Scale_a_pos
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
theorem _root_.solution (t) : (L.aT t : ℝ) ≤ 2 * L.sc.a := by
  have h1 := (L.aT_win t).2
  have hk := ne_k_pos (D := D)
  have hx : (1 : ℝ) ≤ L.sc.x ^ (Scale.A / 2) :=
    Real.one_le_rpow L.sc.one_lt_alt.le (by unfold Scale.A; norm_num)
  have h2 : L.sc.a / ((D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2)) ≤ L.sc.a :=
    div_le_self L.sc.a_pos.le (by nlinarith)
  linarith
end Formalism.MainNotions.FormalGroupSystem.Pf
