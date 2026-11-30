-- Prove2me | solution 1 for P2M_Formalism_MainNotions_AuxBlock8_Pf_w___le_5b39ce64b586
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:54:09.875852+00:00
-- url     : https://prove2.me/submissions/5354f56f-a294-4200-b1cf-e07152f122cb

import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Theorems.hex_64.hex_38.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_x_pos
import Theorems.hex_ef.hex_7d.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_sc_b__nonneg_2c11c2965f91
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
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (s : Scale) (n : ℕ) (hn : 1 ≤ n) : s.w'' n ≤ s.b' / s.x ∧ s.b' / s.x ≤ s.b' := by
  have hx := sc_x_pos s
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb := sc_b'_nonneg s
  refine ⟨?_, div_le_self hb s.one_lt_alt.le⟩
  unfold Scale.w''
  exact div_le_div_of_nonneg_left hb hx (le_mul_of_one_le_right hx.le hn')
end Formalism.MainNotions.AuxBlock8.Pf
