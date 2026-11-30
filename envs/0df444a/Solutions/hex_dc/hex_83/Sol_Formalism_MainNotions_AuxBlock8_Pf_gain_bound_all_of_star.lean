-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.gain_bound_all_of_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:27:38.211041+00:00
-- url     : https://prove2.me/submissions/6d9e3119-a2c9-48ed-ba4c-98e6ff1ac057

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Theorems.hex_8a.hex_3b.Thm_Formalism_MainNotions_AuxBlock8_Pf_basics
import Theorems.hex_5d.hex_fb.Thm_Formalism_MainNotions_AuxBlock8_Pf_gain_bound_at_of_star
import Theorems.hex_61.hex_15.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_one_lt_a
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
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (P : ParameterChoice' D L) (X : Inst D L) (K : Consts) (hK : K.Nonneg) (Ce C bo : ℝ) (hCe : 0 ≤ Ce)
    (hN : GainBoundConstants K (Ce + 1) C bo) (h9 : adm9 D L X Ce) (hStar : StarAll X K C bo) : GainBoundAllUniform X K C bo := by
  have hXa : L.sc.X'' D.R.n ≤ L.sc.a := by
    obtain ⟨_, _, _, hw500, _⟩ := basics P
    unfold Scale.X''
    exact div_le_self (le_trans zero_le_one (sc_one_lt_a L.sc).le) (by linarith)
  exact fun a b hW => gain_bound_at_of_star P X K hK (Ce + 1) C bo (by linarith) hN
    (fun p hp hpX => h9.1 p hp (le_trans hpX hXa)) a b hW (fun p hc t0 ht0 j hj => hStar a b hW p hc t0 ht0 j hj)
end Formalism.MainNotions.AuxBlock8.Pf
