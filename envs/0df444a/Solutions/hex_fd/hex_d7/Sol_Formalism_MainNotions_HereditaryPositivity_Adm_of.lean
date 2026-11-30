-- Prove2me | solution 1 for Formalism.MainNotions.HereditaryPositivity.Adm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:43:40.737111+00:00
-- url     : https://prove2.me/submissions/a451725f-190f-4d5c-adbb-8c2dc3dbd2fb

import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Theorems.hex_6e.hex_4b.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_gauge_of
import Theorems.hex_17.hex_f8.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_herm_of
import Theorems.hex_65.hex_ef.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_capelli_of
import Theorems.hex_13.hex_bc.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_top_of
import Theorems.hex_3c.hex_51.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_signs_of
import Theorems.hex_4f.hex_03.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_rtt_of
import Theorems.hex_09.hex_74.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_det_of
import Theorems.hex_6a.hex_6d.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_dual_of
import Theorems.hex_c9.hex_5e.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_wave_of
import Theorems.hex_a4.hex_30.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_frame_of
import Theorems.hex_2a.hex_7f.Thm_Formalism_MainNotions_ChoiceOfModulusAndDiscriminant_pos_of
import Theorems.hex_37.hex_6d.Thm_Formalism_MainNotions_RadialRules_level_tools_of_admitted
import Theorems.hex_75.hex_a3.Thm_Formalism_MainNotions_RadialChainStatements_restriction_dimension_of_division
import Theorems.hex_ca.hex_bb.Thm_Formalism_MainNotions_RadialChainStatements_level_tools_of_admitted
import Theorems.hex_59.hex_59.Thm_Formalism_MainNotions_RadialChainStatements_killer_conditions_of_stable
import Theorems.hex_72.hex_3c.Thm_Formalism_MainNotions_BlockEstimateTheorem_restriction_dimension_of_division
import Theorems.hex_d9.hex_03.Thm_Formalism_MainNotions_BlockEstimateTheorem_level_tools_of_admitted
import Theorems.hex_9d.hex_26.Thm_Formalism_MainNotions_BlockEstimateTheorem_killer_conditions_of_stable
import Theorems.hex_1c.hex_42.Thm_Formalism_MainNotions_HereditaryPositivity_restriction_dimension_of_division
import Theorems.hex_62.hex_16.Thm_Formalism_MainNotions_HereditaryPositivity_level_tools_of_admitted
import Theorems.hex_0a.hex_d9.Thm_Formalism_MainNotions_HereditaryPositivity_killer_conditions_of_stable
import Theorems.hex_9f.hex_ed.Thm_Formalism_MainNotions_RadialRuleConsequences_restriction_dimension_of_division
import Theorems.hex_65.hex_99.Thm_Formalism_MainNotions_RadialRuleConsequences_level_tools_of_admitted
import Theorems.hex_e5.hex_58.Thm_Formalism_MainNotions_RadialRuleConsequences_killer_conditions_of_stable
import Theorems.hex_41.hex_95.Thm_Formalism_MainNotions_OnePlaceEstimates_restriction_dimension_of_division

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions
namespace Formalism.MainNotions
namespace HereditaryPositivity
theorem _root_.solution (D : Formalism.BasicNotions.D7) (Gm : HereditaryPositivity.GM) (CB Co Cd Cv C1 C2 Cs c C₁ : ℝ) (Ks : ℕ) (C₀ Cg : ℝ)
    (hC1 : 0 < C1) (h : ChoiceOfModulusAndDiscriminant.aux₃ D CB) (hb : RadialRules.aux₃ D CB Cv C1 C2)
    (hR : HereditaryPositivity.Rest D Gm CB Co Cd Cs c C₁ Ks C₀ Cg) : HereditaryPositivity.admitted D Gm CB Co Cd Cv C1 C2 Cs c C₁ Ks C₀ Cg := by
  obtain ⟨r1, r2d, r3b, r4a, r8b, r9, r10a, r12c, r12d, r12e, r12f, r12g, r13, r14, r15, r16, r17, r18⟩ := hR
  exact ⟨r1, ⟨ChoiceOfModulusAndDiscriminant.gauge_of h, ChoiceOfModulusAndDiscriminant.herm_of h, ChoiceOfModulusAndDiscriminant.capelli_of h, r2d⟩, ⟨ChoiceOfModulusAndDiscriminant.top_of h, r3b, ChoiceOfModulusAndDiscriminant.signs_of h⟩,
    ⟨r4a, ChoiceOfModulusAndDiscriminant.rtt_of h⟩, ChoiceOfModulusAndDiscriminant.det_of h, HereditaryPositivity.restriction_dimension_of_division D CB h, HereditaryPositivity.level_tools_of_admitted D CB h, ⟨ChoiceOfModulusAndDiscriminant.dual_of h, r8b⟩, r9,
    ⟨r10a, ChoiceOfModulusAndDiscriminant.wave_of h⟩, HereditaryPositivity.killer_conditions_of_stable D CB Cv C1 C2 hC1 hb, ⟨ChoiceOfModulusAndDiscriminant.frame_of h, ChoiceOfModulusAndDiscriminant.pos_of h, r12c, r12d⟩, r12e, r12f,
    r12g, r13, r14, r15, r16, r17, r18⟩
end HereditaryPositivity
end Formalism.MainNotions
