-- Prove2me | Theorems.hex_2f.hex_f8.Thm_Formalism_MainNotions_RadialChainStatements_AdmF_of
-- name    : Formalism.MainNotions.RadialChainStatements.AdmF_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:57:11.189394+00:00
-- url     : https://prove2.me/theorems/2ff84fa2-588e-5fe4-969f-d3284b7f8ea5
-- title:
--   Radial Chain Statements: Adm F of
-- statement:
--   The Radial Chain Statements construction uses the Adm F of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ResidualIrreducibilityFormsEquivalent.lean#L337-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ResidualIrreducibilityFormsEquivalent.lean#L337-L360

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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions
variable {CB Co Cd Cs Cg₁ Cg₂ c C₁ : ℝ}
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)

theorem Formalism.MainNotions.RadialChainStatements.AdmF_of (Cv C1 C2 : ℝ) (hC1 : 0 < C1) (hCo : 0 < Co) (h25 : ChoiceOfModulusAndDiscriminant.FamilyTargetsAtConstants Fm CB)
    (h25b : RadialRules.FamilyTargetsAtConstants Fm CB Cv C1 C2) (hX : PX.S1 CB Co Cd Cs Cg₁ Cg₂)
    (hd : ∀ x (i : Fm.Ix x), PX.decay (Fm.D x i) c C₁) (hL : PX.ClassicalAnalysisAndRepresentationTheorems) :
    RadialChainStatements.AdmF Fm CB Co Cd Cv C1 C2 Cs c C₁ Cg₁ Cg₂ := by sorry
