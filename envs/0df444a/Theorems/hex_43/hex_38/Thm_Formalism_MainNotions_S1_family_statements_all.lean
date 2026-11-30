-- Prove2me | Theorems.hex_43.hex_38.Thm_Formalism_MainNotions_S1_family_statements_all
-- name    : Formalism.MainNotions.S1.family_statements_all
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:48:29.943169+00:00
-- url     : https://prove2.me/theorems/4338096c-0ef5-4b7c-9076-ad0a108fea5e
-- title:
--   S1: family statements all
-- statement:
--   The S1 construction uses the family statements all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ResidualIrreducibilityFormsEquivalent.lean#L472-L495
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ResidualIrreducibilityFormsEquivalent.lean#L472-L495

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

theorem Formalism.MainNotions.S1.family_statements_all {CB Co Cd Cs Cg₁ Cg₂ c C₁ eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Gm : HereditaryPositivity.GM) (Ks : ℕ)
    (CL Ca Cv C1 C2 E₀ Eg E₁ E₂ E₃ Gg GI C0 CA C C' Ch Aw Cu Bg Bq Bg' B1 B2 Bb BB2 Bgf Bf Ss C₃ : ℝ) (hC1 : 0 < C1) (hCo : 0 < Co)
    (s25a : ChoiceOfModulusAndDiscriminant.FamilyStatementAtConstants Fm CL Ca) (s25 : ChoiceOfModulusAndDiscriminant.FamilyStatementAtConstants Fm CL CB) (s25b : RadialRules.FamilyStatementAtConstants Fm CL Ca CB Cv C1 C2)
    (s07c : RadialRuleConsequences.KudlaFamilyStatement Fm CB Co Cd Cv C1 C2 Cs c C₁ Gg GI C0 CA)
    (s07b : HereditaryPositivity.KudlaFamilyStatement Fm Gm CB Co Cd Cv C1 C2 Cs c C₁ Ks E₀ Eg E₁ E₂ E₃)
    (s07a : BlockEstimateTheorem.KudlaFamilyStatement Fm Gm Ks CB Co Cd Cv C1 C2 Cs c C₁ Cg₁ Cg₂ E₀ Eg E₁ E₂ E₃ C C')
    (s47 : OnePlaceEstimates.FamilyStatementAtConstants Fm Gm CB Co Cd C0 CA Cg₁ Cg₂ c C₁ Ks E₀ Eg E₁ E₂ E₃ Ss C₃ Ch Aw Cu Bg Bq Bg' B1 B2 Bb BB2 Bgf Bf)
    (hBL : PX.lemmaB CL) (hX : PX.S1 CB Co Cd Cs Cg₁ Cg₂) (hd : ∀ x (i : Fm.Ix x), PX.decay (Fm.D x i) c C₁)
    (hp : ∀ x (i : Fm.Ix x), PX.topPos (Fm.D x i) Gm Ks E₀ Eg)
    (hw : ∀ x (i : Fm.Ix x), PX.topWave (Fm.D x i) Gm Ks E₀ Eg)
    (hl : ∀ x (i : Fm.Ix x), PX.lowPos (Fm.D x i) Ks E₀ Eg) (h71 : ∀ x (i : Fm.Ix x), PX.LettersOnCells (Fm.D x i) CB)
    (hs : ∀ x (i : Fm.Ix x), PX.shortGrids (Fm.D x i) Gm CB Ss C₃)
    (h3d : ∀ x (i : Fm.Ix x), PX.s3d0 (Fm.D x i) Ch Bg Bq) (hL : PX.ClassicalAnalysisAndRepresentationTheorems) :
    ChoiceOfModulusAndDiscriminant.FamilyTargetsAtConstants Fm CB ∧ RadialRules.FamilyTargetsAtConstants Fm CB Cv C1 C2 ∧ (RadialRuleConsequences.ConclusionF1 Fm Gg GI ∧ RadialRuleConsequences.ConclusionF2 Fm C0 CA) ∧
      HereditaryPositivity.OrbitValuationBound Fm Gm Ks E₀ Eg E₁ E₂ E₃ ∧ BlockEstimateTheorem.OrbitValuationBound Fm Gm C C' Ks ∧
      OnePlaceEstimates.FamilyTargetsAtConstants Fm Ch Aw Cu Bg Bq Bg' B1 B2 Bb BB2 Bgf Bf := by sorry
