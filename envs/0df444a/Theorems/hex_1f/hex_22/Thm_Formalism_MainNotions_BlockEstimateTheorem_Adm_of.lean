-- Prove2me | Theorems.hex_1f.hex_22.Thm_Formalism_MainNotions_BlockEstimateTheorem_Adm_of
-- name    : Formalism.MainNotions.BlockEstimateTheorem.Adm_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:08:43.594521+00:00
-- url     : https://prove2.me/theorems/1f2225f1-7cb9-564c-b6ee-8bdbb59e8af2
-- title:
--   Block Estimate Theorem: Adm of
-- statement:
--   The Block Estimate Theorem construction uses the Adm of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ResidualIrreducibilityFormsEquivalent.lean#L219-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ResidualIrreducibilityFormsEquivalent.lean#L219-L228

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

theorem Formalism.MainNotions.BlockEstimateTheorem.Adm_of (D : Formalism.BasicNotions.D7) (Gm : BlockEstimateTheorem.GM) (Ks : ℕ)
    (CB Co Cd Cv C1 C2 Cs c C₁ Cg₁ Cg₂ E₀ Eg E₁ E₂ E₃ : ℝ) (hC1 : 0 < C1) (h : ChoiceOfModulusAndDiscriminant.aux₃ D CB)
    (hb : RadialRules.aux₃ D CB Cv C1 C2) (hE : HereditaryPositivity.aux₃ D Gm Ks E₀ Eg E₁ E₂ E₃)
    (hR : BlockEstimateTheorem.Rest D Gm Ks CB Co Cd Cs c C₁ Cg₁ Cg₂ E₀ Eg) :
    BlockEstimateTheorem.admitted D Gm Ks CB Co Cd Cv C1 C2 Cs c C₁ Cg₁ Cg₂ E₀ Eg E₁ E₂ E₃ := by sorry
