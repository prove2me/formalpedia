-- Prove2me | Theorems.hex_21.hex_d1.Thm_Formalism_MainNotions_N_bloch_kato_annihilators_of
-- name    : Formalism.MainNotions.N.bloch_kato_annihilators_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T04:10:41.973679+00:00
-- url     : https://prove2.me/theorems/21d1a697-5de5-43fa-a353-66b28e6935da
-- title:
--   N: bloch kato annihilators of
-- statement:
--   The N construction uses the bloch kato annihilators of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/GaloisConditionFiveExtraOf.lean#L44-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/GaloisConditionFiveExtraOf.lean#L44-L48

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_bb.hex_c5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_GaloisConditionFiveExtraOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open NumberField IsDedekindDomain

theorem Formalism.MainNotions.N.bloch_kato_annihilators_of (D : D7) (i : D.nd.Loc) (h55 : Formalism.MainNotions.LocalSituation.Conclusion5 D) (hT : Formalism.MainNotions.LocalSituation.adm3 D)
    (hDim : Formalism.MainNotions.TruncatedSeriesCountingBounds.adm8 D) (hO : LitGoodO) : Formalism.MainNotions.TruncatedSeriesCountingIdentities.admBK (D := D) i := by sorry
