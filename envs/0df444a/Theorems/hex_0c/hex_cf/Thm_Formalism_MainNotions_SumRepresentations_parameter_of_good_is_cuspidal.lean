-- Prove2me | Theorems.hex_0c.hex_cf.Thm_Formalism_MainNotions_SumRepresentations_parameter_of_good_is_cuspidal
-- name    : Formalism.MainNotions.SumRepresentations.parameter_of_good_is_cuspidal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:09:16.592207+00:00
-- url     : https://prove2.me/theorems/0ccf1050-8305-4189-b84c-314f7bfc66d9
-- title:
--   Sum Representations: parameter of good is cuspidal
-- statement:
--   The Sum Representations construction uses the parameter of good is cuspidal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L522-L588
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ExistsInertiaCharpolyFactorOfTameType.lean#L522-L588

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem Formalism.MainNotions.SumRepresentations.parameter_of_good_is_cuspidal (hT : At.TieLab N A) (i : N.Loc) (σ : what₂.FT) (hg : N.goodRow σ)
    (Sig : List (Part A.CG)) (hS : HasParamW N A i σ Sig) : IsCuspIso N A Sig := by sorry
