-- Prove2me | Theorems.hex_22.hex_59.Thm_Formalism_MainNotions_Gaps_LevGap_pullPl_mul
-- name    : Formalism.MainNotions.Gaps.LevGap.pullPl_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:01:18.852144+00:00
-- url     : https://prove2.me/theorems/22591f3c-2562-5916-8b96-3c2f7cabcadd
-- title:
--   Lev Gap: pull Pl mul
-- statement:
--   The Lev Gap construction uses the pull Pl mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapSplit.lean#L96-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapSplit.lean#L96-L100

import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Gaps.LG
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.MainNotions.Gaps.LevGap.pullPl_mul (σ τ : E ≃ₐ[ℚ] E) (w : HeightOneSpectrum (𝓞 E)) :
    pullPl (σ * τ) w = pullPl τ (pullPl σ w) := by sorry
