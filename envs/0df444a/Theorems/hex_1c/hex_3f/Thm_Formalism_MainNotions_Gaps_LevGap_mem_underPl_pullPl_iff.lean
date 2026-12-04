-- Prove2me | Theorems.hex_1c.hex_3f.Thm_Formalism_MainNotions_Gaps_LevGap_mem_underPl_pullPl_iff
-- name    : Formalism.MainNotions.Gaps.LevGap.mem_underPl_pullPl_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:01:52.50626+00:00
-- url     : https://prove2.me/theorems/1c3f3ea1-9e9e-54a3-844e-969e44312180
-- title:
--   Lev Gap: mem under Pl pull Pl iff
-- statement:
--   The Lev Gap construction uses the mem under Pl pull Pl iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapSplit.lean#L256-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapSplit.lean#L256-L259

import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {E : Type} [Field E] [NumberField E] (F : Subfield E) [NumberField F]
variable {F} (c : E ≃ₐ[ℚ] E) (hF : ∀ x : E, x ∈ F ↔ c x = x) (hc : ∀ x : E, c (c x) = x)

theorem Formalism.MainNotions.Gaps.LevGap.mem_underPl_pullPl_iff (σ : E ≃ₐ[ℚ] E) (w : HeightOneSpectrum (𝓞 E)) (x : 𝓞 F) :
    x ∈ (underPl F (pullPl σ w)).asIdeal ↔ w.valuation E (σ (algebraMap F E (x : F))) < 1 := by sorry
