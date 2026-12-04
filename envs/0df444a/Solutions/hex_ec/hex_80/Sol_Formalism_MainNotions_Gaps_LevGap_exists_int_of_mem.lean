-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.exists_int_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:55:30.348805+00:00
-- url     : https://prove2.me/submissions/121f2194-a039-44ae-9746-86b4bf2a192c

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
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (y : 𝓞 E) (hy : (y : E) ∈ F) : ∃ y' : 𝓞 F, algebraMap (𝓞 F) (𝓞 E) y' = y := by
  have hint : IsIntegral ℤ (⟨(y : E), hy⟩ : F) := by
    have h : IsIntegral ℤ (y : E) := RingOfIntegers.isIntegral_coe y
    exact (isIntegral_algebraMap_iff (algebraMap F E).injective).1 h
  exact ⟨⟨⟨(y : E), hy⟩, hint⟩, RingOfIntegers.ext rfl⟩
end Formalism.MainNotions.Gaps.LevGap
