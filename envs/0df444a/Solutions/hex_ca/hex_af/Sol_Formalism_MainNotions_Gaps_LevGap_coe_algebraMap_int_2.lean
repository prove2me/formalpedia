-- Prove2me | solution 2 for Formalism.MainNotions.Gaps.LevGap.coe_algebraMap_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:11:55.998873+00:00
-- url     : https://prove2.me/submissions/09cb73ea-ad3c-4431-9533-4243795d1626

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
theorem solution (x : 𝓞 F) :
    ((algebraMap (𝓞 F) (𝓞 E) x : 𝓞 E) : E) = algebraMap F E (x : F) := by 
  rfl
