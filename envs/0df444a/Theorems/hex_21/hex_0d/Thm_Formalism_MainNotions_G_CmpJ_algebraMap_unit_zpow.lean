-- Prove2me | Theorems.hex_21.hex_0d.Thm_Formalism_MainNotions_G_CmpJ_algebraMap_unit_zpow
-- name    : Formalism.MainNotions.G.CmpJ.algebraMap_unit_zpow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:46:45.491286+00:00
-- url     : https://prove2.me/theorems/210d5de2-1316-5e43-ad0d-c34c92878a1b
-- title:
--   Cmp J: algebra Map unit zpow
-- statement:
--   The Cmp J construction uses the algebra Map unit zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/AlgebraMapUnitZpow.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/AlgebraMapUnitZpow.lean#L69-L74

import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_22.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_AlgebraMapUnitZpow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.L2.G.Cmp IsDiscreteValuationRing
variable {LL O Kf : Type} [Field LL] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]

theorem Formalism.MainNotions.G.CmpJ.algebraMap_unit_zpow (η : Oˣ) (n : ℤ) :
    algebraMap O Kf ((η ^ n : Oˣ) : O) = (algebraMap O Kf (η : O)) ^ n := by sorry
