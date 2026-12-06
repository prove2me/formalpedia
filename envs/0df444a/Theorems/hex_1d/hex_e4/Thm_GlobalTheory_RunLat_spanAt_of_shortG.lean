-- Prove2me | Theorems.hex_1d.hex_e4.Thm_GlobalTheory_RunLat_spanAt_of_shortG
-- name    : GlobalTheory.RunLat.spanAt_of_shortG
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T20:09:27.511563+00:00
-- url     : https://prove2.me/theorems/1de429ca-76f5-5397-868d-36cf08f9c0f0
-- title:
--   Run Lat: span At of short G
-- statement:
--   The Run Lat construction uses the span At of short G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LatAtAndSpanAtOfHypC.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/LatAtAndSpanAtOfHypC.lean#L27-L33

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_cf.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SpanInst
import Definitions.hex_37.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFormsFiniteDimensionalOf
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_bf.hex_53.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpA
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_f8.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GamAtOfLawsCore
import Definitions.hex_c8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeightModuleIsLatticeOfShortSeriesSpan
import Definitions.hex_e5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatAtAndSpanAtOfHypC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps GlobalTheory
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.RunLat

theorem GlobalTheory.RunLat.spanAt_of_shortG {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : WeightAlgebra.PJ D B P j)
    (s : 𝓞 B.KO) (w : WeightFamilies.Wt D j) (β : ℝ) (h : WeightAlgebra.ShortG X w (X.Thc s w) β) : PullbackSections.SpanAt X w := by sorry
