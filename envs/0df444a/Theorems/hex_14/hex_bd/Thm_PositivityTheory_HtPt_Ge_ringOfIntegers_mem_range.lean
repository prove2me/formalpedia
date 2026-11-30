-- Prove2me | Theorems.hex_14.hex_bd.Thm_PositivityTheory_HtPt_Ge_ringOfIntegers_mem_range
-- name    : PositivityTheory.HtPt.Ge.ringOfIntegers_mem_range
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:47:56.130254+00:00
-- url     : https://prove2.me/theorems/14bdec15-c52c-5bbf-9353-b90e120173f2
-- title:
--   Ge: ring Of Integers mem range
-- statement:
--   The Ge construction uses the ring Of Integers mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FinrankDualEqOfProjective.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FinrankDualEqOfProjective.lean#L32-L38

import Mathlib
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_b4.hex_c0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdChartFin
import Definitions.hex_ed.hex_ec.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcChart
import Definitions.hex_79.hex_64.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RedOmHTBc
import Definitions.hex_ac.hex_79.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DualUnique
import Definitions.hex_17.hex_d6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GaSurj
import Definitions.hex_0a.hex_76.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdSplit
import Definitions.hex_9b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankDualAndRangeDualMapBaseChange
import Definitions.hex_f5.hex_fc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FinrankDualEqOfProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ge

theorem PositivityTheory.HtPt.Ge.ringOfIntegers_mem_range (A K : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K]
    [Algebra A K] [IsFractionRing A K] {E : Type} [Field E] [NumberField E] (σ : E →+* K) (a : 𝓞 E) :
    σ (a : E) ∈ (algebraMap A K).range := by sorry
