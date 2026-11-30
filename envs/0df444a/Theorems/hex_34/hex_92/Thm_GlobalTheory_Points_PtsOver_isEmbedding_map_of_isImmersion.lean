-- Prove2me | Theorems.hex_34.hex_92.Thm_GlobalTheory_Points_PtsOver_isEmbedding_map_of_isImmersion
-- name    : GlobalTheory.Points.PtsOver.isEmbedding_map_of_isImmersion
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:56:14.923818+00:00
-- url     : https://prove2.me/theorems/34920434-f2e6-5a21-8619-1ef4fb1d269a
-- title:
--   Pts Over: is Embedding map of is Immersion
-- statement:
--   The Pts Over construction uses the is Embedding map of is Immersion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemRangeCompIffOfIsClosedImmersion.lean#L584-L586
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemRangeCompIffOfIsClosedImmersion.lean#L584-L586

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CommRingCat.HomTopology
variable {C : Type} [CommRing C] [TopologicalSpace C] {X Y : Scheme.{0}}
variable [IsTopologicalRing C]
variable [IsLocalRing C] [IsOpenUnits C]

theorem GlobalTheory.Points.PtsOver.isEmbedding_map_of_isImmersion {S : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} (i : X ⟶ Y)
    [IsImmersion i] (hi : i ≫ q = p) (s : Sp C ⟶ S) : IsEmbedding (PtsOver.map i hi s) := by sorry
