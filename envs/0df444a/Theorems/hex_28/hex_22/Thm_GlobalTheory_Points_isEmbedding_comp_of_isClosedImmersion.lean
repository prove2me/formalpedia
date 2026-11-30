-- Prove2me | Theorems.hex_28.hex_22.Thm_GlobalTheory_Points_isEmbedding_comp_of_isClosedImmersion
-- name    : GlobalTheory.Points.isEmbedding_comp_of_isClosedImmersion
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:08:51.811328+00:00
-- url     : https://prove2.me/theorems/2822b296-0023-5ac7-b003-96e6505d0033
-- title:
--   Points: is Embedding comp of is Closed Immersion
-- statement:
--   The Points construction uses the is Embedding comp of is Closed Immersion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemRangeCompIffOfIsClosedImmersion.lean#L523-L532
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemRangeCompIffOfIsClosedImmersion.lean#L523-L532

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

theorem GlobalTheory.Points.isEmbedding_comp_of_isClosedImmersion (i : X ⟶ Y) [IsClosedImmersion i] :
    IsEmbedding fun x : Sp C ⟶ X => x ≫ i := by sorry
