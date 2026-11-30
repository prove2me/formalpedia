-- Prove2me | solution 1 for GlobalTheory.Points.PtsOver.isOpenEmbedding_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:34:30.021619+00:00
-- url     : https://prove2.me/submissions/9d3190d5-3e73-47f8-af45-09bcece42401

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Theorems.hex_6b.hex_d6.Thm_GlobalTheory_Points_PtsOver_isEmbedding_map
import Theorems.hex_3d.hex_c5.Thm_GlobalTheory_Points_PtsOver_range_map
import Theorems.hex_e0.hex_49.Thm_GlobalTheory_Points_isOpenEmbedding_comp
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding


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
variable {C : Type} [CommRing C] {X Y Z : Scheme.{0}}
variable [TopologicalSpace C]
namespace GlobalTheory.Points
namespace PtsOver
theorem _root_.solution {S : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} (j : X ⟶ Y)
    [IsOpenImmersion j] (hj : j ≫ q = p) (s : Sp C ⟶ S) : IsOpenEmbedding (PtsOver.map j hj s) :=
  ⟨PtsOver.isEmbedding_map j hj s (isOpenEmbedding_comp j).isEmbedding, by
    rw [PtsOver.range_map]
    exact (isOpenEmbedding_comp j).isOpen_range.preimage continuous_subtype_val⟩
end PtsOver
end GlobalTheory.Points
