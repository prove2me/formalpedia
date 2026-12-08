-- Prove2me | solution 2 for GlobalTheory.Points.PtsOver.map_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:03:47.413854+00:00
-- url     : https://prove2.me/submissions/449d39fd-5c54-49c3-a655-3d82a7116731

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
variable {C : Type} [CommRing C] {X Y Z : Scheme.{0}}
theorem solution {S : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} {r : Z ⟶ S} (g : X ⟶ Y) (hg : g ≫ q = p)
    (k : Y ⟶ Z) (hk : k ≫ r = q) (s : Sp C ⟶ S) (x : PtsOver p s) :
    PtsOver.map k hk s (PtsOver.map g hg s x) =
      PtsOver.map (g ≫ k) (by rw [Category.assoc, hk, hg]) s x := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold PtsOver.map; try unfold Category.assoc; first | rfl | ring | abel | norm_num | simp_all | grind)
