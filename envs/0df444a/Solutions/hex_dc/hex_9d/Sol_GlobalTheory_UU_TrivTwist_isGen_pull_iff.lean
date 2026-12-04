-- Prove2me | solution 1 for GlobalTheory.UU.TrivTwist.isGen_pull_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:29:34.511467+00:00
-- url     : https://prove2.me/submissions/494ff268-bd71-4ed7-bbc7-e4df0d42f56e

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_12.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_InKIffTrivialTwist
import Theorems.hex_84.hex_6c.Thm_GlobalTheory_UU_TrivTwist_gm_pull_g
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.TrivTwist
variable {X Y : Scheme.{0}}
namespace GlobalTheory.UU.TrivTwist
theorem _root_.solution (A : LB X) (f : Y ⟶ X) (t : LB.Gen (A.pull f)) :
    t.IsGen ↔ ∀ (i j : A.ι) (y : Y), f y ∈ A.U i → f y ∈ A.U j →
      gm (𝟙 Y) y ((A.pull f).U (fun _ => i)) (t.s (fun _ => i)) =
        gm f y (A.U i ⊓ A.U j) (A.g i j) * gm (𝟙 Y) y ((A.pull f).U (fun _ => j)) (t.s (fun _ => j)) := by
  constructor
  · intro h i j y hi hj
    have hp : (𝟙 Y : Y ⟶ Y) y ∈ (A.pull f).U (fun _ => i) ⊓ (A.pull f).U (fun _ => j) :=
      ⟨mem_pull.2 hi, mem_pull.2 hj⟩
    have := congrArg (gm (𝟙 Y) y ((A.pull f).U (fun _ => i) ⊓ (A.pull f).U (fun _ => j))) (h (fun _ => i) (fun _ => j))
    rw [map_mul, gm_res _ y _ hp, gm_res _ y _ hp, gm_pull_g A f y i j hi hj] at this
    exact this
  · intro h I J
    refine unit_ext fun y hy => ?_
    have hi := mem_pull.1 hy.1
    have hj := mem_pull.1 hy.2
    have := h (I PUnit.unit) (J PUnit.unit) y hi hj
    rw [← gm_pull_g A f y _ _ hi hj] at this
    exact (gm_res _ y _ hy _).trans (this.trans ((map_mul _ _ _).trans (congrArg _ (gm_res _ y _ hy _))).symm)
end GlobalTheory.UU.TrivTwist
