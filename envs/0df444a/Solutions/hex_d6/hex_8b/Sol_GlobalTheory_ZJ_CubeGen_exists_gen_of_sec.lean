-- Prove2me | solution 1 for GlobalTheory.ZJ.CubeGen.exists_gen_of_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:01:52.335659+00:00
-- url     : https://prove2.me/submissions/afb2cba4-dbd4-47e6-9e4a-0f45fba5347a

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFacOfClosedPoint
import Theorems.hex_12.hex_a0.Thm_GlobalTheory_ZJ_CubeGen_gs_sec
import Theorems.hex_77.hex_fb.Thm_GlobalTheory_ZJ_CubeGen_mem_nonzeroLocus_iff
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.CubeGen
variable {X Y Z : Scheme.{0}} {L : LB X}
namespace GlobalTheory.ZJ.CubeGen
theorem _root_.solution (θ : LB.Sec L) {K : Type} [Fintype K] (φ : K → (Y ⟶ X)) (ε : K → ℤ)
    (h : ∀ k y, φ k y ∈ Out.nonzeroLocus θ) :
    ∃ t : LB.Gen (LB.LinComb L φ ε), t.IsGen ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (J), Good L z J →
      ∃ u : K → (Z.presheaf.stalk z)ˣ, (∀ k, (u k).val = gs (r ≫ φ k) z _ (θ.f (J (r ≫ φ k)))) ∧
        val t r z J = ∏ k, u k ^ ε k := by
  let f : ∀ (j : K → L.ι) (k : K), Γ(Y, LB.wchart L φ j) := fun j k =>
    (Y.presheaf.map (homOfLE (LB.wchart_le L φ j k)).op).hom (((φ k).app _).hom (θ.f (j k)))
  have hf : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) j k, r z ∈ LB.wchart L φ j →
      gs r z _ (f j k) = gs (r ≫ φ k) z _ (θ.f (j k)) := fun Z r z j k hz =>
    (gs_res r z _ hz _).trans (gs_pull r (φ k) z _ (LB.wchart_le L φ j k hz) _)
  have hu : ∀ j k, IsUnit (f j k) := fun j k => Y.toRingedSpace.isUnit_of_isUnit_germ _ _ fun y hy => by
    have e := hf _ (𝟙 Y) y j k hy
    have := (mem_nonzeroLocus_iff θ (𝟙 Y ≫ φ k) y (LB.wchart_le L φ j k hy)).1 (h k y)
    rw [← e, gs_eq _ y _ hy] at this
    exact this
  have hv : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) j k, r z ∈ LB.wchart L φ j →
      (gm r z _ (hu j k).unit).val = gs (r ≫ φ k) z _ (θ.f (j k)) := fun Z r z j k hz =>
    (gs_unit r z _ hz _).symm.trans (hf Z r z j k hz)
  have hp : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) j,
      gm r z (LB.wchart L φ j) (∏ k, (hu j k).unit ^ ε k) = ∏ k, gm r z _ (hu j k).unit ^ ε k := fun Z r z j => by
    simp only [map_prod, map_zpow]
  refine ⟨⟨fun j => ∏ k, (hu j k).unit ^ ε k⟩, fun j j' => unit_ext fun y hy => ?_, fun Z r z J hJ =>
    ⟨fun k => gm r z _ (hu (fun k => J (r ≫ φ k)) k).unit, fun k => hv Z r z _ k (hJ.mem φ r), hp Z r z _⟩⟩
  refine ((gm_res _ y _ hy _).trans (hp _ _ y j)).trans (Eq.symm ((map_mul _ _ _).trans
    ((congrArg₂ (· * ·) (gm_linComb L φ ε (𝟙 Y) y j j' hy.1 hy.2) ((gm_res _ y _ hy _).trans (hp _ _ y j'))).trans ?_)))
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← mul_zpow]
  congr 1
  apply Units.ext
  rw [Units.val_mul, hv _ (𝟙 Y) y j k hy.1, hv _ (𝟙 Y) y j' k hy.2]
  exact (gs_sec θ _ y (LB.wchart_le L φ j k hy.1) (LB.wchart_le L φ j' k hy.2)).symm
end GlobalTheory.ZJ.CubeGen
