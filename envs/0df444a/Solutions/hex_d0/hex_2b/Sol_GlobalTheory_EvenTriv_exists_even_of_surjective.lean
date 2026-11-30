-- Prove2me | solution 1 for GlobalTheory.EvenTriv.exists_even_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:19:27.788439+00:00
-- url     : https://prove2.me/submissions/7feeaaae-8b45-48dd-8928-9611c70ab2d9

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsValueEq
import Definitions.hex_2b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsUniqueNormPrim
import Definitions.hex_be.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalStructureAndSymmetricOfCubeGen
import Definitions.hex_89.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RangeSubsetAbLocusOfIsProper
import Definitions.hex_df.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubTrivDeltaAndEvenUnique
import Definitions.hex_a1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SurjectiveCubeOfGeneric
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_c9.hex_9e.Thm_GlobalTheory_EvenTriv_prod_u
import Theorems.hex_55.hex_58.Thm_GlobalTheory_EvenTriv_exists_norm
import Theorems.hex_7b.hex_14.Thm_GlobalTheory_EvenTriv_compat_of_surjective
import Theorems.hex_7b.hex_da.Thm_GlobalTheory_EvenTriv_exists_even_of_compat
import Theorems.hex_93.hex_56.Thm_GlobalTheory_CubTransport_exists_pmaps
import Theorems.hex_81.hex_3c.Thm_GlobalTheory_CubTransport_val_pmaps
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.EvenTriv
open GlobalTheory.PairingLevels
variable {S : Scheme.{0}} {G H : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj H] [IsCommMonObj H]
namespace GlobalTheory.EvenTriv
theorem _root_.solution {S₁ : Scheme.{0}} {G₁ : Over S₁} [GrpObj G₁] [IsCommMonObj G₁]
    (h3 : Function.Surjective (G3 G₁).hom.appTop.hom) (P₁ : CP G₁) (w : G₁ ⟶ G₁) [IsMonHom w]
    (hw : LBIso P₁.L.L (cubeLB G₁ ![𝟙 G₁, w] P₁.L.L)) (P : CP G) {f : S ⟶ S₁} {F : G.left ⟶ G₁.left}
    (h : IsPullback F G.hom G₁.hom f) {v : LB.Iso P.L.L (P₁.L.L.pull F)} (hv : IsCPMap P P₁ f F h.w v)
    (i : H ⟶ G) [IsMonHom i] (s : BiTriv P.c i) : ∃ σ : CubTriv P.c i, σ.Even := by
  obtain ⟨u₁, hu₁, h1⟩ := exists_norm P₁.L.isLB w hw
  let j : H ⟶ G := Over.homMk (h.lift (i.left ≫ F ≫ w.left) H.hom (by
    rw [Category.assoc, Category.assoc, Over.w, h.w, ← Category.assoc, Over.w])) (h.lift_snd _ _ _)
  have hjF : j.left ≫ F = i.left ≫ F ≫ w.left := h.lift_fst _ _ _
  let β := toBaseHom hv.mul
  have hβ : ∀ (T : Over S) (x : T ⟶ H), β T (x ≫ i) ≫ w = β T (x ≫ j) := fun T x => Over.OverMorphism.ext (by
    show ((x.left ≫ i.left) ≫ F) ≫ w.left = (x.left ≫ j.left) ≫ F
    simp only [Category.assoc, hjF])
  have hj : ∀ (T : Over S) (x y : T ⟶ H), (x * y) ≫ j = (x ≫ j) * (y ≫ j) := fun T x y => by
    have e : β T ((x * y) ≫ j) = β T ((x ≫ j) * (y ≫ j)) := by
      rw [map_mul, ← hβ, ← hβ, ← hβ, MonObj.mul_comp, map_mul, MonObj.mul_comp]
    exact Over.OverMorphism.ext (h.hom_ext (congrArg (fun q => q.left) e) ((Over.w _).trans (Over.w _).symm))
  have hc : ∀ k, uφ i j k ≫ F = (i.left ≫ F) ≫ uφ (𝟙 G₁) w k := fun k => by
    have e := hβ H (𝟙 H)
    rw [Category.id_comp, Category.id_comp] at e
    fin_cases k
    · show (β H (i * j)).left = (β H i ≫ (𝟙 G₁ * w)).left
      rw [map_mul, MonObj.comp_mul, Category.comp_id, e]
    · exact (Category.comp_id _).symm
    · exact hjF.trans (Category.assoc _ _ _).symm
    · show (β H 1).left = (β H i ≫ (1 : G₁ ⟶ G₁)).left
      rw [map_one, MonObj.comp_one]
  obtain ⟨u, hu, Hu⟩ := CubTransport.exists_pmaps ((isGen_iff v).1 hv.gen) P₁.L.isLB P.L.isLB (i.left ≫ F) hc u₁ hu₁
  refine exists_even_of_compat P i j hj hu (fun T z J hJ => ?_) s
  obtain ⟨J₁, hJ₁⟩ := exists_good_pt P₁.L.isLB z
  obtain ⟨W, hW⟩ : ∃ W : (T ⟶ G) → (T.left.presheaf.stalk z)ˣ,
    ∀ x, W x = gw v x.left z (J₁ (x.left ≫ F)) (J x.left) := ⟨_, fun _ => rfl⟩
  obtain ⟨-, a₂, a₃⟩ := hv.vals T z J J₁ hJ hJ₁ W hW
  refine (compat_of_surjective h3 P₁ w hu₁ h1 (Over.mk (T.hom ≫ f)) z J₁ hJ₁).twist (β T) (postHom i T)
    (MonoidHom.mk' (· ≫ j) (hj T)) (hβ T) W a₃ a₂ fun x => ?_
  have e := (CubTransport.val_pmaps hc Hu x.left hJ₁ hJ).trans
    (congrArg₂ (· * ·) (prod_u i j x (fun q => gw v q z (J₁ (q ≫ F)) (J q))) rfl)
  simp only [← hW] at e
  rw [← Category.assoc] at e
  exact e
end GlobalTheory.EvenTriv
