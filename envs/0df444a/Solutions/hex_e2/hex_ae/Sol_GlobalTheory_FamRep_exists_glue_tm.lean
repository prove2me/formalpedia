-- Prove2me | solution 1 for GlobalTheory.FamRep.exists_glue_tm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:00:40.969868+00:00
-- url     : https://prove2.me/submissions/8ee8ae3c-dced-465f-9d09-3f17923dcca8

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_0b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SurjectiveAppTopPullbackSndOfApp
import Definitions.hex_03.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AppTopSurjective
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfInvariant
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_71.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsGrpPullbackOfLoc
import Theorems.hex_94.hex_41.Thm_GlobalTheory_FamRep_exists_glue
import Theorems.hex_58.hex_92.Thm_GlobalTheory_FamRep_range_of_isPullback
import Theorems.hex_ae.hex_f4.Thm_GlobalTheory_FamRep_tMap_iff
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_b0.hex_4b.Thm_GlobalTheory_FamRep_IsTM_cancel
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.FamRep
variable {o : Type} [CommRing o] {S S' S'' : Scheme.{0}} {g k : ℕ} {J : Type} {b : TBase o k}
  {s : S ⟶ Sp o} {s' : S' ⟶ Sp o} {s'' : S'' ⟶ Sp o}
namespace GlobalTheory.FamRep
theorem _root_.solution (t t' : TObj g k J b s) {I : Type} (W : I → Scheme.{0}) (x : ∀ i, W i ⟶ S)
    (u : ∀ i, TObj g k J b (x i ≫ s)) (a : ∀ i, (u i).A.left ⟶ t.A.left) (a' : ∀ i, (u i).A.left ⟶ t'.A.left)
    (hx : ∀ i, IsOpenImmersion (x i)) (hc : ∀ p : S, ∃ i, p ∈ Set.range (x i))
    (ha : ∀ i, IsTM (u i) t (x i) (a i)) (ha' : ∀ i, IsTM (u i) t' (x i) (a' i))
    (hp : ∀ (R : Type) [CommRing R] (z : Sp R ⟶ S), ∃ w : TObj g k J b (z ≫ s), TMap w t z)
    (hu : ∀ (R : Type) [CommRing R] (z : Sp R ⟶ S) (w : TObj g k J b (z ≫ s)) φ φ', IsOpenImmersion z →
      IsTM w t' z φ → IsTM w t' z φ' → φ = φ') :
    ∃ φ : t.A.left ⟶ t'.A.left, ∀ i, a i ≫ φ = a' i := by
  have hao : ∀ i, IsOpenImmersion (a i) := fun i => MorphismProperty.of_isPullback (ha i).1.1.flip (hx i)
  refine exists_glue _ a a' hao (fun q => ?_) fun i i' y hy => ?_
  · obtain ⟨i, hi⟩ := hc (t.A.hom q)
    exact ⟨i, (range_of_isPullback (ha i).1.1 q).2 hi⟩
  · have := hx i
    have := hx i'
    have := hao i
    have h1 := (range_of_isPullback (ha i).1.1 (a i y)).1 ⟨y, rfl⟩
    have h2 := (range_of_isPullback (ha i').1.1 (a i y)).1 hy
    obtain ⟨R, z, hz, hq, hr⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (U := (x i).opensRange ⊓ (x i').opensRange) (x := t.A.hom (a i y)) ⟨h1, h2⟩
    have e1 := IsOpenImmersion.lift_fac (x i) z (fun p hp => (hr hp).1)
    have e2 := IsOpenImmersion.lift_fac (x i') z (fun p hp => (hr hp).2)
    obtain ⟨w, hw⟩ := hp R z
    obtain ⟨c, hw⟩ := tMap_iff.1 hw
    obtain ⟨d, hd, Hd⟩ := (ha i).cancel (hw.congr e1.symm rfl)
    obtain ⟨d', hd', Hd'⟩ := (ha i').cancel (hw.congr e2.symm rfl)
    have hco : IsOpenImmersion c := MorphismProperty.of_isPullback hw.1.1.flip hz
    have : IsOpenImmersion (d ≫ a i) := by rw [hd]; exact hco
    refine ⟨_, d, d', IsOpenImmersion.of_comp d (a i), ?_, hd.trans hd'.symm,
      hu R z w _ _ hz ((Hd.comp (ha' i)).congr e1 rfl) ((Hd'.comp (ha' i')).congr e2 rfl)⟩
    obtain ⟨q, hq⟩ := (range_of_isPullback hw.1.1 (a i y)).2 hq
    refine ⟨q, (a i).isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hd, hq]
end GlobalTheory.FamRep
