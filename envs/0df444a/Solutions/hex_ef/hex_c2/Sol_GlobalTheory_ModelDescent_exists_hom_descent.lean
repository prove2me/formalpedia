-- Prove2me | solution 1 for GlobalTheory.ModelDescent.exists_hom_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:43:16.216411+00:00
-- url     : https://prove2.me/submissions/a88512ba-164a-4157-aa7e-e71042555a80

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_41.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GroupSchemeMorphismDescends
import Definitions.hex_e4.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGrpSchemeDescendsToFgSubring
import Definitions.hex_a5.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SmConnModelDescends
import Theorems.hex_27.hex_2b.Thm_GlobalTheory_ModelDescent_spMap_comp_eq
import Theorems.hex_b1.hex_8e.Thm_GlobalTheory_ModelDescent_exists_factor
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_53.hex_20.Thm_GlobalTheory_Spread_exists_fg_comp_eq
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
open GlobalTheory GlobalTheory.ModelDescent
namespace GlobalTheory.ModelDescent
theorem _root_.solution {R₀ K C : Type} [CommRing R₀] [CommRing K] [CommRing C] (a : R₀ →+* C) (b : K →+* C)
    {X X₀ Y : Scheme.{0}} (f : X ⟶ Sp C) (f₀ : X₀ ⟶ Sp R₀) (q : Y ⟶ Sp K) [QuasiCompact f₀] [QuasiSeparated f₀]
    [LocallyOfFinitePresentation q] (π : X ⟶ X₀) (φ : X ⟶ Y) (hp : IsPullback π f f₀ (spMap a))
    (hφ : φ ≫ q = f ≫ spMap b) :
    ∃ S : Finset C, ∀ (L : Type) [CommRing L] (i : L →+* C) (a' : R₀ →+* L) (b' : K →+* L),
      Function.Injective i → i.comp a' = a → i.comp b' = b → (∀ x ∈ S, x ∈ i.range) →
      ∀ (X₁ : Scheme.{0}) (f₁ : X₁ ⟶ Sp L) (π₁ : X₁ ⟶ X₀) (j : X ⟶ X₁), π₁ ≫ f₀ = f₁ ≫ spMap a' → j ≫ π₁ = π →
        j ≫ f₁ = f ≫ spMap i → ∃ ψ : X₁ ⟶ Y, j ≫ ψ = φ ∧ ψ ≫ q = f₁ ≫ spMap b' := by
  let k : Subring C := a.range ⊔ b.range
  let a₀ : R₀ →+* k := a.codRestrict k fun x => (le_sup_left : _ ≤ k) ⟨x, rfl⟩
  let b₀ : K →+* k := b.codRestrict k fun x => (le_sup_right : _ ≤ k) ⟨x, rfl⟩
  have ea : spMap (algebraMap k C) ≫ spMap a₀ = spMap a := spMap_comp_eq rfl
  have eb : spMap (algebraMap k C) ≫ spMap b₀ = spMap b := spMap_comp_eq rfl
  let π' : X ⟶ pullback f₀ (spMap a₀) :=
    pullback.lift π (f ≫ spMap (algebraMap k C)) (by rw [Category.assoc, ea, hp.w])
  have hπ₁ : π' ≫ pullback.fst _ _ = π := pullback.lift_fst _ _ _
  have hπ₂ : π' ≫ pullback.snd _ _ = f ≫ spMap (algebraMap k C) := pullback.lift_snd _ _ _
  have hp' : IsPullback π' f (pullback.snd f₀ (spMap a₀)) (spMap (algebraMap k C)) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst f₀ (spMap a₀)) (v₁₃ := f₀) (h₂₂ := spMap a₀) ?_ hπ₂
      (.of_hasPullback _ _)
    rw [hπ₁, ea]
    exact hp
  let φ' : X ⟶ pullback q (spMap b₀) :=
    pullback.lift φ (f ≫ spMap (algebraMap k C)) (by rw [Category.assoc, eb, hφ])
  have hφ₁ : φ' ≫ pullback.fst _ _ = φ := pullback.lift_fst _ _ _
  have hφ₂ : φ' ≫ pullback.snd _ _ = f ≫ spMap (algebraMap k C) := pullback.lift_snd _ _ _
  obtain ⟨T, ψ, ⟨s, rfl⟩, h₁, h₂⟩ := Spread.exists_fg_comp_eq (A := C) (pullback.snd f₀ (spMap a₀))
    (pullback.snd q (spMap b₀)) (hp'.isoPullback.inv ≫ φ')
    (by rw [Category.assoc, hφ₂, ← hπ₂, hp'.isoPullback_inv_fst_assoc])
  refine ⟨s, fun L _ i a' b' hi ha hb hs X₁ f₁ π₁ j w hj₁ hj₂ => ?_⟩
  have hk : k ≤ i.range := by
    refine sup_le ?_ ?_ <;> rintro _ ⟨x, rfl⟩
    · exact ⟨a' x, RingHom.congr_fun ha x⟩
    · exact ⟨b' x, RingHom.congr_fun hb x⟩
  obtain ⟨g, hg⟩ := exists_factor (Algebra.adjoin k (s : Set C)).val.toRingHom i hi (by
    rintro ⟨x, hx⟩
    change x ∈ i.range
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hs x hx
    | algebraMap r => exact hk r.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy)
  have hga : spMap g ≫ spMap (algebraMap k _) ≫ spMap a₀ = spMap a' := by
    rw [spMap_comp_eq rfl]
    exact spMap_comp_eq (RingHom.ext fun x => hi ((RingHom.congr_fun hg _).trans (RingHom.congr_fun ha x).symm))
  have hgb : spMap g ≫ spMap (algebraMap k _) ≫ spMap b₀ = spMap b' := by
    rw [spMap_comp_eq rfl]
    exact spMap_comp_eq (RingHom.ext fun x => hi ((RingHom.congr_fun hg _).trans (RingHom.congr_fun hb x).symm))
  have hg' := spMap_comp_eq hg
  let m₀ : X₁ ⟶ pullback f₀ (spMap a₀) :=
    pullback.lift π₁ (f₁ ≫ spMap g ≫ spMap (algebraMap k _)) (by
      rw [Category.assoc, Category.assoc, hga, w])
  have n₁ : m₀ ≫ pullback.fst _ _ = π₁ := pullback.lift_fst _ _ _
  have n₂ : m₀ ≫ pullback.snd _ _ = f₁ ≫ spMap g ≫ spMap (algebraMap k _) := pullback.lift_snd _ _ _
  let m : X₁ ⟶ pullback (pullback.snd f₀ (spMap a₀)) (spMap (algebraMap k (Algebra.adjoin k (s : Set C)))) :=
    pullback.lift m₀ (f₁ ≫ spMap g) (by rw [Category.assoc, n₂])
  have hm₁ : m ≫ pullback.fst _ _ = m₀ := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd _ _ = f₁ ≫ spMap g := pullback.lift_snd _ _ _
  have hjm₀ : j ≫ m₀ = π' := by
    apply pullback.hom_ext
    · rw [Category.assoc, n₁, hj₁, hπ₁]
    · rw [Category.assoc, n₂, reassoc_of% hj₂, reassoc_of% hg', Spread.spMap_algHom_comp, hπ₂]
  have hjm : j ≫ m = hp'.isoPullback.hom ≫ Spread.bcMap _ (Algebra.adjoin k (s : Set C)).val := by
    apply pullback.hom_ext
    · rw [Category.assoc, hm₁, hjm₀, Category.assoc, Spread.bcMap_fst, hp'.isoPullback_hom_fst]
    · rw [Category.assoc, hm₂, reassoc_of% hj₂, hg', Category.assoc, Spread.bcMap_snd,
        hp'.isoPullback_hom_snd_assoc]
  refine ⟨m ≫ ψ ≫ pullback.fst _ _, ?_, ?_⟩
  · rw [reassoc_of% hjm, reassoc_of% h₂, Iso.hom_inv_id_assoc, hφ₁]
  · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% h₁, reassoc_of% hm₁, reassoc_of% n₂, hgb]
end GlobalTheory.ModelDescent
