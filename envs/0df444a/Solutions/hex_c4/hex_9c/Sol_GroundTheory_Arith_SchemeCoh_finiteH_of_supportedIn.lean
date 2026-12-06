-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.finiteH_of_supportedIn
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:10:27.890399+00:00
-- url     : https://prove2.me/submissions/ae4c6b4f-5590-4299-8636-21aa0586b077

import Mathlib
import Definitions.hex_01.hex_a8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_IrreducibleImage
import Definitions.hex_67.hex_95.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RestrictIso
import Definitions.hex_70.hex_48.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SectionBasis
import Definitions.hex_89.hex_08.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SectionTensor
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
import Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Definitions.hex_e6.hex_ff.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Annihilator
import Definitions.hex_a0.hex_de.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelativeSerre
import Definitions.hex_9c.hex_b9.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasExtInstances
import Definitions.hex_55.hex_4c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ExistsChow
import Definitions.hex_67.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FinitenessStep
import Theorems.hex_15.hex_ea.Thm_GroundTheory_Arith_SchemeCoh_FiniteH_of_isZero
import Theorems.hex_09.hex_b7.Thm_GroundTheory_Arith_SchemeCoh_ProjScheme_exists_generatingSections_twist
import Theorems.hex_e3.hex_30.Thm_GroundTheory_Arith_SchemeCoh_ProjScheme_exists_relativeSerre
import Theorems.hex_3d.hex_c4.Thm_GroundTheory_Arith_SchemeCoh_ProjScheme_isCoherent_pushforward
import Theorems.hex_e8.hex_3b.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_X_mem
import Theorems.hex_5a.hex_84.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_finite_H
import Theorems.hex_55.hex_a7.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_iSup_stdOpen
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_70.hex_34.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_twistMap_bijective
import Theorems.hex_de.hex_a1.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_inter
import Theorems.hex_c7.hex_ce.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_isZero_of_empty
import Theorems.hex_82.hex_a4.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_mono
import Theorems.hex_48.hex_16.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_of_epi
import Theorems.hex_b0.hex_41.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_of_iso
import Theorems.hex_58.hex_31.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_of_mono
import Theorems.hex_67.hex_d6.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_pushforward
import Theorems.hex_33.hex_98.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_univ
import Theorems.hex_58.hex_55.Thm_GroundTheory_Arith_SchemeCoh_bijective_app_of_isIso_morphismRestrict
import Theorems.hex_86.hex_37.Thm_GroundTheory_Arith_SchemeCoh_bijective_mulSection_app
import Theorems.hex_29.hex_b6.Thm_GroundTheory_Arith_SchemeCoh_bijective_unit_app_of_le
import Theorems.hex_15.hex_73.Thm_GroundTheory_Arith_SchemeCoh_coimCokSC_shortExact
import Theorems.hex_68.hex_ef.Thm_GroundTheory_Arith_SchemeCoh_cokernel_supportedIn
import Theorems.hex_53.hex_e7.Thm_GroundTheory_Arith_SchemeCoh_exists_chow
import Theorems.hex_fe.hex_2a.Thm_GroundTheory_Arith_SchemeCoh_exists_generatingSections_of_iso
import Theorems.hex_d2.hex_4c.Thm_GroundTheory_Arith_SchemeCoh_exists_irreducible_isIso_restrict
import Theorems.hex_84.hex_48.Thm_GroundTheory_Arith_SchemeCoh_exists_isBasisOn_generatingSection
import Theorems.hex_c4.hex_46.Thm_GroundTheory_Arith_SchemeCoh_exists_preimage_of_isIso_morphismRestrict
import Theorems.hex_1d.hex_45.Thm_GroundTheory_Arith_SchemeCoh_exists_pushforward_iso_of_supportedIn
import Theorems.hex_4b.hex_e1.Thm_GroundTheory_Arith_SchemeCoh_injOn_of_isIso_morphismRestrict
import Theorems.hex_ff.hex_08.Thm_GroundTheory_Arith_SchemeCoh_isBasisOn_pullbackUnitApp
import Theorems.hex_6b.hex_9c.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_cokernel
import Theorems.hex_de.hex_1d.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_kernel
import Theorems.hex_2a.hex_50.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_pullback
import Theorems.hex_d2.hex_c5.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_tensor_of_invertible
import Theorems.hex_cc.hex_23.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_unit
import Theorems.hex_bd.hex_f4.Thm_GroundTheory_Arith_SchemeCoh_isIso_morphismRestrict_of_le
import Theorems.hex_f1.hex_b2.Thm_GroundTheory_Arith_SchemeCoh_kerCoimSC_shortExact
import Theorems.hex_8a.hex_ba.Thm_GroundTheory_Arith_SchemeCoh_kernel_supportedIn
import Theorems.hex_d5.hex_df.Thm_GroundTheory_Arith_SchemeCoh_smul_pushforward
import Theorems.hex_54.hex_9e.Thm_P2M_GroundTheory_Arith_SchemeCoh_FiniteH_of_shortExact__98b1547eec5e
import Theorems.hex_59.hex_d2.Thm_P2M_GroundTheory_Arith_SchemeCoh_FiniteH_of_shortExact__c97ce8e4212a
import Theorems.hex_a0.hex_81.Thm_P2M_GroundTheory_Arith_SchemeCoh_isClosedImmersion_of_isIso__31a3486c3e35
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1

section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
namespace ProjScheme
variable {A : Type u} [CommRing A] [IsNoetherianRing A] {n : ℕ} {X : Scheme.{u}}
  [X.Over (Spec (.of A))] (i : X ⟶ projectiveSpace A n) [IsClosedImmersion i]
  [i.IsOver (Spec (.of A))]
variable [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology (projectiveSpace A n).toTopCat) AddCommGrpCat.{u})]
attribute [local instance] algebraOfOver
include i
theorem finite_H (F : X.Modules) (hF : IsCoherent F) (p : ℕ) :
    Module.Finite A (Sheaf.H.{w'} (modulesAb F) p) := by
  have := hF.1
  have := ProjSpace.finite_H.{w'} _ (isCoherent_pushforward i hF) p
  exact Module.Finite.equiv (HLinearEquivPushforward.{w'} i F p).symm
end ProjScheme
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory MvPolynomial
universe u
noncomputable section
namespace ProjTwist
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
end ProjTwist
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory MvPolynomial
universe u
noncomputable section
namespace ProjTwist
variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
end ProjTwist
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
namespace ProjScheme
variable {A : Type u} [CommRing A] {n : ℕ} {X : Scheme.{u}} (i : X ⟶ projectiveSpace A n)
  [IsClosedImmersion i]
omit [IsClosedImmersion i]
end ProjScheme
end
end GroundTheory.Arith.SchemeCoh
end
section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A]
theorem finiteH_step
    (X : Scheme.{u}) [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))]
    (T : Set X) (hT : IsClosed T)
    (IH : ∀ T' : Set X, IsClosed T' → T' ⊂ T → ∀ F : X.Modules, IsCoherent F →
      Scheme.Modules.SupportedIn F T' → FiniteH.{u} A F)
    (F : X.Modules) (hF : IsCoherent F) (hFT : Scheme.Modules.SupportedIn F T) :
    FiniteH.{u} A F := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of A))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of A))
  have := hF.1
  obtain ⟨I, hIT, G, hG, ⟨e⟩⟩ := exists_pushforward_iso_of_supportedIn F hF hT hFT
  have hFI : Scheme.Modules.SupportedIn F (I.support : Set X) := by
    have h := (Scheme.Modules.SupportedIn.univ G).pushforward I.subschemeι
    rw [Set.image_univ, Scheme.IdealSheafData.range_subschemeι] at h
    exact h.of_iso e
  by_cases hST : (I.support : Set X) = T
  swap
  · exact IH _ I.support.isClosed (lt_of_le_of_ne hIT hST) F hF hFI
  rcases isEmpty_or_nonempty I.subscheme with hZ | hZ
  · have h0 : (I.support : Set X) = ∅ := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact Set.range_eq_empty _
    exact FiniteH.of_isZero A (Scheme.Modules.SupportedIn.isZero_of_empty (h0 ▸ hFI))
  set Z := I.subscheme
  set j : Z ⟶ X := I.subschemeι
  let _ : Z.Over (Spec (.of A)) := ⟨j ≫ (X ↘ Spec (.of A))⟩
  have : IsProper (Z ↘ Spec (.of A)) := (inferInstance : IsProper (j ≫ (X ↘ Spec (.of A))))
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (Z ↘ Spec (.of A))
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (Z ↘ Spec (.of A))
  have : IsNoetherian Z := ⟨⟩
  obtain ⟨Z₁, c, O, hc, hirr, hOne, hcO⟩ := exists_irreducible_isIso_restrict Z
  let _ : Z₁.Over (Spec (.of A)) := ⟨c ≫ (Z ↘ Spec (.of A))⟩
  have : IsProper (Z₁ ↘ Spec (.of A)) := (inferInstance : IsProper (c ≫ (Z ↘ Spec (.of A))))
  obtain ⟨N, Z', i, π, U₁, hi, hiπ, hU₁, hπU⟩ := exists_chow (A := A) Z₁
  set ψ : Z' ⟶ X := π ≫ c ≫ j with hψ
  let _ : Z'.Over (Spec (.of A)) := ⟨ψ ≫ (X ↘ Spec (.of A))⟩
  have : ψ.IsOver (Spec (.of A)) := ⟨rfl⟩
  have : i.IsOver (Spec (.of A)) := ⟨by
    change i ≫ ProjSpace.toSpecBase A N = (π ≫ c ≫ j) ≫ (X ↘ Spec (.of A))
    rw [hiπ]
    simp only [Category.assoc]
    rfl⟩
  have hZ'p : IsProper (ψ ≫ (X ↘ Spec (.of A))) := by
    have h : ψ ≫ (X ↘ Spec (.of A)) = i ≫ ProjSpace.toSpecBase A N :=
      (CategoryTheory.comp_over i (Spec (.of A))).symm
    rw [h]
    infer_instance
  have : IsProper ψ := IsProper.of_comp ψ (X ↘ Spec (.of A))
  have : IsClosedImmersion (c ≫ j) := inferInstance

  have hG' : IsCoherent ((Scheme.Modules.pullback ψ).obj F) := isCoherent_pullback ψ hF
  set G' := (Scheme.Modules.pullback ψ).obj F
  obtain ⟨n₀, hn₀⟩ := ProjScheme.exists_relativeSerre i ψ G' hG'
  obtain ⟨n₁, hn₁⟩ := ProjScheme.exists_generatingSections_twist i (𝟙_ Z'.Modules)
    (isCoherent_unit Z')
  set n := max n₀ n₁
  obtain ⟨σ, hσ⟩ := hn₁ n (le_max_right _ _)
  set L := ProjScheme.twistingSheaf i (n : ℤ)
  have eL : ProjScheme.twist i (𝟙_ Z'.Modules) (n : ℤ) ≅ L := λ_ L
  obtain ⟨σL, hσL⟩ := exists_generatingSections_of_iso eL ⟨σ, hσ⟩
  have := isQuasicoherent_unit Z'
  have : L.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent Z'.ringCatSheaf).prop_of_iso eL
      (ProjScheme.isQuasicoherent_twist i (𝟙_ Z'.Modules) (n : ℤ))
  have hL : IsInvertibleSheaf L := ProjScheme.isInvertibleSheaf_twistingSheaf i (n : ℤ)

  have hcO' : ((c ⁻¹ᵁ O : Z₁.Opens) : Set Z₁).Nonempty := by
    obtain ⟨o, ho⟩ := hOne
    obtain ⟨z, hz, -⟩ := exists_preimage_of_isIso_morphismRestrict c ho
    exact ⟨z, hz⟩
  obtain ⟨z, hzU, hzO⟩ := nonempty_preirreducible_inter U₁.isOpen (c ⁻¹ᵁ O).isOpen hU₁ hcO'
  obtain ⟨y, hyU, hyz⟩ := exists_preimage_of_isIso_morphismRestrict π hzU
  obtain ⟨k, W', hyW', hbasis⟩ := exists_isBasisOn_generatingSection L hL σL y
  set s : Γ(L, ⊤) := (σL.s k).val (op ⊤)
  set Φ := (Scheme.Modules.pushforward ψ).obj (ProjScheme.twist i G' n)
  let α : F ⟶ Φ := (Scheme.Modules.pullbackPushforwardAdjunction ψ).unit.app F ≫
    (Scheme.Modules.pushforward ψ).map (mulSection G' L s)

  set Wg : Z'.Opens := W' ⊓ π ⁻¹ᵁ (U₁ ⊓ c ⁻¹ᵁ O)
  set Bad : Set X := ψ.base '' (Wg : Set Z')ᶜ ∪ j.base '' (O : Set Z)ᶜ ∪
    (c ≫ j).base '' (U₁ : Set Z₁)ᶜ
  have hBad : IsClosed Bad :=
    ((ψ.isClosedMap _ Wg.isOpen.isClosed_compl).union
      (j.isClosedMap _ O.isOpen.isClosed_compl)).union
      ((c ≫ j).isClosedMap _ U₁.isOpen.isClosed_compl)
  obtain ⟨W, hWdef⟩ : ∃ W : X.Opens, (W : Set X) = Badᶜ := ⟨⟨Badᶜ, hBad.isOpen_compl⟩, rfl⟩
  have hcjinj : Function.Injective (c ≫ j).base := (c ≫ j).isClosedEmbedding.injective
  have hjinj : Function.Injective j.base := j.isClosedEmbedding.injective
  have hψy : ψ.base y = (c ≫ j).base (π.base y) := rfl
  have hyWg : y ∈ Wg := ⟨hyW', by
    change π.base y ∈ U₁ ⊓ c ⁻¹ᵁ O
    rw [hyz]
    exact ⟨hzU, hzO⟩⟩
  have hxW : ψ.base y ∈ W := by
    change ψ.base y ∈ (W : Set X)
    rw [hWdef]
    rintro ((⟨y', hy', hyy'⟩ | ⟨o, ho, hoy⟩) | ⟨z', hz', hzy⟩)
    · have h1 : π.base y' = π.base y := hcjinj hyy'
      have hy'U : y' ∈ π ⁻¹ᵁ U₁ := by
        change π.base y' ∈ U₁
        rw [h1, hyz]
        exact hzU
      exact hy' (injOn_of_isIso_morphismRestrict π hy'U hyU h1 ▸ hyWg)
    · have h1 : o = c.base (π.base y) := hjinj hoy
      apply ho
      rw [h1, hyz]
      exact hzO
    · have h1 : z' = π.base y := hcjinj hzy
      apply hz'
      rw [h1, hyz]
      exact hzU
  have hψW : ψ ⁻¹ᵁ W ≤ Wg := fun y' hy' => by
    have hy' : ψ.base y' ∈ (W : Set X) := hy'
    rw [hWdef] at hy'
    by_contra h
    exact hy' (Or.inl (Or.inl ⟨y', h, rfl⟩))
  have hjW : j ⁻¹ᵁ W ≤ O := fun z' hz' => by
    have hz' : j.base z' ∈ (W : Set X) := hz'
    rw [hWdef] at hz'
    by_contra h
    exact hz' (Or.inl (Or.inr ⟨z', h, rfl⟩))
  have hcjW : (c ≫ j) ⁻¹ᵁ W ≤ U₁ := fun z' hz' => by
    have hz' : (c ≫ j).base z' ∈ (W : Set X) := hz'
    rw [hWdef] at hz'
    by_contra h
    exact hz' (Or.inr ⟨z', h, rfl⟩)

  have hπW : IsIso (π ∣_ ((c ≫ j) ⁻¹ᵁ W)) := isIso_morphismRestrict_of_le π hcjW
  have : IsClosedImmersion (ψ ∣_ W) := by
    have h1 : IsClosedImmersion (π ∣_ ((c ≫ j) ⁻¹ᵁ W)) :=
      @isClosedImmersion_of_isIso' _ _ _ hπW
    have h2 : IsClosedImmersion ((c ≫ j) ∣_ W) := inferInstance
    rw [show ψ = π ≫ (c ≫ j) from rfl, morphismRestrict_comp]
    exact @IsClosedImmersion.comp _ _ _ _ _ h1 h2

  have hkill : ∀ V : X.Opens, IsAffineOpen V → V ≤ W → ∀ a : Γ(X, V), ψ.app V a = 0 →
      ∀ m : Γ(F, V), a • m = 0 := by
    intro V _ hVW a ha m
    have hVc : (c ≫ j) ⁻¹ᵁ V ≤ U₁ := (Scheme.Hom.preimage_mono _ hVW).trans hcjW
    have hVj : j ⁻¹ᵁ V ≤ O := (Scheme.Hom.preimage_mono _ hVW).trans hjW
    have hπinj := (bijective_app_of_isIso_morphismRestrict π hVc).1
    have hcinj := (bijective_app_of_isIso_morphismRestrict c hVj).1
    have hja : j.app V a = 0 := by
      apply hcinj
      apply hπinj
      calc _ = (ψ.app V) a := rfl
        _ = 0 := ha
        _ = _ := by rw [map_zero]; exact (map_zero _).symm
    obtain ⟨m', rfl⟩ : ∃ m', e.hom.app V m' = m :=
      ⟨e.inv.app V m, by rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
        e.inv_hom_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]⟩
    have h0 : a • m' = 0 := by
      rw [smul_pushforward, hja, zero_smul]
      rfl
    rw [← Scheme.Modules.Hom.app_smul, h0, map_zero]
  have hunit := bijective_unit_app_of_le ψ F W hkill
  have hmul := bijective_mulSection_app G' L s hbasis
  have hα : ∀ V : X.Opens, V ≤ W → Function.Bijective (α.app V) := fun V hV =>
    (hmul (ψ ⁻¹ᵁ V) ((Scheme.Hom.preimage_mono _ hV).trans (hψW.trans inf_le_left))).comp
      (hunit V hV)

  obtain ⟨hΦcoh, hΦiso⟩ := hn₀ n (le_max_left _ _)
  have hΦ : FiniteH.{u} A Φ := fun p => by
    obtain ⟨e'⟩ := hΦiso p
    have := ProjScheme.finite_H.{u} i (ProjScheme.twist i G' n)
      (isCoherent_tensor_of_invertible hG' hL) p
    exact Module.Finite.equiv e'

  have hxT : ψ.base y ∈ T := by
    rw [← hST, ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨c.base (π.base y), rfl⟩
  have hT' : IsClosed (T ∩ (W : Set X)ᶜ) := hT.inter W.isOpen.isClosed_compl
  have hT'T : T ∩ (W : Set X)ᶜ ⊂ T :=
    ⟨Set.inter_subset_left, fun h => (h hxT).2 hxW⟩
  have hK : FiniteH.{u} A (kernel α) :=
    have := hΦcoh.1
    IH _ hT' hT'T (kernel α) (isCoherent_kernel α hF)
      ((hFT.of_mono (kernel.ι α)).inter (kernel_supportedIn α W hα) hT W.isOpen.isClosed_compl)
  have hΦT : Scheme.Modules.SupportedIn Φ T := by
    refine ((Scheme.Modules.SupportedIn.univ _).pushforward ψ).mono ?_
    rintro _ ⟨y', -, rfl⟩
    rw [← hST, ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨c.base (π.base y'), rfl⟩
  have hC : FiniteH.{u} A (cokernel α) :=
    IH _ hT' hT'T (cokernel α) (isCoherent_cokernel α hΦcoh)
      ((hΦT.of_epi (cokernel.π α)).inter (cokernel_supportedIn α W hα) hT
        W.isOpen.isClosed_compl)
  exact FiniteH.of_shortExact₂ (kerCoimSC_shortExact α) hK
    (FiniteH.of_shortExact₁ (coimCokSC_shortExact α) hΦ hC)
end
end GroundTheory.Arith.SchemeCoh
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A]
theorem solution
    (X : Scheme.{u}) [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))] (T : Closeds X) :
    ∀ F : X.Modules, IsCoherent F → Scheme.Modules.SupportedIn F T → FiniteH.{u} A F := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of A))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of A))
  have : IsNoetherian X := ⟨⟩
  induction T using WellFoundedLT.induction with
  | _ T IH =>
    intro F hF hFT
    refine finiteH_step X T T.isClosed (fun T' hT' hlt F' hF' hF'T' => ?_) F hF hFT
    exact IH ⟨T', hT'⟩ hlt F' hF' hF'T'
