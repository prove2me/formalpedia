-- Prove2me | solution 1 for GlobalTheory.TorusQuotientLift.exists_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:06:22.569841+00:00
-- url     : https://prove2.me/submissions/85233317-435e-463c-8060-cbf06d6e3da7

import Mathlib
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSchemeOfThickenings
import Definitions.hex_d9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfIsAffinePullbackQuotientOfIsNilpotent
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableAffineOpenFunctionsWeightGraded
import Definitions.hex_70.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableOfSurjective
import Definitions.hex_af.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfRingMaps
import Definitions.hex_64.hex_66.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KerAppEqMapAppLEOfIsPullback
import Definitions.hex_a7.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTorusQuotientSchemeOverNilpotentThickening
import Theorems.hex_72.hex_48.Thm_GlobalTheory_TorusQuotientLift_hom_ext_appLE
import Theorems.hex_05.hex_33.Thm_GlobalTheory_TorusQuotientLift_le_of_preimage_le
import Theorems.hex_12.hex_7d.Thm_GlobalTheory_TorusQuotientLift_exists_preimage_eq
import Theorems.hex_8a.hex_54.Thm_GlobalTheory_TorusQuotientLift_exists_factor
import Theorems.hex_7c.hex_d1.Thm_GlobalTheory_TorusQuotientLift_appLE_rs
import Theorems.hex_78.hex_88.Thm_GlobalTheory_AffineThickening_Lifts_preimage_basicOpen
import Theorems.hex_c7.hex_ba.Thm_GlobalTheory_AffineThickening_app_rs
import Theorems.hex_65.hex_f2.Thm_GlobalTheory_AffineThickening_eq_of_preimage_eq
import Theorems.hex_bd.hex_e2.Thm_GlobalTheory_RingGlue_exists_hom_of_ring_maps
import Theorems.hex_fb.hex_28.Thm_GlobalTheory_ThickGlue_exists_scheme_of_thickenings
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_58.hex_bf.Thm_GlobalTheory_isPullback_red_of_ker_app_le_map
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open GlobalTheory.UU GlobalTheory.AffineThickening
noncomputable section
open GlobalTheory GlobalTheory.TorusQuotientLift
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.TorusQuotientLift
theorem _root_.solution {A : Type} [CommRing A] {J : Ideal A} (hJ : IsNilpotent J) {G G₀ B₀ : Scheme.{0}}
    (g : G ⟶ Spec (CommRingCat.of A)) (F : G₀ ⟶ G) [IsClosedImmersion F] [Surjective F]
    (b₀ : B₀ ⟶ Spec (CommRingCat.of (A ⧸ J))) (q₀ : G₀ ⟶ B₀) (hF : F ≫ g = q₀ ≫ b₀ ≫ red J)
    (R : ∀ V : G.Opens, Subring Γ(G, V))
    (hres : ∀ (V V' : G.Opens) (h : V' ≤ V), ∀ a ∈ R V, rs h a ∈ R V')
    (hbase : ∀ V c, (g.appLE ⊤ V le_top).hom c ∈ R V)
    (hinj : ∀ U, Function.Injective (q₀.app U).hom)
    (hdesc : ∀ (U : B₀.Opens) (V : G.Opens) (e : F ⁻¹ᵁ V = q₀ ⁻¹ᵁ U), ∀ a ∈ R V,
      ∃ c, (q₀.app U).hom c = (F.appLE V _ e.ge).hom a)
    (𝒰 : Set B₀.Opens) (haff : ∀ U ∈ 𝒰, IsAffineOpen U) (hbasic : ∀ U ∈ 𝒰, ∀ f : Γ(B₀, U), B₀.basicOpen f ∈ 𝒰)
    (hcov : ∀ b : B₀, ∃ U ∈ 𝒰, b ∈ U)
    (hsurj : ∀ U ∈ 𝒰, ∀ (V : G.Opens) (e : F ⁻¹ᵁ V = q₀ ⁻¹ᵁ U) (c : Γ(B₀, U)),
      ∃ a ∈ R V, (F.appLE V _ e.ge).hom a = (q₀.app U).hom c)
    (hker : ∀ U ∈ 𝒰, ∀ (V : G.Opens) (e : F ⁻¹ᵁ V = q₀ ⁻¹ᵁ U) (a : R V), (F.appLE V _ e.ge).hom a = 0 →
      a ∈ J.map ((baseMap g V).codRestrict (R V) fun _ => hbase V _))
    (hloc : ∀ U ∈ 𝒰, ∀ (V : G.Opens) (_ : F ⁻¹ᵁ V = q₀ ⁻¹ᵁ U) (a : R V) (V' : G.Opens) (h : V' ≤ V),
      V' = G.basicOpen a.1 →
      letI := ((rs h).restrict _ _ (hres _ _ h)).toAlgebra
      IsLocalization.Away a (R V')) :
    ∃ (B : Scheme.{0}) (s : B ⟶ Spec (CommRingCat.of A)) (q : G ⟶ B) (j : B₀ ⟶ B), q ≫ s = g ∧
      IsPullback j b₀ s (red J) ∧ q₀ ≫ j = F ≫ q ∧ ∀ b : B, ∃ V : B.Opens, b ∈ V ∧ j ⁻¹ᵁ V ∈ 𝒰 ∧ IsAffineOpen V ∧
        Function.Injective (q.app V).hom ∧ ∀ a, a ∈ R (q ⁻¹ᵁ V) ↔ ∃ c, (q.app V).hom c = a := by
  choose W hW using fun U : B₀.Opens => exists_preimage_eq F (q₀ ⁻¹ᵁ U)
  have hm : Monotone W := fun U U' h => le_of_preimage_le F (by rw [hW, hW]; exact q₀.preimage_mono h)
  let 𝒜 := subPresheaf R hres W hm
  choose π₀ hπ₀ using fun U : B₀.Opens => exists_factor _ (hinj U)
    ((F.appLE (W U) _ (hW U).ge).hom.comp (R (W U)).subtype) fun a => hdesc U _ (hW U) a.1 a.2
  have hπ : ∀ U (a : R (W U)), (q₀.app U).hom (π₀ U a) = (F.appLE (W U) _ (hW U).ge).hom a.1 := hπ₀
  let π : 𝒜 ⟶ B₀.presheaf :=
    { app U := CommRingCat.ofHom (π₀ U.unop)
      naturality U U' i := by
        ext a
        apply hinj U'.unop
        refine (hπ _ _).trans (Eq.trans ?_ (app_rs q₀ i.unop.le _).symm)
        exact (appLE_rs F (hm i.unop.le) _ _ _ _).trans (congrArg _ (hπ _ a).symm) }
  let inc : ∀ U, 𝒜.obj (op U) ⟶ Γ(G, W U) := fun U => CommRingCat.ofHom (R (W U)).subtype
  let α : ∀ U, A →+* R (W U) := fun U => (baseMap g (W U)).codRestrict (R _) fun _ => hbase _ _
  have hk : ∀ U ∈ 𝒰, RingHom.ker (π₀ U) ≤ J.map (α U) := fun U hU a ha =>
    hker U hU _ (hW U) a (by rw [← hπ, (RingHom.mem_ker).1 ha, map_zero])
  obtain ⟨B, j, _, _, φ, hφ, hφ'⟩ := ThickGlue.exists_scheme_of_thickenings B₀ 𝒰 haff hbasic
    (eq_top_iff.2 fun b _ => TopologicalSpace.Opens.mem_sSup.2 (hcov b)) 𝒜 π
    (fun U hU => ⟨fun c => by
      obtain ⟨a, ha, e⟩ := hsurj U hU _ (hW U) c
      exact ⟨⟨a, ha⟩, hinj U ((hπ U ⟨a, ha⟩).trans e)⟩, by
      obtain ⟨n, hn⟩ := hJ
      have h : J.map (α U) ^ n = ⊥ := by rw [← Ideal.map_pow, hn]; exact Ideal.map_bot
      exact ⟨n, eq_bot_iff.2 ((Ideal.pow_right_mono (hk U hU) n).trans h.le)⟩⟩)
    (fun U hU a => hloc U hU _ (hW U) a _ _ (eq_of_preimage_eq (i := F) (by
      rw [hW, Scheme.preimage_basicOpen, Scheme.preimage_basicOpen]
      refine (congrArg G₀.basicOpen (hπ U a)).trans ?_
      rw [Scheme.basicOpen_appLE, Scheme.preimage_basicOpen, inf_eq_right]
      exact (G₀.basicOpen_le _).trans (hW U).le)))
  have hbas : ∀ (b : B) (O : B.Opens), b ∈ O → ∃ V : B.Opens, j ⁻¹ᵁ V ∈ 𝒰 ∧ b ∈ V ∧ V ≤ O := by
    intro b O hb
    obtain ⟨b, rfl⟩ := j.surjective b
    obtain ⟨U, hU, hbU⟩ := hcov b
    obtain ⟨f, hf, hbf⟩ := (haff U hU).exists_basicOpen_le (V := j ⁻¹ᵁ O) ⟨b, hb⟩ hbU
    obtain ⟨V, hV⟩ := exists_preimage_eq j (B₀.basicOpen f)
    exact ⟨V, hV ▸ hbasic U hU f, hV.ge hbf, le_of_preimage_le j (hV ▸ hf)⟩
  let κ := {V : B.Opens // j ⁻¹ᵁ V ∈ 𝒰}
  let ψ : ∀ k : κ, Γ(B, k.1) ⟶ Γ(G, W (j ⁻¹ᵁ k.1)) := fun k =>
    (φ k.1 k.2).hom ≫ inc _
  have hψ : ∀ (k m : κ) (e : m.1 ≤ k.1), B.presheaf.map (homOfLE e).op ≫ ψ m =
      ψ k ≫ G.presheaf.map (homOfLE (hm (j.preimage_mono e))).op := fun k m e => by
    simp only [ψ]
    rw [← Category.assoc, hφ' _ _ k.2 m.2 e, Category.assoc, Category.assoc]
    rfl
  have hmem : ∀ (x : G₀) (V : B.Opens), F x ∈ W (j ⁻¹ᵁ V) ↔ j (q₀ x) ∈ V := fun x V =>
    SetLike.ext_iff.1 (hW (j ⁻¹ᵁ V)) x
  obtain ⟨q, hq⟩ := RingGlue.exists_hom_of_ring_maps G B κ (fun k => W (j ⁻¹ᵁ k.1)) (fun k => k.1) (fun k => (hφ k.1 k.2).1) ψ
    (fun y => by
      obtain ⟨x, rfl⟩ := F.surjective y
      obtain ⟨V, h, hb, -⟩ := hbas (j (q₀ x)) ⊤ trivial
      exact ⟨⟨V, h⟩, (hmem x V).2 hb⟩)
    (fun k l y hk hl => by
      obtain ⟨x, rfl⟩ := F.surjective y
      obtain ⟨V, h, hb, hle⟩ := hbas (j (q₀ x)) (k.1 ⊓ l.1) ⟨(hmem x _).1 hk, (hmem x _).1 hl⟩
      exact ⟨⟨V, h⟩, _, _, hle.trans inf_le_left, hle.trans inf_le_right, (hmem x V).2 hb,
        hψ k ⟨V, h⟩ _, hψ l ⟨V, h⟩ _⟩)
  choose hq₁ hq₂ using hq
  let β : ∀ U, Γ(Spec (CommRingCat.of A), ⊤) ⟶ 𝒜.obj (op U) := fun U =>
    CommRingCat.ofHom (R := Γ(Spec (CommRingCat.of A), ⊤)) (S := R (W U))
      ((g.appLE ⊤ (W U) le_top).hom.codRestrict (R _) (hbase _))
  have hβ : ∀ (k m : κ) (e : m.1 ≤ k.1), (Spec (CommRingCat.of A)).presheaf.map (homOfLE (le_refl ⊤)).op ≫
      β _ ≫ (φ m.1 m.2).inv = (β _ ≫ (φ k.1 k.2).inv) ≫ B.presheaf.map (homOfLE e).op := fun k m e => by
    rw [← cancel_mono (φ m.1 m.2).hom]
    simp only [Category.assoc]
    rw [hφ' _ _ k.2 m.2 e, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    ext c
    exact Subtype.ext (appLE_rs g (le_refl ⊤) (hm (j.preimage_mono e)) _ _ c)
  obtain ⟨s, hs⟩ := RingGlue.exists_hom_of_ring_maps B (Spec (CommRingCat.of A)) κ (fun k => k.1) (fun _ => ⊤) (fun _ => isAffineOpen_top _)
    (fun k => β _ ≫ (φ k.1 k.2).inv)
    (fun b => by
      obtain ⟨V, h, hb, -⟩ := hbas b ⊤ trivial
      exact ⟨⟨V, h⟩, hb⟩)
    (fun k l b hk hl => by
      obtain ⟨V, h, hb, hle⟩ := hbas b (k.1 ⊓ l.1) ⟨hk, hl⟩
      exact ⟨⟨V, h⟩, hle.trans inf_le_left, hle.trans inf_le_right, le_rfl, le_rfl, hb,
        hβ k ⟨V, h⟩ _, hβ l ⟨V, h⟩ _⟩)
  choose hs₁ hs₂ using hs
  have hπ' : ∀ U, π.app (op U) ≫ q₀.app U =
      inc U ≫ F.appLE (W U) _ (hW U).ge := fun U => by
    ext a
    exact hπ U a
  have hsq : q₀ ≫ j = F ≫ q := hom_ext_appLE _ _ fun x => by
    obtain ⟨V, h, hb, -⟩ := hbas (j (q₀ x)) ⊤ trivial
    refine ⟨q₀ ⁻¹ᵁ j ⁻¹ᵁ V, V, le_rfl, (hW _).ge.trans (F.preimage_mono (hq₁ ⟨V, h⟩)), hb, (hφ V h).1, ?_⟩
    rw [← Scheme.Hom.appLE_comp_appLE F q V (W (j ⁻¹ᵁ V)) _ (hq₁ ⟨V, h⟩) (hW _).ge, hq₂ ⟨V, h⟩]
    simp only [ψ, Category.assoc]
    rw [← hπ', ← Category.assoc, (hφ V h).2]
    exact (Scheme.Hom.appLE_eq_app _).trans (Scheme.Hom.comp_app _ _ _)
  have hqs : q ≫ s = g := hom_ext_appLE _ _ fun y => by
    obtain ⟨x, rfl⟩ := F.surjective y
    obtain ⟨V, h, hb, -⟩ := hbas (j (q₀ x)) ⊤ trivial
    refine ⟨W (j ⁻¹ᵁ V), ⊤, le_top, le_top, (hmem x V).2 hb, isAffineOpen_top _, ?_⟩
    rw [← Scheme.Hom.appLE_comp_appLE q s ⊤ V _ (hs₁ ⟨V, h⟩) (hq₁ ⟨V, h⟩), hq₂ ⟨V, h⟩, hs₂ ⟨V, h⟩]
    simp only [ψ, Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  have hjs : j ≫ s = b₀ ≫ red J := hom_ext_appLE _ _ fun b => by
    obtain ⟨V, h, hb, -⟩ := hbas (j b) ⊤ trivial
    refine ⟨j ⁻¹ᵁ V, ⊤, le_top, le_top, hb, isAffineOpen_top _, ?_⟩
    have : Mono (q₀.app (j ⁻¹ᵁ V)) := ConcreteCategory.mono_of_injective _ (hinj _)
    rw [← cancel_mono (q₀.app (j ⁻¹ᵁ V)), Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE]
    congr 1
    rw [← hF, ← hqs, ← Category.assoc, hsq, Category.assoc]
  refine ⟨B, s, q, j, hqs, isPullback_red_of_ker_app_le_map A J B₀ B j b₀ s ‹_› hjs fun b => ?_, hsq, fun b => ?_⟩
  · obtain ⟨V, h, hb, -⟩ := hbas b ⊤ trivial
    refine ⟨V, hb, (hφ V h).1, fun c hc => ?_⟩
    have h1 : (φ V h).hom.hom c ∈ J.map (α _) := hk _ h (by
      rw [← (hφ V h).2] at hc
      exact hc)
    have h2 := Ideal.mem_map_of_mem (φ V h).inv.hom h1
    rw [Ideal.map_map, ← CommRingCat.comp_apply, Iso.hom_inv_id] at h2
    rw [hs₂ ⟨V, h⟩]
    exact h2
  · obtain ⟨V, h, hb, -⟩ := hbas b ⊤ trivial
    refine ⟨V, hb, h, (hφ V h).1, ?_⟩
    have e : q ⁻¹ᵁ V = W (j ⁻¹ᵁ V) := eq_of_preimage_eq (i := F) (by
      rw [hW, ← Scheme.Hom.comp_preimage, ← hsq, Scheme.Hom.comp_preimage])
    have key : ∀ (V' : G.Opens) (e : q ⁻¹ᵁ V = V'), (Function.Injective (q.appLE V V' e.ge).hom ∧
        ∀ a, a ∈ R V' ↔ ∃ c, (q.appLE V V' e.ge).hom c = a) → Function.Injective (q.app V).hom ∧
          ∀ a, a ∈ R (q ⁻¹ᵁ V) ↔ ∃ c, (q.app V).hom c = a := by
      rintro _ rfl H
      rwa [Scheme.Hom.appLE_eq_app] at H
    refine key _ e ?_
    rw [hq₂ ⟨V, h⟩]
    have hb := ConcreteCategory.bijective_of_isIso (φ V h).hom
    refine ⟨Subtype.val_injective.comp hb.1, fun a => ⟨fun ha => ?_, ?_⟩⟩
    · obtain ⟨c, hc⟩ := hb.2 ⟨a, ha⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    · rintro ⟨c, rfl⟩
      exact ((φ V h).hom.hom c).2
end GlobalTheory.TorusQuotientLift
