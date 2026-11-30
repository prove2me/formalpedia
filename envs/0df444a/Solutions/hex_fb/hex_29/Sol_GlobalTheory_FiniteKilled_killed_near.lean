-- Prove2me | solution 1 for GlobalTheory.FiniteKilled.killed_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:24:40.6354+00:00
-- url     : https://prove2.me/submissions/5c984ed6-3ab4-4245-b18a-1197a084f1c0

import Mathlib
import Definitions.hex_f6.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvPowSubNsmulMemAugIdealSq
import Definitions.hex_d0.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalSequenceContinuityAll
import Definitions.hex_46.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNotMemSmulEqZeroOfSubmodule
import Definitions.hex_95.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSubgroupKilledNearPointOfFibre
import Theorems.hex_41.hex_8d.Thm_GlobalTheory_FiniteKilled_tmap_pt
import Theorems.hex_47.hex_39.Thm_GlobalTheory_FiniteKilled_pt_inj
import Theorems.hex_0f.hex_eb.Thm_GlobalTheory_FiniteKilled_pt_congr
import Theorems.hex_2a.hex_e0.Thm_GlobalTheory_FiniteKilled_exists_alg
import Theorems.hex_a2.hex_11.Thm_GlobalTheory_FiniteKilled_spec_eq_of_unit
import Theorems.hex_71.hex_45.Thm_GlobalTheory_FiniteKilled_isUnit_of_range
import Theorems.hex_97.hex_7a.Thm_GlobalTheory_NakAug_augmentation_agrees_after_inverting
import Theorems.hex_00.hex_8e.Thm_GlobalTheory_convPow_sub_nsmul_mem_augIdeal_sq
import Theorems.hex_b6.hex_07.Thm_GlobalTheory_exists_not_mem_ker_smul_mem_map_of_one_tmul_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj TensorProduct
set_option autoImplicit false
open GlobalTheory GlobalTheory.FiniteKilled
namespace GlobalTheory.FiniteKilled
theorem _root_.solution : ∀ (S' : Scheme.{0}) [IsLocallyNoetherian S'] (G : Over S') [GrpObj G] [IsCommMonObj G] (Z : Over S') (i : Z ⟶ G) (V₀ : S'.Opens) (d : ℕ) (s : S'), Mono i → s ∈ V₀ → IsFinite (Z.hom ∣_ V₀) → (∀ T : Over S', Set.range T.hom.base ⊆ (V₀ : Set S') → ∃ z : T ⟶ Z, z ≫ i = 1) → (∀ (T : Over S') (a b : T ⟶ Z), Set.range T.hom.base ⊆ (V₀ : Set S') → ∃ c : T ⟶ Z, c ≫ i = (a ≫ i) * (b ≫ i)) → (∀ (T : Over S') (a : T ⟶ Z), Set.range T.hom.base ⊆ (V₀ : Set S') → ∃ c : T ⟶ Z, c ≫ i = (a ≫ i)⁻¹) → IsUnit ((d : ℕ) : S'.residueField s) → (∀ (T : Over S') (z : T ⟶ Z), (∃ f : T.left ⟶ Spec (S'.residueField s), T.hom = f ≫ S'.fromSpecResidueField s) → (z ≫ i) ^ d = 1) → ∃ V : S'.Opens, s ∈ V ∧ V ≤ V₀ ∧ ∀ (T : Over S') (z : T ⟶ Z), Set.range T.hom.base ⊆ (V : Set S') → (z ≫ i) ^ d = 1 := by
  intro S' _ G _ _ Z i V₀ d s hi hs hfin hone hmul hinv hd hfib

  obtain ⟨U, hU, hsU, hUV⟩ := exists_isAffineOpen_mem_and_subset hs
  have hUV : U ≤ V₀ := hUV
  have hfU : IsFinite (Z.hom ∣_ U) := by
    haveI : MorphismProperty.RespectsIso @IsFinite :=
      MorphismProperty.respectsIso_of_isStableUnderComposition (fun _ _ f (_ : IsIso f) => inferInstance)
    have h1 : IsFinite (Z.hom ∣_ V₀ ∣_ (V₀.ι ⁻¹ᵁ U)) := inferInstance
    rw [MorphismProperty.arrow_mk_iso_iff (P := @IsFinite) (morphismRestrictRestrict _ _ _),
      Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hUV] at h1
    exact h1
  haveI : IsAffine U := hU
  set W : Z.left.Opens := Z.hom ⁻¹ᵁ U with hWdef
  have hW : IsAffineOpen W := by
    have h1 := (IsAffineHom.isAffine_preimage (f := Z.hom ∣_ U) ⊤ (isAffineOpen_top _)).image_of_isOpenImmersion
      (Z.hom ⁻¹ᵁ U).ι
    rwa [Scheme.Hom.preimage_top, Scheme.Opens.ι_image_top] at h1
  let A : CommRingCat.{0} := Γ(S', U)
  let B : CommRingCat.{0} := Γ(Z.left, W)
  let φ : A ⟶ B := Z.hom.appLE U W le_rfl
  letI : Algebra A B := φ.hom.toAlgebra
  have hφ : φ = CommRingCat.ofHom (algebraMap A B) := rfl
  haveI hfinAB : Module.Finite A B := by
    have h1 := IsFinite.finite_app (Z.hom ∣_ U) ⊤ (isAffineOpen_top _)
    rw [morphismRestrict_app'] at h1
    have gen : ∀ (U₁ : S'.Opens) (W₁ : Z.left.Opens) (e₁ : U₁ = U) (e₂ : W₁ = W) (hle : W₁ ≤ Z.hom ⁻¹ᵁ U₁),
        (Z.hom.appLE U₁ W₁ hle).hom.Finite → φ.hom.Finite := by
      rintro _ _ rfl rfl _ h; exact h
    exact gen _ _ (Scheme.Opens.ι_image_top U) (by simp [W]) _ h1
  have hS : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let jU := hU.fromSpec
  let jW := hW.fromSpec
  have hc : Spec.map φ ≫ jU = jW ≫ Z.hom := IsAffineOpen.SpecMap_appLE_fromSpec Z.hom hU hW le_rfl

  have hrange : ∀ (T : Over S') (z : T ⟶ Z), Set.range T.hom.base ⊆ (U : Set S') →
      ∃ k : T.left ⟶ Spec B, k ≫ jW = z.left := by
    intro T z hT
    refine ⟨IsOpenImmersion.lift jW z.left ?_, IsOpenImmersion.lift_fac _ _ _⟩
    rintro _ ⟨x, rfl⟩
    rw [hW.range_fromSpec]
    show Z.hom.base (z.left.base x) ∈ U
    rw [← Scheme.Hom.comp_apply, Over.w z]
    exact hT ⟨x, rfl⟩
  have hrT : ∀ (R : CommRingCat.{0}) (χ : A ⟶ R), Set.range (tst jU χ).hom.base ⊆ (U : Set S') := by
    rintro R χ _ ⟨x, rfl⟩
    rw [← hU.range_fromSpec]
    exact ⟨_, (Scheme.Hom.comp_apply _ _ x).symm⟩
  have hfac : ∀ (R : CommRingCat.{0}) (χ : A ⟶ R) (z : tst jU χ ⟶ Z), ∃ (ψ : B ⟶ R) (h : φ ≫ ψ = χ),
      z = pt hc ψ h := by
    intro R χ z
    obtain ⟨k, hk⟩ := hrange _ z (hrT R χ)
    have hk' : Spec.map (Spec.preimage (k : Spec R ⟶ Spec B)) = k := Spec.map_preimage _
    have h : φ ≫ Spec.preimage k = χ := by
      apply Spec.map_injective
      rw [Spec.map_comp, hk', ← cancel_mono jU]
      erw [Category.assoc, hc, ← Category.assoc, hk, Over.w z]
      rfl
    refine ⟨Spec.preimage k, h, ?_⟩
    ext1
    change z.left = Spec.map (Spec.preimage k) ≫ jW
    rw [hk']
    exact hk.symm
  obtain ⟨ε, Δ, hc1, hc2, hpow⟩ := exists_alg hφ hc i
    (fun R χ => hone _ ((hrT R χ).trans hUV)) (fun R χ a b => hmul _ a b ((hrT R χ).trans hUV)) hfac
  let α := powAlg ε Δ
  have hund : ∀ n, φ ≫ CommRingCat.ofHom (α n).toRingHom = φ := fun n => by
    ext a; exact (α n).commutes a
  have hcot := GlobalTheory.convPow_sub_nsmul_mem_augIdeal_sq A B ε Δ α hc1 hc2 rfl (fun n => rfl)

  let κ := S'.residueField s
  let χκ : A ⟶ κ := S'.presheaf.germ U s hsU ≫ S'.residue s
  letI : Algebra A κ := χκ.hom.toAlgebra
  let R := CommRingCat.of (κ ⊗[A] B)
  let incl : B →ₐ[A] κ ⊗[A] B := Algebra.TensorProduct.includeRight
  let incL : κ →ₐ[A] κ ⊗[A] B := Algebra.TensorProduct.includeLeft
  let χR : A ⟶ R := CommRingCat.ofHom (algebraMap A (κ ⊗[A] B))
  have hincl : φ ≫ CommRingCat.ofHom incl.toRingHom = χR := by ext a; exact incl.commutes a
  have hTk : (tst jU χR).hom = Spec.map (CommRingCat.ofHom incL.toRingHom) ≫ S'.fromSpecResidueField s := by
    rw [Scheme.fromSpecResidueField, ← hU.fromSpecStalk_eq_fromSpecStalk hsU, IsAffineOpen.fromSpecStalk]
    change Spec.map χR ≫ jU = _
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    congr 2
  have hfibk : (pt hc (CommRingCat.ofHom incl.toRingHom) hincl ≫ i) ^ d = 1 := hfib _ _ ⟨_, hTk⟩
  have hpt : ∀ n, pt hc (CommRingCat.ofHom (α n).toRingHom ≫ CommRingCat.ofHom incl.toRingHom)
      (by rw [← Category.assoc, hund n, hincl]) ≫ i = (pt hc (CommRingCat.ofHom incl.toRingHom) hincl ≫ i) ^ n := by
    intro n
    rw [← tmap_pt hc _ hincl _ (hund n), Category.assoc, hpow n (hund n), comp_pow, ← Category.assoc, tmap_pt,
      pt_congr hc _ (Category.id_comp _)]
  have heq : CommRingCat.ofHom (α d).toRingHom ≫ CommRingCat.ofHom incl.toRingHom =
      CommRingCat.ofHom (α 0).toRingHom ≫ CommRingCat.ofHom incl.toRingHom :=
    pt_inj hc i _ _ _ _ (by rw [hpt d, hpt 0, hfibk, pow_zero])
  have hzero : ∀ b : B, (1 : κ) ⊗ₜ[A] (α d b - algebraMap A B (ε b)) = 0 := by
    intro b
    have := congrArg (fun f => f.hom b) heq
    rw [TensorProduct.tmul_sub, sub_eq_zero]
    exact this
  let P : Ideal A := RingHom.ker (algebraMap A κ)
  have hfibP : ∀ b, ∃ f : A, f ∉ P ∧ f • (α d b - algebraMap A B (ε b)) ∈ P.map (algebraMap A B) :=
    fun b => GlobalTheory.exists_not_mem_ker_smul_mem_map_of_one_tmul_eq_zero A B κ _ (hzero b)
  haveI : P.IsPrime := RingHom.ker_isPrime _
  have hdP : (d : A) ∉ P := by
    rw [RingHom.mem_ker, map_natCast]; exact hd.ne_zero
  obtain ⟨g, hgP, hg⟩ := GlobalTheory.NakAug.augmentation_agrees_after_inverting A B P ε (α d) d hdP (hcot d) hfibP
  refine ⟨S'.basicOpen g, ?_, (S'.basicOpen_le g).trans hUV, ?_⟩
  · rw [Scheme.mem_basicOpen S' g s hsU, ← IsLocalRing.residue_ne_zero_iff_isUnit]
    intro h0
    exact hgP (RingHom.mem_ker.mpr h0)
  · intro T z hT
    have hTU : Set.range T.hom.base ⊆ (U : Set S') := hT.trans (S'.basicOpen_le g)
    obtain ⟨k, hk⟩ := hrange T z hTU
    have hkT : k ≫ Spec.map φ ≫ jU = T.hom := by rw [hc, ← Category.assoc, hk, Over.w z]
    let H : T ⟶ tst jU φ := Over.homMk k hkT
    have hz : z = H ≫ pt hc (𝟙 B) (Category.comp_id φ) := by
      ext1
      change z.left = k ≫ Spec.map (𝟙 B) ≫ jW
      rw [Spec.map_id, Category.id_comp, hk]
    have hkey : k ≫ Spec.map (CommRingCat.ofHom (α d).toRingHom) =
        k ≫ Spec.map (CommRingCat.ofHom (α 0).toRingHom) := by
      refine spec_eq_of_unit k _ _ (φ.hom g) (isUnit_of_range hU k φ g ?_) ?_
      · intro x; rw [hkT]; exact hT ⟨x, rfl⟩
      · intro b; have := hg b; rwa [Algebra.smul_def] at this
    have hHeq : H ≫ pt hc (CommRingCat.ofHom (α d).toRingHom) (hund d) =
        H ≫ pt hc (CommRingCat.ofHom (α 0).toRingHom) (hund 0) := by
      ext1
      change k ≫ Spec.map _ ≫ jW = k ≫ Spec.map _ ≫ jW
      rw [← Category.assoc, hkey, Category.assoc]
    rw [hz, Category.assoc, ← comp_pow, ← hpow d (hund d), ← Category.assoc, hHeq, Category.assoc,
      hpow 0 (hund 0), pow_zero, comp_one]
end GlobalTheory.FiniteKilled
