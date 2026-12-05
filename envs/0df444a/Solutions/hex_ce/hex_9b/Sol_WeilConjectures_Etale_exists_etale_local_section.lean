-- Prove2me | solution 1 for WeilConjectures.Etale.exists_etale_local_section
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:14:25.252667+00:00
-- url     : https://prove2.me/submissions/cf6d77ab-e38f-428f-b6e7-4f5bdb387a49

import Mathlib
import Definitions.hex_07.hex_b1.Def_WeilConjectures_Etale_FiniteEtaleRankOne
import Definitions.hex_b7.hex_b6.Def_WeilConjectures_Etale_RationalPointBaseChange
import Definitions.hex_7f.hex_b3.Def_WeilConjectures_Etale_ResidueFieldFractions
import Theorems.hex_b6.hex_f0.Thm_WeilConjectures_Etale_bijective_mapAlg_of_comp
import Theorems.hex_1a.hex_02.Thm_WeilConjectures_Etale_etale_tensorMap
import Theorems.hex_30.hex_ae.Thm_WeilConjectures_Etale_exists_smul_mem_range_of_unique

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_etale_local_section`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open TensorProduct

namespace WeilConjectures.Etale

universe u

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Module.Finite A B]
  [Algebra B C] [Algebra A C] [IsScalarTower A B C] [Algebra.Etale B C]

/-- Étale local sections at an isolated prime of a finite algebra -/
theorem _root_.solution (P : Ideal A) [P.IsPrime] (e : B) (he : IsIdempotentElem e)
    (r : Ideal B) [r.IsPrime] [r.LiesOver P] (her : e ∉ r)
    (hr : ∀ r' : Ideal B, r'.IsPrime → r'.LiesOver P → e ∉ r' → r' = r)
    (ψ : C →ₐ[B] r.ResidueField) :
    ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra A A₁) (_ : Algebra.Etale A A₁)
      (χ : A₁ →ₐ[A] P.ResidueField) (h : A₁ ⊗[A] B) (σ : C →+* Localization.Away h),
      σ.comp (algebraMap B C) = (algebraMap (A₁ ⊗[A] B) (Localization.Away h)).comp
        (Algebra.TensorProduct.includeRight (R := A) (A := A₁) (B := B)).toRingHom ∧
      h * (1 ⊗ₜ e) = h ∧
      ∀ 𝔮 : Ideal (A₁ ⊗[A] B), 𝔮.IsPrime →
        𝔮.comap (algebraMap A₁ (A₁ ⊗[A] B)) = RingHom.ker χ.toRingHom →
        𝔮.comap (Algebra.TensorProduct.includeRight (R := A) (A := A₁) (B := B)).toRingHom = r →
        h ∉ 𝔮 := by

  set Q := RingHom.ker ψ.toRingHom
  have : Q.IsPrime := RingHom.ker_isPrime _
  have : Q.LiesOver r := ker_liesOver_of_algHom r ψ
  have : Q.LiesOver P := Ideal.LiesOver.trans Q r P
  have : Algebra.FiniteType A C := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have : Algebra.QuasiFinite A C := Algebra.QuasiFinite.trans A B C
  have : Algebra.QuasiFiniteAt A Q := inferInstance
  obtain ⟨A₁, _, _, _, P₁, _, _, ε, hε, P₁', _, _, hP₁'Q, hεP₁', hκ₁, hfin, huniq⟩ :=
    Algebra.exists_etale_isIdempotentElem_forall_liesOver_eq P Q

  let κP := P.ResidueField
  let κr := r.ResidueField
  let ι : κP →ₐ[A] κr := Ideal.ResidueField.mapₐ P r (Algebra.ofId A B) (r.over_def P)
  let e₁ : P.ResidueField ≃ₐ[A] P₁.ResidueField := AlgEquiv.ofBijective _ hκ₁
  let χ₁ : A₁ →ₐ[A] κP := e₁.symm.toAlgHom.comp (IsScalarTower.toAlgHom A A₁ P₁.ResidueField)
  have hχ₁x : ∀ x, χ₁ x = 0 ↔ x ∈ P₁ := fun x ↦ by
    change e₁.symm (algebraMap A₁ P₁.ResidueField x) = 0 ↔ _
    rw [map_eq_zero_iff _ e₁.symm.injective, Ideal.algebraMap_residueField_eq_zero]
  have hχ₁ : RingHom.ker χ₁.toRingHom = P₁ := by
    ext x
    exact hχ₁x x
  have hι : Function.Injective ι := ι.toRingHom.injective
  let ρ : A₁ ⊗[A] B →ₐ[A] κr :=
    Algebra.TensorProduct.lift (ι.comp χ₁) (IsScalarTower.toAlgHom A B κr) (fun _ _ ↦ .all _ _)
  have hρl : ∀ x : A₁, ρ (x ⊗ₜ 1) = ι (χ₁ x) := fun x ↦ by simp [ρ]
  have hρr : ∀ b : B, ρ (1 ⊗ₜ b) = algebraMap B κr b := fun b ↦ by simp [ρ]
  set r₁ := RingHom.ker ρ.toRingHom with hr₁def
  have : r₁.IsPrime := RingHom.ker_isPrime _
  have hr₁r : r₁.comap (Algebra.TensorProduct.includeRight (R := A) (A := A₁) (B := B)).toRingHom
      = r := by
    ext b
    simp only [r₁, Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply, hρr]
    exact Ideal.algebraMap_residueField_eq_zero
  have hr₁P : r₁.comap (algebraMap A₁ (A₁ ⊗[A] B)) = P₁ := by
    ext x
    simp only [Ideal.mem_comap, r₁, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, hρl,
      map_eq_zero_iff _ hι, ← hχ₁]
  have : r₁.LiesOver P₁ := ⟨hr₁P.symm⟩

  have huniqB : ∀ 𝔮 : Ideal (A₁ ⊗[A] B), 𝔮.IsPrime → 𝔮.LiesOver P₁ →
      𝔮.comap (Algebra.TensorProduct.includeRight (R := A) (A := A₁) (B := B)).toRingHom = r →
      𝔮 = r₁ := fun 𝔮 _ _ h𝔮 ↦
    Ideal.eq_of_comap_eq_comap_of_bijective_residueFieldMap hκ₁ 𝔮 r₁ (by rw [h𝔮, hr₁r])
  let ψ₁ : A₁ ⊗[A] C →ₐ[A] κr :=
    Algebra.TensorProduct.lift (ι.comp χ₁) (ψ.restrictScalars A) (fun _ _ ↦ .all _ _)
  have hψ₁l : ∀ x : A₁, ψ₁ (x ⊗ₜ 1) = ι (χ₁ x) := fun x ↦ by simp [ψ₁]
  have hψ₁r : ∀ c : C, ψ₁ (1 ⊗ₜ c) = ψ c := fun c ↦ by simp [ψ₁]
  have : (RingHom.ker ψ₁.toRingHom).IsPrime := RingHom.ker_isPrime _
  have : (RingHom.ker ψ₁.toRingHom).LiesOver P₁ := by
    refine ⟨?_⟩
    ext x
    simp only [Ideal.under, Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, hψ₁l, map_eq_zero_iff _ hι, ← hχ₁]
  have hkerψ₁ : RingHom.ker ψ₁.toRingHom = P₁' :=
    Ideal.eq_of_comap_eq_comap_of_bijective_residueFieldMap hκ₁ _ P₁' (by
      rw [hP₁'Q]
      ext c
      simp [hψ₁r, Q])
  have hψ₁ε : ψ₁ ε ≠ 0 := fun h ↦ hεP₁' (hkerψ₁ ▸ h)

  let B₁ := A₁ ⊗[A] B
  let C₁ := A₁ ⊗[A] C
  let _ : Algebra B₁ C₁ := (tensorMap A B C A₁).toRingHom.toAlgebra
  have : Algebra.Etale B₁ C₁ := etale_tensorMap A B C A₁
  have : IsScalarTower A₁ B₁ C₁ := IsScalarTower.of_algebraMap_eq (fun x ↦ by
    change x ⊗ₜ[A] (1 : C) = (tensorMap A B C A₁) (x ⊗ₜ 1)
    simp)
  set eC : C₁ := algebraMap B₁ C₁ (1 ⊗ₜ e) with heC
  have heC' : eC = (1 : A₁) ⊗ₜ[A] algebraMap B C e := by
    change (tensorMap A B C A₁) (1 ⊗ₜ e) = _
    simp
  have heCidem : IsIdempotentElem eC := by
    rw [heC', IsIdempotentElem, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← map_mul, he.eq]
  have hψ₁eC : ψ₁ eC ≠ 0 := by
    rw [heC', hψ₁r, AlgHom.commutes]
    rwa [Ne, Ideal.algebraMap_residueField_eq_zero]
  set η := ε * eC with hη
  have hηidem : IsIdempotentElem η := hε.mul heCidem
  have hψ₁η : ψ₁ η ≠ 0 := by rw [hη, map_mul]; exact mul_ne_zero hψ₁ε hψ₁eC
  let T := Localization.Away η
  have : IsScalarTower B₁ C₁ T := inferInstance
  have : IsScalarTower A₁ B₁ T := IsScalarTower.of_algebraMap_eq (fun x ↦ by
    rw [IsScalarTower.algebraMap_apply A₁ C₁ T, IsScalarTower.algebraMap_apply A₁ B₁ C₁,
      ← IsScalarTower.algebraMap_apply B₁ C₁ T])
  have : Algebra.Etale B₁ T := Algebra.Etale.comp B₁ C₁ T

  have hfinT : Module.Finite A₁ T := by
    have hεu : IsUnit (algebraMap C₁ T ε) := by
      refine isUnit_of_mul_isUnit_left (y := algebraMap C₁ T eC) ?_
      rw [← map_mul]
      exact IsLocalization.Away.algebraMap_isUnit η
    let φ0 : Localization.Away ε →+* T := IsLocalization.Away.lift ε hεu
    have hφ0 : ∀ c : C₁, φ0 (algebraMap C₁ _ c) = algebraMap C₁ T c := fun c ↦
      IsLocalization.Away.lift_eq ε hεu c
    let φ : Localization.Away ε →ₐ[A₁] T :=
      { φ0 with
        commutes' := fun x ↦ by
          change φ0 (algebraMap A₁ _ x) = _
          rw [IsScalarTower.algebraMap_apply A₁ C₁ (Localization.Away ε), hφ0,
            ← IsScalarTower.algebraMap_apply] }
    refine Module.Finite.of_surjective φ.toLinearMap (fun z ↦ ?_)
    obtain ⟨c, rfl⟩ := IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem η hηidem z
    exact ⟨algebraMap C₁ (Localization.Away ε) c, hφ0 c⟩
  have : Module.Finite B₁ T := Module.Finite.of_restrictScalars_finite A₁ B₁ T

  have hψη : IsUnit (ψ₁.toRingHom η) := Ne.isUnit hψ₁η
  let ψT : T →+* κr := IsLocalization.Away.lift η hψη
  have hψT : ∀ c : C₁, ψT (algebraMap C₁ T c) = ψ₁ c := fun c ↦
    IsLocalization.Away.lift_eq η hψη c
  have hψTB : ∀ x : B₁, ψT (algebraMap B₁ T x) = ρ x := by
    intro x
    rw [IsScalarTower.algebraMap_apply B₁ C₁ T, hψT]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b =>
      change ψ₁ ((tensorMap A B C A₁) (a ⊗ₜ b)) = ρ (a ⊗ₜ b)
      simp only [tensorMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        IsScalarTower.coe_toAlgHom', ψ₁, ρ, Algebra.TensorProduct.lift_tmul, AlgHom.coe_comp,
        Function.comp_apply, AlgHom.coe_restrictScalars', AlgHom.commutes]
      rfl
  set RT := RingHom.ker ψT with hRT
  have : RT.IsPrime := RingHom.ker_isPrime _
  have hRTr₁ : RT.comap (algebraMap B₁ T) = r₁ := by
    ext x
    simp [RT, hψTB, r₁]
  have : RT.LiesOver r₁ := ⟨hRTr₁.symm⟩
  have hRTC : RT.comap (algebraMap C₁ T) = P₁' := by
    rw [← hkerψ₁]
    ext c
    simp [RT, hψT]

  have huniqT : ∀ R' : Ideal T, R'.IsPrime → R'.LiesOver r₁ → R' = RT := by
    intro R' _ hR'
    have hmap : ∀ R'' : Ideal T, R''.IsPrime →
        (R''.comap (algebraMap C₁ T)).map (algebraMap C₁ T) = R'' := fun R'' _ ↦
      IsLocalization.map_under (Submonoid.powers η) T R''
    have hR'C : R'.comap (algebraMap C₁ T) = P₁' := by
      have : (R'.comap (algebraMap C₁ T)).IsPrime := Ideal.comap_isPrime _ _
      refine huniq _ this ⟨?_⟩ (fun hε' ↦ ?_)
      · rw [Ideal.under, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq,
          IsScalarTower.algebraMap_eq A₁ B₁ T, ← Ideal.comap_comap]
        have h1 : R'.comap (algebraMap B₁ T) = r₁ := hR'.over.symm
        rw [h1, hr₁P]
      · have : η ∈ R'.comap (algebraMap C₁ T) := Ideal.mul_mem_right _ _ hε'
        exact (‹R'.IsPrime›.ne_top) (Ideal.eq_top_of_isUnit_mem _ this
          (IsLocalization.Away.algebraMap_isUnit η))
    rw [← hmap R' ‹_›, ← hmap RT ‹_›, hR'C, hRTC]
  have hκT : Function.Bijective (Ideal.ResidueField.mapₐ r₁ RT (Algebra.ofId B₁ T)
      (RT.over_def r₁)) := by
    refine WeilConjectures.Etale.bijective_mapAlg_of_comp ψT r₁ RT rfl (fun y ↦ ?_)
    obtain ⟨a, b, hb, hab⟩ := exists_mul_algebraMap_eq r y
    refine ⟨1 ⊗ₜ a, 1 ⊗ₜ b, ?_, ?_⟩
    · rwa [hψTB, hρr]
    · rwa [hψTB, hψTB, hρr, hρr]
  obtain ⟨b, hbr₁, hb⟩ := exists_smul_mem_range_of_unique r₁ RT huniqT hκT

  have hincl : ∀ a₀ : A, (Algebra.TensorProduct.includeRight (R := A) (A := A₁) (B := B))
      (algebraMap A B a₀) = algebraMap A B₁ a₀ := fun a₀ ↦ AlgHom.commutes _ a₀
  obtain ⟨a, haP₁, ha⟩ := exists_algebraMap_mem_of_forall_not_liesOver P₁
    (Ideal.span {b, 1 - (1 : A₁) ⊗ₜ[A] e}) (fun 𝔮 h𝔮 hle hcomap ↦ by
      have h1e : (1 : B₁) - (1 : A₁) ⊗ₜ[A] e ∈ 𝔮 := hle (Ideal.subset_span (by simp))
      have hb𝔮 : b ∈ 𝔮 := hle (Ideal.subset_span (by simp))
      have he𝔮 : (1 : A₁) ⊗ₜ[A] e ∉ 𝔮 := fun h ↦ h𝔮.ne_top
        ((Ideal.eq_top_iff_one _).2 (by simpa using Ideal.add_mem _ h1e h))
      have hcontr : 𝔮.comap (Algebra.TensorProduct.includeRight (R := A) (A := A₁)
          (B := B)).toRingHom = r := by
        refine hr _ (Ideal.comap_isPrime _ _) ⟨?_⟩ he𝔮
        ext a₀
        simp only [Ideal.under, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hincl]
        rw [IsScalarTower.algebraMap_apply A A₁ B₁, ← Ideal.mem_comap, hcomap,
          ← Ideal.mem_comap, ← Ideal.under_def, ← Ideal.over_def P₁ P]
      have : 𝔮.LiesOver P₁ := ⟨hcomap.symm⟩
      exact hbr₁ (huniqB 𝔮 h𝔮 this hcontr ▸ hb𝔮))
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.1 ha

  set a' := algebraMap A₁ B₁ a with ha'
  let f := algebraMap B₁ T
  have he1 : f (1 ⊗ₜ e) = 1 := by
    have hu : IsUnit (f (1 ⊗ₜ e)) := by
      refine isUnit_of_mul_isUnit_right (x := algebraMap C₁ T ε) ?_
      rw [IsScalarTower.algebraMap_apply B₁ C₁ T, ← map_mul]
      exact IsLocalization.Away.algebraMap_isUnit η
    exact (IsIdempotentElem.iff_eq_one_of_isUnit hu).1 (by
      rw [IsIdempotentElem, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, he.eq])
  have hxb : f x * f b = f a' := by
    rw [← hxy, map_add, map_mul, map_mul, map_sub, map_one, he1, sub_self, mul_zero, add_zero]
  let Ba := Localization.Away a'
  let Ta := Localization.Away (f a')
  let φa : Ba →+* Ta := Localization.awayMap f a'
  have hsurj : Function.Surjective φa := by
    refine Localization.awayMap_surjective_iff.2 (fun t ↦ ?_)
    obtain ⟨β, hβ⟩ := hb t
    refine ⟨x * β, 1, ?_⟩
    rw [map_mul, ← hβ, Algebra.smul_def, ← mul_assoc, hxb, pow_one]

  let _ : Algebra Ba Ta := φa.toAlgebra
  have htowa : IsScalarTower B₁ Ba Ta := IsScalarTower.of_algebraMap_eq (fun z ↦ by
    change algebraMap B₁ Ta z = φa (algebraMap B₁ Ba z)
    rw [IsScalarTower.algebraMap_apply B₁ T Ta]
    exact (IsLocalization.map_eq _ _).symm)
  have : Algebra.Etale B₁ Ta := Algebra.Etale.comp B₁ T Ta
  have : Algebra.Etale Ba Ta := Algebra.Etale.of_restrictScalars B₁ Ba Ta
  have hidem : IsIdempotentElem (RingHom.ker (algebraMap Ba Ta)) :=
    (Algebra.FormallyEtale.iff_of_surjective hsurj).1 inferInstance
  have hfg : (RingHom.ker (Algebra.ofId Ba Ta).toRingHom).FG :=
    Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId Ba Ta) hsurj
  obtain ⟨j, hj, hJ⟩ := (Ideal.isIdempotentElem_iff_of_fg _ hfg).1 hidem

  obtain ⟨⟨g', s'⟩, hg'⟩ := IsLocalization.mk'_surjective (Submonoid.powers a') (1 - j)
  set h : B₁ := a' * g' * (1 ⊗ₜ e) with hh
  let Lh := Localization.Away h
  have hhu : IsUnit (algebraMap B₁ Lh h) := IsLocalization.Away.algebraMap_isUnit h
  have ha'u : IsUnit (algebraMap B₁ Lh a') := by
    refine isUnit_of_mul_isUnit_left (y := algebraMap B₁ Lh (g' * (1 ⊗ₜ e))) ?_
    rw [← map_mul, ← mul_assoc]; exact hhu
  have hg'u : IsUnit (algebraMap B₁ Lh g') := by
    refine isUnit_of_mul_isUnit_left (y := algebraMap B₁ Lh (1 ⊗ₜ e)) ?_
    refine isUnit_of_mul_isUnit_right (x := algebraMap B₁ Lh a') ?_
    rw [← map_mul, ← map_mul, ← mul_assoc]; exact hhu
  let lamA : Ba →+* Lh := IsLocalization.Away.lift a' ha'u
  have hlam : ∀ z : B₁, lamA (algebraMap B₁ Ba z) = algebraMap B₁ Lh z := fun z ↦
    IsLocalization.Away.lift_eq a' ha'u z
  have hgs : (1 - j) * algebraMap B₁ Ba s' = algebraMap B₁ Ba g' := by
    rw [← hg', IsLocalization.mk'_spec]
  have hlamj : lamA j = 0 := by
    have hjg : j * (1 - j) = 0 := by rw [mul_sub, mul_one, hj.eq, sub_self]
    have hu : IsUnit (lamA (1 - j)) := by
      refine isUnit_of_mul_isUnit_left (y := lamA (algebraMap B₁ Ba s')) ?_
      rw [← map_mul, hgs, hlam]; exact hg'u
    have := congrArg lamA hjg
    rw [map_mul, map_zero] at this
    exact (hu.mul_left_eq_zero).1 this

  have hJle : ∀ z ∈ RingHom.ker φa, lamA z = 0 := by
    intro z hz
    have hz' : z ∈ RingHom.ker (Algebra.ofId Ba Ta).toRingHom := hz
    rw [hJ, Ideal.mem_span_singleton'] at hz'
    obtain ⟨w, rfl⟩ := hz'
    rw [map_mul, hlamj, mul_zero]
  let lamQ : Ba ⧸ RingHom.ker φa →+* Lh := Ideal.Quotient.lift _ lamA hJle
  let Eq : Ba ⧸ RingHom.ker φa ≃+* Ta := RingHom.quotientKerEquivOfSurjective hsurj
  let iC : C →+* C₁ := (Algebra.TensorProduct.includeRight (R := A) (A := A₁) (B := C)).toRingHom
  let σ : C →+* Lh :=
    lamQ.comp (Eq.symm.toRingHom.comp ((algebraMap T Ta).comp ((algebraMap C₁ T).comp iC)))
  have hσ : σ.comp (algebraMap B C) = (algebraMap B₁ Lh).comp
      (Algebra.TensorProduct.includeRight (R := A) (A := A₁) (B := B)).toRingHom := by
    ext b₀
    have h1 : iC (algebraMap B C b₀) = algebraMap B₁ C₁ (1 ⊗ₜ b₀) := by
      change (1 : A₁) ⊗ₜ[A] algebraMap B C b₀ = (tensorMap A B C A₁) (1 ⊗ₜ b₀)
      simp
    have h2 : algebraMap T Ta (algebraMap C₁ T (algebraMap B₁ C₁ (1 ⊗ₜ b₀))) =
        φa (algebraMap B₁ Ba (1 ⊗ₜ b₀)) := by
      rw [← IsScalarTower.algebraMap_apply B₁ C₁ T]
      exact (IsLocalization.map_eq _ _).symm
    simp only [RingHom.comp_apply, σ, h1, h2, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      Eq, RingHom.quotientKerEquivOfSurjective_symm_apply, lamQ, Ideal.Quotient.lift_mk, hlam]
    rfl

  have hρa' : ρ a' ≠ 0 := by
    have : a' = a ⊗ₜ[A] (1 : B) := rfl
    rw [this, hρl]
    exact fun h0 ↦ haP₁ ((hχ₁x a).1 ((map_eq_zero_iff _ hι).1 h0))
  have hρa'u : IsUnit (ρ.toRingHom a') := Ne.isUnit hρa'
  let ρa : Ba →+* κr := IsLocalization.Away.lift a' hρa'u
  have hψTa : IsUnit (ψT (f a')) := by rw [hψTB]; exact hρa'u
  let ψTa : Ta →+* κr := IsLocalization.Away.lift (f a') hψTa
  have hcomp : ψTa.comp φa = ρa := by
    refine IsLocalization.ringHom_ext (Submonoid.powers a') (RingHom.ext fun z ↦ ?_)
    simp only [RingHom.comp_apply, φa, IsLocalization.Away.lift_eq, ρa, ψTa]
    rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq,
      IsLocalization.Away.lift_eq]
    exact hψTB z
  have hρaj : ρa j = 0 := by
    have hjker : j ∈ RingHom.ker φa := by
      change j ∈ RingHom.ker (Algebra.ofId Ba Ta).toRingHom
      rw [hJ]; exact Ideal.mem_span_singleton_self j
    rw [← hcomp, RingHom.comp_apply, hjker, map_zero]
  have hρg' : ρ g' ≠ 0 := by
    have := congrArg ρa hgs
    rw [map_mul, map_sub, map_one, hρaj, sub_zero, one_mul] at this
    simp only [ρa, IsLocalization.Away.lift_eq] at this
    obtain ⟨n, hn⟩ := s'.2
    change ρ g' ≠ 0
    rw [show ρ g' = ρ.toRingHom g' from rfl, ← this, ← hn, map_pow]
    exact pow_ne_zero _ hρa'
  have hρe : ρ (1 ⊗ₜ e) ≠ 0 := by
    rw [hρr, Ne, Ideal.algebraMap_residueField_eq_zero]; exact her
  have hhr₁ : h ∉ r₁ := by
    change ¬ (ρ.toRingHom h = 0)
    change ¬ (ρ h = 0)
    rw [hh, map_mul, map_mul]
    exact mul_ne_zero (mul_ne_zero hρa' hρg') hρe
  refine ⟨A₁, inferInstance, inferInstance, inferInstance, χ₁, h, σ, hσ, ?_, ?_⟩
  · rw [hh, mul_assoc, mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, he.eq,
      ← mul_assoc]
  · intro 𝔮 h𝔮 hP hr𝔮
    rw [hχ₁] at hP
    rw [huniqB 𝔮 h𝔮 ⟨hP.symm⟩ hr𝔮]
    exact hhr₁

end WeilConjectures.Etale

end
