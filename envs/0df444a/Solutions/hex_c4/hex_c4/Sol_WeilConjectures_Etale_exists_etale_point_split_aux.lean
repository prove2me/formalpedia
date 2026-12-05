-- Prove2me | solution 1 for WeilConjectures.Etale.exists_etale_point_split_aux
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:37:05.818896+00:00
-- url     : https://prove2.me/submissions/26699222-bbd4-44b0-ab60-d6dc93b4d253

import Mathlib
import Definitions.hex_6b.hex_10.Def_WeilConjectures_Etale_FinPointRad
import Definitions.hex_07.hex_b1.Def_WeilConjectures_Etale_FiniteEtaleRankOne
import Definitions.hex_a0.hex_19.Def_WeilConjectures_Etale_FiniteGeometricPoints
import Theorems.hex_6f.hex_e1.Thm_WeilConjectures_Etale_eq_of_ker_le_of_radField
import Theorems.hex_7a.hex_27.Thm_WeilConjectures_Etale_exists_etale_split_unit
import Theorems.hex_0b.hex_5f.Thm_WeilConjectures_Etale_mem_radField_iff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_etale_point_split_aux`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open TensorProduct Polynomial

namespace WeilConjectures.Etale

universe u v

section RadField

variable {R : Type*} [CommRing R] {Ω : Type v} [Field Ω]

lemma radField_mono {R' : Type*} [CommRing R'] (φ : R →+* Ω) (φ' : R' →+* Ω) (τ : R →+* R')
    (h : φ'.comp τ = φ) : radField φ ≤ radField φ' := by
  intro x hx
  rw [mem_radField_iff] at hx ⊢
  obtain ⟨n, hn⟩ := hx
  refine ⟨n, Subfield.closure_mono ?_ hn⟩
  rintro _ ⟨r, rfl⟩
  exact ⟨τ r, by rw [← h]; rfl⟩

end RadField

end WeilConjectures.Etale

end

section

open TensorProduct

namespace WeilConjectures.Etale

universe u v

section Split

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
  {Ω : Type v} [Field Ω] [Algebra A Ω]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in

/-- Splitting a finite algebra along geometric points: inductive step -/
theorem _root_.solution [IsAlgClosed Ω] {ι : Type u} [Finite ι]
    (β : ι → B →ₐ[A] Ω) (hβ : ∀ μ : B →ₐ[A] Ω, ∃ i, β i = μ) (hβinj : Function.Injective β)
    (C : ι → Type u) [∀ i, CommRing (C i)] [∀ i, Algebra B (C i)] [∀ i, Algebra A (C i)]
    [∀ i, IsScalarTower A B (C i)] [∀ i, Algebra.Etale B (C i)]
    (γ : ∀ i, C i →ₐ[A] Ω) (hγ : ∀ i b, γ i (algebraMap B (C i) b) = β i b)
    (hrad : ∀ i c, γ i c ∈ radField (algebraMap A Ω)) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A')
      (φ : A' →ₐ[A] Ω) (e : ι → A' ⊗[A] B) (σ : ∀ i, C i →+* Localization.Away (e i)),
      (∀ i, (σ i).comp (algebraMap B (C i)) = (algebraMap (A' ⊗[A] B) _).comp
        (Algebra.TensorProduct.includeRight (R := A) (A := A') (B := B)).toRingHom) ∧
      (∀ i j, i ≠ j → e i * e j = 0) ∧
      Ideal.span (Set.range e) = ⊤ ∧
      (∀ i (μ : B →ₐ[A] Ω), evPt φ μ (e i) ≠ 0 → μ = β i) ∧
      (∀ i, ∃ ε : Localization.Away (e i) →+* Ω,
        ε.comp (algebraMap _ _) = (evPt φ (β i)).toRingHom ∧ ε.comp (σ i) = (γ i).toRingHom) := by
  classical
  set P := RingHom.ker (algebraMap A Ω)
  have : P.IsPrime := RingHom.ker_isPrime _
  have hradβ : ∀ i b, β i b ∈ radField (algebraMap A Ω) := fun i b ↦ hγ i b ▸ hrad i _
  have hkerover : ∀ μ : B →ₐ[A] Ω, (RingHom.ker μ.toRingHom).comap (algebraMap A B) = P :=
    fun μ ↦ by
      ext a
      simp [P]

  have huniqβ : ∀ i (μ : B →ₐ[A] Ω), RingHom.ker (β i).toRingHom ≤ RingHom.ker μ.toRingHom →
      μ = β i := by
    intro i μ hle
    have h1 : (β i).toRingHom.comp (algebraMap A B) = algebraMap A Ω := by ext a; simp
    have h2 : μ.toRingHom.comp (algebraMap A B) = algebraMap A Ω := by ext a; simp
    have := eq_of_ker_le_of_radField (algebraMap A B) (β i).toRingHom μ.toRingHom
      (by rw [h1, h2]) hle (by rw [h1]; exact hradβ i)
    exact AlgHom.ext fun b ↦ (RingHom.congr_fun this b).symm

  have hf : ∀ q : Ideal B, ∃ f : B, ∀ (_ : q.IsPrime), q.comap (algebraMap A B) = P → f ∉ q ∧
      ∀ q' : Ideal B, q'.IsPrime → q' ≠ q → q'.comap (algebraMap A B) = P → f ∈ q' := by
    intro q
    by_cases hq : q.IsPrime ∧ q.comap (algebraMap A B) = P
    · obtain ⟨hq1, hq2⟩ := hq
      have : q.LiesOver P := ⟨hq2.symm⟩
      obtain ⟨f, hfq, hf⟩ := Ideal.exists_not_mem_forall_mem_of_ne_of_liesOver P q
      exact ⟨f, fun _ _ ↦ ⟨hfq, fun q' hq' hne hq'P ↦ by
        have : q'.LiesOver P := ⟨hq'P.symm⟩
        exact hf q' hq' hne this⟩⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hq⟩
  choose f hf using hf
  have hg : ∀ i, ∃ g : C i, g ∉ RingHom.ker (γ i).toRingHom ∧ ∀ Q' : Ideal (C i), Q'.IsPrime →
      Q' ≠ RingHom.ker (γ i).toRingHom →
      Q'.comap (algebraMap B (C i)) = RingHom.ker (β i).toRingHom → g ∈ Q' := by
    intro i
    set q := RingHom.ker (β i).toRingHom
    have : q.IsPrime := RingHom.ker_isPrime _
    set Q := RingHom.ker (γ i).toRingHom
    have : Q.IsPrime := RingHom.ker_isPrime _
    have : Q.LiesOver q := ⟨by
      ext b
      simp [Ideal.under, Q, q, hγ]⟩
    obtain ⟨g, hgQ, hg⟩ := Ideal.exists_not_mem_forall_mem_of_ne_of_liesOver q Q
    exact ⟨g, hgQ, fun Q' hQ' hne hQ'q ↦ by
      have : Q'.LiesOver q := ⟨hQ'q.symm⟩
      exact hg Q' hQ' hne this⟩
  choose g hgQ hg using hg

  let D := ∀ i, C i
  let good : Ideal B → Prop := fun q ↦
    q.IsPrime ∧ q.comap (algebraMap A B) = P ∧ ∃ i, RingHom.ker (β i).toRingHom = q
  let idx : ∀ q, good q → ι := fun q hq ↦ hq.2.2.choose
  have hidx : ∀ q (hq : good q), RingHom.ker (β (idx q hq)).toRingHom = q :=
    fun q hq ↦ hq.2.2.choose_spec
  let d : Ideal B → D := fun q ↦
    if hq : good q then Pi.single (idx q hq) (algebraMap B _ (f q) * g (idx q hq)) else 1
  have hdgood : ∀ q (hq : good q),
      d q = Pi.single (idx q hq) (algebraMap B _ (f q) * g (idx q hq)) := fun q hq ↦ dif_pos hq
  have hgen : ∀ q (hq : good q) i₀, idx q hq = i₀ →
      d q = Pi.single i₀ (algebraMap B _ (f q) * g i₀) ∧ RingHom.ker (β i₀).toRingHom = q := by
    intro q hq i₀ h
    subst h
    exact ⟨hdgood q hq, hidx q hq⟩
  let Cq : Ideal B → Type u := fun q ↦ Localization.Away (d q)
  let Qd : ∀ q, good q → Ideal D := fun q hq ↦
    (RingHom.ker (γ (idx q hq)).toRingHom).comap (Pi.evalRingHom C (idx q hq))
  let Q : ∀ q, Ideal (Cq q) := fun q ↦
    if hq : good q then (Qd q hq).map (algebraMap D (Cq q)) else ⊥
  have hgood : ∀ q : Ideal B, q.IsPrime → q.comap (algebraMap A B) = P → good q := by
    intro q _ hq
    obtain ⟨μ, hμ⟩ := exists_algHom_ker_eq (R := A) (Ω := Ω) q hq
    obtain ⟨i, hi⟩ := hβ μ
    exact ⟨‹_›, hq, i, by rw [hi, hμ]⟩
  have hdnot : ∀ q (hq : good q), d q ∉ Qd q hq := by
    intro q hq hmem
    rw [hdgood q hq] at hmem
    change (γ (idx q hq)) ((Pi.single (idx q hq) _ : D) (idx q hq)) = 0 at hmem
    rw [Pi.single_eq_same, map_mul, hγ] at hmem
    refine mul_ne_zero ?_ (hgQ _) hmem
    intro h0
    refine (hf q hq.1 hq.2.1).1 ?_
    have h1 : f q ∈ RingHom.ker (β (idx q hq)).toRingHom := h0
    rwa [hidx q hq] at h1
  have hQ : ∀ q : Ideal B, q.IsPrime → q.comap (algebraMap A B) = RingHom.ker (algebraMap A Ω) →
      (Q q).IsPrime ∧ (Q q).comap (algebraMap B (Cq q)) = q := by
    intro q hqp hqP
    have hq := hgood q hqp hqP
    have hQdp : (Qd q hq).IsPrime := by
      have : (RingHom.ker (γ (idx q hq)).toRingHom).IsPrime := RingHom.ker_isPrime _
      exact Ideal.comap_isPrime _ _
    have hdisj : Disjoint (Submonoid.powers (d q) : Set D) (Qd q hq) := by
      rw [Set.disjoint_left]
      rintro _ ⟨k, rfl⟩ hk
      exact hdnot q hq (hQdp.mem_of_pow_mem k hk)
    have hQq : Q q = (Qd q hq).map (algebraMap D (Cq q)) := dif_pos hq
    refine ⟨?_, ?_⟩
    · rw [hQq]
      exact IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (d q)) (Cq q) _ hQdp hdisj
    · have hum := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (d q)) (Cq q)
        hQdp hdisj
      rw [Ideal.under] at hum
      rw [hQq, IsScalarTower.algebraMap_eq B D (Cq q), ← Ideal.comap_comap, hum]
      conv_rhs => rw [← hidx q hq]
      ext b
      change γ (idx q hq) (algebraMap B (C (idx q hq)) b) = 0 ↔ _
      rw [hγ]
      rfl

  obtain ⟨A', _, _, _, φ, n, qs, h, σ, hqs, hσ, hdisj, hspan, hqover⟩ :=
    exists_etale_split_unit (A := A) (B := B) (Ω := Ω) Cq Q hQ

  have hsingle1 : ∀ q i₀ (x : C i₀), d q = Pi.single i₀ x →
      algebraMap D (Cq q) (Pi.single i₀ 1) = 1 := by
    intro q i₀ x hx
    have hu : IsUnit (algebraMap D (Cq q) (d q)) := IsLocalization.Away.algebraMap_isUnit _
    have h1 : (Pi.single i₀ 1 : D) * d q = d q := by
      rw [hx, ← Pi.single_mul, one_mul]
    have h2 := congrArg (algebraMap D (Cq q)) h1
    rw [map_mul] at h2
    exact (hu.mul_left_inj).1 (h2.trans (one_mul _).symm)
  let incl : ∀ q i₀ (x : C i₀), d q = Pi.single i₀ x → C i₀ →+* Cq q := fun q i₀ x hx ↦
    { toFun := fun c ↦ algebraMap D (Cq q) (Pi.single i₀ c)
      map_one' := hsingle1 q i₀ x hx
      map_mul' := fun c c' ↦ by rw [Pi.single_mul, map_mul]
      map_zero' := by simp
      map_add' := fun c c' ↦ by rw [Pi.single_add, map_add] }
  have hinclB : ∀ q i₀ (x : C i₀) (hx : d q = Pi.single i₀ x) (b : B),
      incl q i₀ x hx (algebraMap B (C i₀) b) = algebraMap B (Cq q) b := by
    intro q i₀ x hx b
    change algebraMap D (Cq q) (Pi.single i₀ (algebraMap B (C i₀) b)) = _
    have h1 : (Pi.single i₀ (algebraMap B (C i₀) b) : D) = Pi.single i₀ 1 * algebraMap B D b := by
      ext k
      show (Pi.single i₀ (algebraMap B (C i₀) b) : ∀ i, C i) k =
        ((Pi.single i₀ 1 : ∀ i, C i) * algebraMap B (∀ i, C i) b) k
      rcases eq_or_ne k i₀ with rfl | hk
      · simp only [Pi.mul_apply, Pi.single_eq_same, one_mul, Pi.algebraMap_apply]
      · simp only [Pi.mul_apply, Pi.single_eq_of_ne hk, zero_mul]
    rw [h1, map_mul, hsingle1 q i₀ x hx, one_mul, ← IsScalarTower.algebraMap_apply]

  have hP1 : ∀ (j : Fin n) (μ : B →ₐ[A] Ω) (i₀ : ι) (hx : d (qs j) =
      Pi.single i₀ (algebraMap B _ (f (qs j)) * g i₀)),
      RingHom.ker (β i₀).toRingHom = qs j → evPt φ μ (h j) ≠ 0 →
      μ = β i₀ ∧ ∀ ε : Localization.Away (h j) →+* Ω,
        ε.comp (algebraMap _ _) = (evPt φ μ).toRingHom →
        ∀ c, ε (σ j (incl (qs j) i₀ _ hx c)) = γ i₀ c := by
    intro j μ i₀ hx hker hμ
    have hu : IsUnit ((evPt φ μ).toRingHom (h j)) := Ne.isUnit hμ
    let ε₀ : Localization.Away (h j) →+* Ω := IsLocalization.Away.lift (h j) hu
    have hε₀ : ∀ y, ε₀ (algebraMap _ _ y) = evPt φ μ y := fun y ↦
      IsLocalization.Away.lift_eq (h j) hu y
    let ν : D →+* Ω := (ε₀.comp (σ j)).comp (algebraMap D (Cq (qs j)))
    have hνB : ∀ b, ν (algebraMap B D b) = μ b := by
      intro b
      have h1 := RingHom.congr_fun (hσ j) b
      simp only [RingHom.comp_apply] at h1
      change ε₀ (σ j (algebraMap D _ (algebraMap B D b))) = μ b
      rw [← IsScalarTower.algebraMap_apply B D (Cq (qs j)), h1, hε₀]
      change evPt φ μ ((1 : A') ⊗ₜ b) = μ b
      simp
    have hνd : ν (d (qs j)) ≠ 0 := by
      have : IsUnit (algebraMap D (Cq (qs j)) (d (qs j))) :=
        IsLocalization.Away.algebraMap_isUnit _
      exact (this.map (ε₀.comp (σ j))).ne_zero
    rw [hx] at hνd
    obtain ⟨ν', hν'⟩ := exists_factor_pi ν i₀ _ hνd
    have hν'B : ∀ b, ν' (algebraMap B (C i₀) b) = μ b := by
      intro b
      rw [← hνB, hν']
      rfl
    have hsplit : ν (Pi.single i₀ (algebraMap B _ (f (qs j)) * g i₀)) =
        μ (f (qs j)) * ν' (g i₀) := by
      rw [hν', Pi.single_eq_same, map_mul, hν'B]
    rw [hsplit] at hνd
    have hfμ : μ (f (qs j)) ≠ 0 := left_ne_zero_of_mul hνd
    have hgν : ν' (g i₀) ≠ 0 := right_ne_zero_of_mul hνd
    have hkerμ : RingHom.ker μ.toRingHom = qs j := by
      by_contra hne
      exact hfμ ((hf (qs j) (hqs j) (hqover j)).2 _ (RingHom.ker_isPrime _) hne (hkerover μ))
    have hμβ : μ = β i₀ := huniqβ i₀ μ (by rw [hker, hkerμ])
    refine ⟨hμβ, fun ε hε c ↦ ?_⟩
    have hεε₀ : ε = ε₀ := IsLocalization.ringHom_ext (Submonoid.powers (h j))
      (by rw [hε]; exact RingHom.ext fun y ↦ (hε₀ y).symm)

    have hker' : RingHom.ker ν' = RingHom.ker (γ i₀).toRingHom := by
      by_contra hne
      refine hgν (hg i₀ _ (RingHom.ker_isPrime _) hne ?_)
      ext b
      simp [hν'B, hμβ]
    have hγB : (γ i₀).toRingHom.comp (algebraMap B (C i₀)) = (β i₀).toRingHom := by
      ext b
      simp [hγ]
    have hνγ : (γ i₀).toRingHom = ν' := eq_of_ker_le_of_radField (algebraMap B (C i₀)) _ ν'
      (by
        rw [hγB]
        ext b
        simp [hν'B, hμβ])
      hker'.ge (by
        intro c
        rw [hγB]
        exact radField_mono (algebraMap A Ω) _ (algebraMap A B) (by ext a; simp)
          (hrad i₀ c))
    rw [hεε₀]
    change ν (Pi.single i₀ c) = γ i₀ c
    rw [hν', Pi.single_eq_same, ← hνγ]
    rfl

  have hex : ∀ i, ∃ j, evPt φ (β i) (h j) ≠ 0 := by
    intro i
    by_contra hc
    push Not at hc
    have hle : Ideal.span (Set.range h) ≤ RingHom.ker (evPt φ (β i)).toRingHom :=
      Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hc j)
    rw [hspan, top_le_iff] at hle
    have h1 : (1 : A' ⊗[A] B) ∈ RingHom.ker (evPt φ (β i)).toRingHom := by
      rw [hle]
      trivial
    simp at h1
  choose ip hip using hex
  have hdata : ∀ i, ∃ hx : d (qs (ip i)) =
      Pi.single i (algebraMap B _ (f (qs (ip i))) * g i),
      RingHom.ker (β i).toRingHom = qs (ip i) := by
    intro i
    have hq := hgood (qs (ip i)) (hqs (ip i)) (hqover (ip i))
    obtain ⟨hx, hk⟩ := hgen _ hq _ rfl
    have := (hP1 (ip i) (β i) _ hx hk (hip i)).1
    obtain ⟨hx', hk'⟩ := hgen _ hq i (hβinj this.symm)
    exact ⟨hx', hk'⟩
  choose hxs hkers using hdata
  have hipinj : Function.Injective ip := by
    intro i i' hii'
    have h1 := (hP1 (ip i) (β i') i (hxs i) (hkers i) (by rw [hii']; exact hip i')).1
    exact (hβinj h1).symm

  let _ : Algebra A' Ω := φ.toRingHom.toAlgebra
  have : IsScalarTower A A' Ω := IsScalarTower.of_algebraMap_eq (fun a ↦ (φ.commutes a).symm)
  set P' := RingHom.ker (algebraMap A' Ω)
  have : P'.IsPrime := RingHom.ker_isPrime _
  have hevPt : ∀ μ₀ : A' ⊗[A] B →ₐ[A'] Ω,
      evPt φ ((μ₀.restrictScalars A).comp Algebra.TensorProduct.includeRight) = μ₀.restrictScalars A := by
    intro μ₀
    apply Algebra.TensorProduct.ext'
    intro a b
    rw [evPt_tmul]
    simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
      Algebra.TensorProduct.includeRight_apply]
    rw [show a ⊗ₜ[A] b = a • ((1 : A') ⊗ₜ[A] b) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, Algebra.smul_def]
    rfl
  obtain ⟨a, haP', ha⟩ := exists_algebraMap_mem_of_forall_not_liesOver P'
    (Ideal.span (Set.range (fun i ↦ h (ip i)))) (fun 𝔮 h𝔮 hle hco ↦ by
      obtain ⟨μ₀, hμ₀⟩ := exists_algHom_ker_eq (R := A') (Ω := Ω) 𝔮 hco
      obtain ⟨i, hi⟩ := hβ ((μ₀.restrictScalars A).comp Algebra.TensorProduct.includeRight)
      have h1 := hip i
      rw [hi, hevPt] at h1
      exact h1 (show h (ip i) ∈ RingHom.ker μ₀.toRingHom by
        rw [hμ₀]
        exact hle (Ideal.subset_span ⟨i, rfl⟩)))

  let A'' := Localization.Away a
  have : Algebra.Etale A A'' := Algebra.Etale.comp A A' A''
  have hau : IsUnit (φ.toRingHom a) := Ne.isUnit haP'
  let φ'' : A'' →ₐ[A] Ω :=
    { IsLocalization.Away.lift a hau with
      commutes' := fun x ↦ by
        change IsLocalization.Away.lift a hau (algebraMap A' A'' (algebraMap A A' x)) = _
        rw [IsLocalization.Away.lift_eq]
        exact φ.commutes x }
  have hφ'' : ∀ y : A', φ'' (algebraMap A' A'' y) = φ y := fun y ↦
    IsLocalization.Away.lift_eq a hau y
  let m : A' ⊗[A] B →ₐ[A] A'' ⊗[A] B :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A A' A'') (AlgHom.id A B)
  have hm : ∀ μ : B →ₐ[A] Ω, ∀ y, evPt φ'' μ (m y) = evPt φ μ y := by
    intro μ y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
    | tmul x b =>
      simp only [m, Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.id_apply,
        evPt_tmul, hφ'']
  let e : ι → A'' ⊗[A] B := fun i ↦ m (h (ip i))
  let σ'' : ∀ i, C i →+* Localization.Away (e i) := fun i ↦
    (Localization.awayMap m.toRingHom (h (ip i))).comp ((σ (ip i)).comp (incl _ i _ (hxs i)))
  refine ⟨A'', inferInstance, inferInstance, inferInstance, φ'', e, σ'', ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine RingHom.ext fun b ↦ ?_
    have h1 := RingHom.congr_fun (hσ (ip i)) b
    simp only [RingHom.comp_apply] at h1
    change Localization.awayMap m.toRingHom (h (ip i))
      (σ (ip i) (incl _ i _ (hxs i) (algebraMap B (C i) b))) = _
    rw [hinclB _ i _ (hxs i) b, h1, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
    change algebraMap _ _ (m ((1 : A') ⊗ₜ b)) = _
    simp [m]
    rfl
  · intro i j hij
    change m (h (ip i)) * m (h (ip j)) = 0
    rw [← map_mul, hdisj _ _ (hipinj.ne hij), map_zero]
  · have hmem := Ideal.mem_map_of_mem m.toRingHom ha
    rw [Ideal.map_span, ← Set.range_comp] at hmem
    have hma : m.toRingHom (algebraMap A' (A' ⊗[A] B) a) =
        algebraMap A'' (A'' ⊗[A] B) (algebraMap A' A'' a) := by
      simp [m, Algebra.TensorProduct.algebraMap_apply]
    rw [hma] at hmem
    refine Ideal.eq_top_of_isUnit_mem _ hmem ?_
    exact (IsLocalization.Away.algebraMap_isUnit a).map _
  · intro i μ hμ
    change evPt φ'' μ (m (h (ip i))) ≠ 0 at hμ
    rw [hm] at hμ
    exact (hP1 (ip i) μ i (hxs i) (hkers i) hμ).1
  · intro i
    have hne : evPt φ'' (β i) (e i) ≠ 0 := by
      change evPt φ'' (β i) (m (h (ip i))) ≠ 0
      rw [hm]
      exact hip i
    have hu : IsUnit ((evPt φ'' (β i)).toRingHom (e i)) := Ne.isUnit hne
    let ε : Localization.Away (e i) →+* Ω := IsLocalization.Away.lift (e i) hu
    have hε : ∀ y, ε (algebraMap _ _ y) = evPt φ'' (β i) y := fun y ↦
      IsLocalization.Away.lift_eq (e i) hu y
    refine ⟨ε, RingHom.ext hε, RingHom.ext fun c ↦ ?_⟩
    let ε' : Localization.Away (h (ip i)) →+* Ω :=
      ε.comp (Localization.awayMap m.toRingHom (h (ip i)))
    have hε' : ε'.comp (algebraMap _ _) = (evPt φ (β i)).toRingHom := by
      refine RingHom.ext fun y ↦ ?_
      change ε (Localization.awayMap m.toRingHom (h (ip i)) (algebraMap _ _ y)) = _
      rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
      change ε (algebraMap _ _ (m y)) = _
      rw [hε, hm]
      rfl
    exact (hP1 (ip i) (β i) i (hxs i) (hkers i) (hip i)).2 ε' hε' c

end Split

end WeilConjectures.Etale

end
