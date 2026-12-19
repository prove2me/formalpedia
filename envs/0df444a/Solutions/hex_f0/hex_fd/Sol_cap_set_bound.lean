-- Prove2me | solution 1 for cap_set_bound
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T12:43:19.221947+00:00
-- url     : https://prove2.me/submissions/2a381ba7-d901-4d24-9bd7-d1d760cf51ba

import Mathlib
set_option autoImplicit false
open Finset

namespace CapSet

lemma exists_supp {K X : Type*} [Field K] [DecidableEq K] [Fintype X] [DecidableEq X] (W : Submodule K (X → K)) :
    ∃ u ∈ W, Module.finrank K W ≤ (Finset.univ.filter (fun x => u x ≠ 0)).card := by
  classical
  let ρ : ∀ S : Finset X, W →ₗ[K] (S → K) := fun S =>
    LinearMap.pi (fun s : S => (LinearMap.proj (s : X)).comp W.subtype)
  have hρ : ∀ S w s, ρ S w s = (w : X → K) s := fun S w s => rfl
  have hex : ∃ m, ∃ S : Finset X, S.card = m ∧ Function.Injective (ρ S) := by
    refine ⟨_, Finset.univ, rfl, fun w1 w2 h => ?_⟩
    apply Subtype.ext; funext x
    have := congrFun h ⟨x, Finset.mem_univ x⟩
    simpa [hρ] using this
  obtain ⟨S, hc, hS⟩ := Nat.find_spec hex
  have hmin : ∀ S' : Finset X, Function.Injective (ρ S') → S.card ≤ S'.card := by
    intro S' hS'
    rw [hc]; exact Nat.find_min' hex ⟨S', rfl, hS'⟩
  have hfin : Module.finrank K W ≤ S.card := by
    have := LinearMap.finrank_le_finrank_of_injective hS
    simpa using this
  have hv : ∀ x ∈ S, ∃ v ∈ W, v x ≠ 0 ∧ ∀ y ∈ S, y ≠ x → v y = 0 := by
    intro x hx
    have hlt : (S.erase x).card < S.card := Finset.card_erase_lt_of_mem hx
    have hni : ¬ Function.Injective (ρ (S.erase x)) := fun h => absurd (hmin _ h) (not_le.mpr hlt)
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨w1, w2, h12, hne⟩ := hni
    have hz : ∀ y ∈ S, y ≠ x → (w1 : X → K) y = (w2 : X → K) y := by
      intro y hy hyx
      have := congrFun h12 ⟨y, Finset.mem_erase.mpr ⟨hyx, hy⟩⟩
      simpa [hρ] using this
    refine ⟨(w1 : X → K) - w2, W.sub_mem w1.2 w2.2, ?_, ?_⟩
    · intro h0
      apply hne
      apply hS
      funext s
      by_cases hsx : (s : X) = x
      · have : (w1 : X → K) x = (w2 : X → K) x := by
          simpa [sub_eq_zero] using h0
        simp only [hρ]; rw [hsx]; exact this
      · simp only [hρ]; exact hz s s.2 hsx
    · intro y hy hyx
      simp [hz y hy hyx]
  choose! v hvW hvx hvy using hv
  refine ⟨∑ x ∈ S, v x, W.sum_mem (fun x hx => hvW x hx), ?_⟩
  have hsub : S ⊆ Finset.univ.filter (fun x => (∑ x ∈ S, v x) x ≠ 0) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.sum_apply, Finset.sum_eq_single x]
    · exact hvx x hx
    · intro y hy hyx
      exact hvy y hy x hx (Ne.symm hyx)
    · intro h; exact absurd hx h
  exact hfin.trans (Finset.card_le_card hsub)

theorem diag_slice {K X I J L : Type*} [Field K] [DecidableEq K] [Fintype X] [DecidableEq X]
    [Fintype I] [Fintype J] [Fintype L]
    (f : I → X → K) (g : I → X → X → K) (h : J → X → K) (p : J → X → X → K)
    (q : L → X → K) (r : L → X → X → K)
    (hF : ∀ x y z, (∑ i, f i x * g i y z) + (∑ j, h j y * p j x z) + (∑ l, q l z * r l x y)
        = if x = y ∧ y = z then 1 else 0) :
    Fintype.card X ≤ Fintype.card I + Fintype.card J + Fintype.card L := by
  classical
  let Φ : (X → K) →ₗ[K] (I → K) :=
    LinearMap.pi (fun i => ∑ x : X, (f i x) • (LinearMap.proj x : (X → K) →ₗ[K] K))
  have hΦ : ∀ u i, Φ u i = ∑ x, f i x * u x := by
    intro u i; simp [Φ, LinearMap.sum_apply]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have h1 : Module.finrank K (LinearMap.range Φ) ≤ Fintype.card I := by
    have := Submodule.finrank_le (LinearMap.range Φ)
    simpa using this
  have hX : Module.finrank K (X → K) = Fintype.card X := by simp
  obtain ⟨u, hu, hsupp⟩ := exists_supp (LinearMap.ker Φ)
  have hu' : ∀ i, ∑ x, f i x * u x = 0 := by
    intro i
    have := congrFun (LinearMap.mem_ker.mp hu) i
    rw [hΦ] at this; simpa using this
  set P : J → X → K := fun j z => ∑ x, u x * p j x z with hP
  set R : L → X → K := fun l y => ∑ x, u x * r l x y with hR
  have key : ∀ y z, u y * (if y = z then 1 else 0)
      = (∑ j, h j y * P j z) + ∑ l, q l z * R l y := by
    intro y z
    have e0 : ∑ x, u x * (if x = y ∧ y = z then (1 : K) else 0) = u y * (if y = z then 1 else 0) := by
      by_cases hyz : y = z
      · simp [hyz]
      · simp [hyz]
    have e1 : ∑ x, u x * (∑ i, f i x * g i y z) = ∑ i, (∑ x, f i x * u x) * g i y z := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intros; apply Finset.sum_congr rfl; intros; ring
    have e2 : ∑ x, u x * (∑ j, h j y * p j x z) = ∑ j, h j y * P j z := by
      simp only [hP, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intros; apply Finset.sum_congr rfl; intros; ring
    have e3 : ∑ x, u x * (∑ l, q l z * r l x y) = ∑ l, q l z * R l y := by
      simp only [hR, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intros; apply Finset.sum_congr rfl; intros; ring
    have := Finset.sum_congr (rfl : (Finset.univ : Finset X) = Finset.univ)
      (fun x _ => congrArg (fun t => u x * t) (hF x y z))
    simp only [mul_add, Finset.sum_add_distrib] at this
    rw [e1, e2, e3] at this
    simp only [hu', zero_mul, Finset.sum_const_zero, zero_add] at this
    rw [← e0, ← this]
  let S := Finset.univ.filter (fun x => u x ≠ 0)
  let e : S → (X → K) := fun z => Pi.basisFun K X z.1
  have hli : LinearIndependent K e :=
    (Pi.basisFun K X).linearIndependent.comp (fun z : S => z.1) Subtype.val_injective
  let RL : J ⊕ L → (X → K) := Sum.elim (fun j => h j) (fun l => R l)
  let w : Finset (X → K) := Finset.univ.image RL
  have hspan : Set.range e ≤ (Submodule.span K (w : Set (X → K)) : Set (X → K)) := by
    rintro _ ⟨z, rfl⟩
    have hz : u z.1 ≠ 0 := (Finset.mem_filter.mp z.2).2
    have : e z = (u z.1)⁻¹ • ((∑ j, P j z.1 • h j) + ∑ l, q l z.1 • R l) := by
      funext y
      have k := key y z.1
      simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul]
      simp only [e, Pi.basisFun_apply, Pi.single_apply]
      by_cases hy : y = z.1
      · subst hy
        simp only [if_true, mul_one] at k ⊢
        have hk : u z.1 = (∑ j, P j z.1 * h j z.1) + ∑ l, q l z.1 * R l z.1 := by
          rw [k]; congr 1; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
        rw [← hk]; field_simp
      · simp only [hy, if_false, mul_zero] at k ⊢
        have : (∑ j, P j z.1 * h j y) + ∑ l, q l z.1 * R l y = 0 := by
          rw [k]; congr 1; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
        rw [this]; simp
    rw [this]
    apply Submodule.smul_mem
    apply Submodule.add_mem
    · apply Submodule.sum_mem; intro j _
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [w, RL]))
    · apply Submodule.sum_mem; intro l _
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [w, RL]))
  have hle := linearIndependent_le_span' e hli (w : Set (X → K)) hspan
  have hle' : S.card ≤ w.card := by
    simpa [Cardinal.mk_fintype] using hle
  have hw : w.card ≤ Fintype.card J + Fintype.card L := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (J ⊕ L))) (f := RL)
    simpa using this
  have hker : Module.finrank K (LinearMap.ker Φ) ≤ Fintype.card J + Fintype.card L :=
    hsupp.trans (hle'.trans hw)
  omega

section P2
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def T3 : Finset (Fin 3 × Fin 3 × Fin 3) :=
  Finset.univ.filter (fun t => (t.1 : ℕ) + t.2.1 + t.2.2 ≤ 2)

def cf (t : Fin 3 × Fin 3 × Fin 3) : ZMod 3 :=
  if (t.1 : ℕ) + t.2.1 + t.2.2 = 0 then 1
  else if (t.1 : ℕ) + t.2.1 + t.2.2 = 1 then 0
  else if (t.1 : ℕ) = 2 ∨ (t.2.1 : ℕ) = 2 ∨ (t.2.2 : ℕ) = 2 then -1 else 1

def mono (a : ι → Fin 3) (x : ι → ZMod 3) : ZMod 3 := ∏ i, x i ^ (a i : ℕ)

lemma var_identity : ∀ x y z : ZMod 3, (if x + y + z = 0 then (1 : ZMod 3) else 0)
    = ∑ t ∈ T3, cf t * x ^ (t.1 : ℕ) * y ^ (t.2.1 : ℕ) * z ^ (t.2.2 : ℕ) := by
  decide

lemma tensor_expand (x y z : ι → ZMod 3) :
    ∑ τ ∈ Fintype.piFinset (fun _ : ι => T3),
      (∏ i, cf (τ i)) * mono (fun i => (τ i).1) x * mono (fun i => (τ i).2.1) y
        * mono (fun i => (τ i).2.2) z
      = if x + y + z = 0 then 1 else 0 := by
  have h1 : (if x + y + z = 0 then (1 : ZMod 3) else 0)
      = ∏ i, (if x i + y i + z i = 0 then (1 : ZMod 3) else 0) := by
    rw [Finset.prod_boole]
    congr 1
    apply propext
    constructor
    · intro h i _; have := congrFun h i; simpa using this
    · intro h; funext i; simpa using h i (Finset.mem_univ i)
  rw [h1]
  simp only [var_identity]
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro τ _
  simp only [mono, Finset.prod_mul_distrib]

lemma group_sum {Θ Λ : Type*} [DecidableEq Λ] (θs : Finset Θ) (α : Θ → Λ) (S : Finset Λ)
    (P : Θ → Prop) [DecidablePred P] (hP : ∀ τ ∈ θs, P τ → α τ ∈ S)
    (φ : Λ → ZMod 3) (ψ : Θ → ZMod 3) :
    ∑ τ ∈ θs, (if P τ then φ (α τ) * ψ τ else 0)
      = ∑ s ∈ S, φ s * ∑ τ ∈ θs, (if P τ ∧ α τ = s then ψ τ else 0) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ hτ
  by_cases h : P τ
  · rw [if_pos h, Finset.sum_eq_single (α τ)]
    · simp [h]
    · intro s _ hs; simp [h, Ne.symm hs]
    · intro hn; exact absurd (hP τ hτ h) hn
  · simp [h]

theorem cap_le (A : Finset (ι → ZMod 3))
    (hcap : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y) :
    A.card ≤ 3 * (Finset.univ.filter
      (fun α : ι → Fin 3 => ∑ i, (α i : ℕ) ≤ 2 * Fintype.card ι / 3)).card := by
  classical
  set d := 2 * Fintype.card ι / 3 with hd
  set S := Finset.univ.filter (fun α : ι → Fin 3 => ∑ i, (α i : ℕ) ≤ d) with hS
  set Θ := Fintype.piFinset (fun _ : ι => T3) with hΘ
  let aa : (ι → Fin 3 × Fin 3 × Fin 3) → ι → Fin 3 := fun τ i => (τ i).1
  let bb : (ι → Fin 3 × Fin 3 × Fin 3) → ι → Fin 3 := fun τ i => (τ i).2.1
  let cc : (ι → Fin 3 × Fin 3 × Fin 3) → ι → Fin 3 := fun τ i => (τ i).2.2
  let sa : (ι → Fin 3 × Fin 3 × Fin 3) → ℕ := fun τ => ∑ i, ((aa τ i : Fin 3) : ℕ)
  let sb : (ι → Fin 3 × Fin 3 × Fin 3) → ℕ := fun τ => ∑ i, ((bb τ i : Fin 3) : ℕ)
  let sc : (ι → Fin 3 × Fin 3 × Fin 3) → ℕ := fun τ => ∑ i, ((cc τ i : Fin 3) : ℕ)
  have hdeg : ∀ τ ∈ Θ, sa τ + sb τ + sc τ ≤ 2 * Fintype.card ι := by
    intro τ hτ
    have : ∀ i ∈ (Finset.univ : Finset ι), ((aa τ i : Fin 3) : ℕ) + (bb τ i : Fin 3) + (cc τ i : Fin 3) ≤ 2 := by
      intro i _
      have := (Fintype.mem_piFinset.mp hτ) i
      simpa [T3, aa, bb, cc] using this
    have h2 := Finset.sum_le_sum this
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
    have h3 : sa τ + sb τ + sc τ ≤ Fintype.card ι * 2 := h2
    omega
  let C : (ι → Fin 3 × Fin 3 × Fin 3) → ZMod 3 := fun τ => ∏ i, cf (τ i)
  let c1 : (ι → Fin 3 × Fin 3 × Fin 3) → Prop := fun τ => sa τ ≤ d
  let c2 : (ι → Fin 3 × Fin 3 × Fin 3) → Prop := fun τ => ¬ sa τ ≤ d ∧ sb τ ≤ d
  let c3 : (ι → Fin 3 × Fin 3 × Fin 3) → Prop := fun τ => ¬ sa τ ≤ d ∧ ¬ sb τ ≤ d
  have hc3 : ∀ τ ∈ Θ, c3 τ → sc τ ≤ d := by
    intro τ hτ h
    have := hdeg τ hτ
    have h' := h.1; have h'' := h.2
    simp only [hd] at *
    omega
  have hmemS : ∀ (u : ι → Fin 3), ∑ i, (u i : ℕ) ≤ d → u ∈ S := by
    intro u hu; simp [hS, hu]
  let X := ↥A
  -- the data
  let f : S → A → ZMod 3 := fun α x => mono α.1 x.1
  let g : S → A → A → ZMod 3 := fun α y z =>
    ∑ τ ∈ Θ, if c1 τ ∧ aa τ = α.1 then C τ * mono (bb τ) y.1 * mono (cc τ) z.1 else 0
  let h : S → A → ZMod 3 := fun β y => mono β.1 y.1
  let p : S → A → A → ZMod 3 := fun β x z =>
    ∑ τ ∈ Θ, if c2 τ ∧ bb τ = β.1 then C τ * mono (aa τ) x.1 * mono (cc τ) z.1 else 0
  let q : S → A → ZMod 3 := fun γ z => mono γ.1 z.1
  let r : S → A → A → ZMod 3 := fun γ x y =>
    ∑ τ ∈ Θ, if c3 τ ∧ cc τ = γ.1 then C τ * mono (aa τ) x.1 * mono (bb τ) y.1 else 0
  have hF : ∀ x y z : A, (∑ i, f i x * g i y z) + (∑ j, h j y * p j x z)
      + (∑ l, q l z * r l x y) = if x = y ∧ y = z then 1 else 0 := by
    intro x y z
    have e1 : ∑ i : S, f i x * g i y z
        = ∑ τ ∈ Θ, if c1 τ then mono (aa τ) x.1 * (C τ * mono (bb τ) y.1 * mono (cc τ) z.1) else 0 := by
      rw [Finset.sum_coe_sort S (fun α => mono α x.1 * ∑ τ ∈ Θ,
        if c1 τ ∧ aa τ = α then C τ * mono (bb τ) y.1 * mono (cc τ) z.1 else 0)]
      rw [group_sum Θ aa S c1 (fun τ _ hτ => hmemS _ hτ) (fun α => mono α x.1)
        (fun τ => C τ * mono (bb τ) y.1 * mono (cc τ) z.1)]
    have e2 : ∑ j : S, h j y * p j x z
        = ∑ τ ∈ Θ, if c2 τ then mono (bb τ) y.1 * (C τ * mono (aa τ) x.1 * mono (cc τ) z.1) else 0 := by
      rw [Finset.sum_coe_sort S (fun β => mono β y.1 * ∑ τ ∈ Θ,
        if c2 τ ∧ bb τ = β then C τ * mono (aa τ) x.1 * mono (cc τ) z.1 else 0)]
      rw [group_sum Θ bb S c2 (fun τ _ hτ => hmemS _ hτ.2) (fun β => mono β y.1)
        (fun τ => C τ * mono (aa τ) x.1 * mono (cc τ) z.1)]
    have e3 : ∑ l : S, q l z * r l x y
        = ∑ τ ∈ Θ, if c3 τ then mono (cc τ) z.1 * (C τ * mono (aa τ) x.1 * mono (bb τ) y.1) else 0 := by
      rw [Finset.sum_coe_sort S (fun γ => mono γ z.1 * ∑ τ ∈ Θ,
        if c3 τ ∧ cc τ = γ then C τ * mono (aa τ) x.1 * mono (bb τ) y.1 else 0)]
      rw [group_sum Θ cc S c3 (fun τ hτ' hτ => hmemS _ (hc3 τ hτ' hτ)) (fun γ => mono γ z.1)
        (fun τ => C τ * mono (aa τ) x.1 * mono (bb τ) y.1)]
    rw [e1, e2, e3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have e4 := tensor_expand x.1 y.1 z.1
    have e5 : (∑ τ ∈ Θ, ((if c1 τ then mono (aa τ) x.1 * (C τ * mono (bb τ) y.1 * mono (cc τ) z.1) else 0)
        + (if c2 τ then mono (bb τ) y.1 * (C τ * mono (aa τ) x.1 * mono (cc τ) z.1) else 0)
        + (if c3 τ then mono (cc τ) z.1 * (C τ * mono (aa τ) x.1 * mono (bb τ) y.1) else 0)))
        = ∑ τ ∈ Θ, C τ * mono (aa τ) x.1 * mono (bb τ) y.1 * mono (cc τ) z.1 := by
      apply Finset.sum_congr rfl
      intro τ _
      by_cases h1 : c1 τ
      · have n2 : ¬ c2 τ := fun h => h.1 h1
        have n3 : ¬ c3 τ := fun h => h.1 h1
        simp only [if_pos h1, if_neg n2, if_neg n3]; ring
      · by_cases h2 : c2 τ
        · have n3 : ¬ c3 τ := fun h => h.2 h2.2
          simp only [if_neg h1, if_pos h2, if_neg n3]; ring
        · have h3 : c3 τ := ⟨h1, fun h => h2 ⟨h1, h⟩⟩
          simp only [if_neg h1, if_neg h2, if_pos h3]; ring
    rw [e5]
    have e6 : (∑ τ ∈ Θ, C τ * mono (aa τ) x.1 * mono (bb τ) y.1 * mono (cc τ) z.1)
        = if x.1 + y.1 + z.1 = 0 then 1 else 0 := e4
    rw [e6]
    have hxyz : x.1 + y.1 + z.1 = 0 ↔ (x = y ∧ y = z) := by
      constructor
      · intro hs
        have h1 := hcap x.1 x.2 y.1 y.2 z.1 z.2 hs
        have h2 := hcap y.1 y.2 z.1 z.2 x.1 x.2 (by rw [← hs]; abel)
        exact ⟨Subtype.ext h1, Subtype.ext h2⟩
      · rintro ⟨rfl, rfl⟩
        have : ∀ w : ι → ZMod 3, w + w + w = 0 := by
          intro w; funext i; simp only [Pi.add_apply, Pi.zero_apply]; revert i; generalize w = w; intro i
          generalize w i = t; revert t; decide
        exact this _
    simp only [hxyz]
  have := diag_slice f g h p q r hF
  simp only [Fintype.card_coe] at this
  omega



lemma count_bound (d : ℕ) (hd : 3 * d ≤ 2 * Fintype.card ι) :
    (((Finset.univ.filter (fun α : ι → Fin 3 => ∑ i, (α i : ℕ) ≤ d)).card : ℝ)) ^ 3
      ≤ (117649 / 5625 : ℝ) ^ Fintype.card ι := by
  set t : ℝ := 3 / 5 with ht
  have ht0 : 0 ≤ t := by norm_num [ht]
  have ht1 : t ≤ 1 := by norm_num [ht]
  set N := (Finset.univ.filter (fun α : ι → Fin 3 => ∑ i, (α i : ℕ) ≤ d)).card with hN
  have h1 : (N : ℝ) * t ^ d ≤ (49 / 25 : ℝ) ^ Fintype.card ι := by
    have hsum : ∑ α : ι → Fin 3, ∏ i, t ^ (α i : ℕ) = (49 / 25 : ℝ) ^ Fintype.card ι := by
      have := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset (Fin 3)))
        (fun _ j => t ^ (j : ℕ))
      rw [Fintype.piFinset_univ] at this
      rw [← this]
      simp only [Fin.sum_univ_three, Finset.prod_const, Finset.card_univ]
      norm_num [ht]
    calc (N : ℝ) * t ^ d
        = ∑ α ∈ Finset.univ.filter (fun α : ι → Fin 3 => ∑ i, (α i : ℕ) ≤ d), t ^ d := by
          simp [hN]
      _ ≤ ∑ α ∈ Finset.univ.filter (fun α : ι → Fin 3 => ∑ i, (α i : ℕ) ≤ d), ∏ i, t ^ (α i : ℕ) := by
          apply Finset.sum_le_sum
          intro α hα
          rw [Finset.prod_pow_eq_pow_sum]
          exact pow_le_pow_of_le_one ht0 ht1 (Finset.mem_filter.mp hα).2
      _ ≤ ∑ α : ι → Fin 3, ∏ i, t ^ (α i : ℕ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro α _ _; positivity
      _ = _ := hsum
  have h2 : (N : ℝ) ^ 3 * t ^ (3 * d) ≤ ((49 / 25 : ℝ) ^ 3) ^ Fintype.card ι := by
    have := pow_le_pow_left₀ (by positivity) h1 3
    calc (N : ℝ) ^ 3 * t ^ (3 * d) = ((N : ℝ) * t ^ d) ^ 3 := by ring
      _ ≤ ((49 / 25 : ℝ) ^ Fintype.card ι) ^ 3 := this
      _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm]
  have h3 : t ^ (2 * Fintype.card ι) ≤ t ^ (3 * d) := pow_le_pow_of_le_one ht0 ht1 hd
  have h4 : (N : ℝ) ^ 3 * (t ^ 2) ^ Fintype.card ι ≤ ((49 / 25 : ℝ) ^ 3) ^ Fintype.card ι := by
    have e : (t ^ 2) ^ Fintype.card ι = t ^ (2 * Fintype.card ι) := by ring
    rw [e]
    exact le_trans (mul_le_mul_of_nonneg_left h3 (by positivity)) h2
  have h5 : (N : ℝ) ^ 3 = (N : ℝ) ^ 3 * (t ^ 2) ^ Fintype.card ι * ((25 / 9 : ℝ) ^ Fintype.card ι) := by
    rw [mul_assoc, ← mul_pow]; norm_num [ht]
  rw [h5]
  calc (N : ℝ) ^ 3 * (t ^ 2) ^ Fintype.card ι * ((25 / 9 : ℝ) ^ Fintype.card ι)
      ≤ ((49 / 25 : ℝ) ^ 3) ^ Fintype.card ι * ((25 / 9 : ℝ) ^ Fintype.card ι) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num


theorem power_bound (k q : ℕ) (A : Finset (Fin k → ZMod 3))
    (hcap : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y) :
    ((A.card : ℝ)) ^ (3 * q) ≤ 27 * (117649 / 5625 : ℝ) ^ (q * k) := by
  classical
  let e : (Fin q → Fin k → ZMod 3) → (Fin q × Fin k → ZMod 3) := fun w p => w p.1 p.2
  have he : Function.Injective e := by
    intro w1 w2 h
    funext j i
    exact congrFun h (j, i)
  let B : Finset (Fin q × Fin k → ZMod 3) := (Fintype.piFinset (fun _ : Fin q => A)).image e
  have hBcard : B.card = A.card ^ q := by
    simp only [B]
    rw [Finset.card_image_of_injective _ he, Fintype.card_piFinset]
    simp
  have hBcap : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x + y + z = 0 → x = y := by
    intro x hx y hy z hz hs
    obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w2, hw2, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w3, hw3, rfl⟩ := Finset.mem_image.mp hz
    have h1 := Fintype.mem_piFinset.mp hw1
    have h2 := Fintype.mem_piFinset.mp hw2
    have h3 := Fintype.mem_piFinset.mp hw3
    congr 1
    funext j
    apply hcap _ (h1 j) _ (h2 j) _ (h3 j)
    funext i
    exact congrFun hs (j, i)
  have hc := cap_le B hBcap
  rw [hBcard] at hc
  have hcard : Fintype.card (Fin q × Fin k) = q * k := by simp
  rw [hcard] at hc
  have hcb := count_bound (ι := Fin q × Fin k) (2 * (q * k) / 3) (by rw [hcard]; omega)
  rw [hcard] at hcb
  set N := (Finset.univ.filter (fun α : Fin q × Fin k → Fin 3 => ∑ i, (α i : ℕ) ≤ 2 * (q * k) / 3)).card
  have hc' : ((A.card : ℝ)) ^ q ≤ 3 * (N : ℝ) := by exact_mod_cast hc
  have h0 : (0 : ℝ) ≤ (A.card : ℝ) ^ q := by positivity
  calc ((A.card : ℝ)) ^ (3 * q) = (((A.card : ℝ)) ^ q) ^ 3 := by ring
    _ ≤ (3 * (N : ℝ)) ^ 3 := pow_le_pow_left₀ h0 hc' 3
    _ = 27 * (N : ℝ) ^ 3 := by ring
    _ ≤ 27 * (117649 / 5625 : ℝ) ^ (q * k) := by
        apply mul_le_mul_of_nonneg_left hcb (by norm_num)

theorem main (n : ℕ) (hn : 1 ≤ n) (A : Finset (Fin n → ZMod 3))
    (hcap : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y) :
    (A.card : ℝ) ≤ (2.756 : ℝ) ^ n := by
  by_contra hlt
  push Not at hlt
  set R : ℝ := 117649 / 5625 with hR
  set s : ℝ := 2.756 with hs
  have hbase : 1 < s ^ 3 / R := by rw [hs, hR]; norm_num
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt (27 : ℝ) hbase
  have hq0 : q ≠ 0 := by
    rintro rfl; norm_num at hq
  have hRpos : 0 < R := by rw [hR]; norm_num
  have hspos : 0 < s := by rw [hs]; norm_num
  have h1 : (s ^ n) ^ (3 * q) < (A.card : ℝ) ^ (3 * q) :=
    pow_lt_pow_left₀ hlt (by positivity) (by omega)
  have h2 := power_bound n q A hcap
  have h3 : (s ^ 3 / R) ^ q ≤ (s ^ 3 / R) ^ (q * n) :=
    pow_le_pow_right₀ hbase.le (by nlinarith [Nat.pos_of_ne_zero hq0])
  have h4 : (s ^ n) ^ (3 * q) = (s ^ 3) ^ (q * n) := by ring
  have h5 : (27 : ℝ) * R ^ (q * n) < (s ^ 3) ^ (q * n) := by
    have : (27 : ℝ) < (s ^ 3 / R) ^ (q * n) := lt_of_lt_of_le hq h3
    calc (27 : ℝ) * R ^ (q * n) < (s ^ 3 / R) ^ (q * n) * R ^ (q * n) :=
          mul_lt_mul_of_pos_right this (by positivity)
      _ = (s ^ 3) ^ (q * n) := by rw [← mul_pow, div_mul_cancel₀ _ hRpos.ne']
  linarith

end P2
end CapSet

theorem solution (n : ℕ) (hn : 1 ≤ n)
    (A : Finset (Fin n → ZMod 3))
    (hcap : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y) :
    (A.card : ℝ) ≤ 2.756 ^ n :=
  CapSet.main n hn A hcap
