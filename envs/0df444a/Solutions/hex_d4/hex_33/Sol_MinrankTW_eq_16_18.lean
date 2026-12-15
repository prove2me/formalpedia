-- Prove2me | solution 1 for MinrankTW.eq_16_18
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:14:24.386971+00:00
-- url     : https://prove2.me/submissions/ca463080-4eca-47f9-ae8a-6cc5167e48c9

import Mathlib
import Definitions.hex_51.hex_11.Def_MinrankTW_relJoin
import Definitions.hex_e1.hex_26.Def_MinrankTW_RelTriple

open MinrankTW Matrix

section helpers
variable {F : Type} [Field F] {α γ : Type} [Fintype γ]

theorem e16_mem_dom (R : Submodule F ((α → F) × (γ → F))) (x : α → F) :
    x ∈ relDom R ↔ ∃ y, (x, y) ∈ R := by
  unfold relDom
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl⟩; exact ⟨b, h⟩
  · rintro ⟨y, h⟩; exact ⟨(x, y), h, rfl⟩

theorem e16_mem_zero (R : Submodule F ((α → F) × (γ → F))) (y : γ → F) :
    y ∈ relZero R ↔ ((0 : α → F), y) ∈ R := Iff.rfl

theorem e16_mem_ann (R : Submodule F ((α → F) × (γ → F))) (l : γ → F) :
    l ∈ relAnn R ↔ ∀ y ∈ relZero R, l ⬝ᵥ y = 0 := Iff.rfl

theorem e16_mem_t2r (T : RelTriple F α γ) (x : α → F) (y : γ → F) :
    (x, y) ∈ tripleToRel T ↔ ∃ hx : x ∈ T.D, ∀ l : T.L, (l : γ → F) ⬝ᵥ y = T.β ⟨x, hx⟩ l :=
  Iff.rfl

theorem e16_repr (g : (γ → F) →ₗ[F] F) : ∃ l : γ → F, ∀ v, g v = l ⬝ᵥ v := by
  classical
  refine ⟨fun i => g (fun j => if i = j then 1 else 0), fun v => ?_⟩
  rw [LinearMap.pi_apply_eq_sum_univ g v]
  simp [dotProduct, mul_comm]

theorem e16_dann (Z : Submodule F (γ → F)) (w : γ → F)
    (h : ∀ l : γ → F, (∀ z ∈ Z, l ⬝ᵥ z = 0) → l ⬝ᵥ w = 0) : w ∈ Z := by
  by_contra hw
  obtain ⟨g, hg, hgw⟩ := LinearMap.exists_extend_of_notMem (0 : Z →ₗ[F] F) hw (1 : F)
  obtain ⟨l, hl⟩ := e16_repr g
  have h1 : l ⬝ᵥ w = 0 := h l fun z hz => by
    rw [← hl]
    have := congrArg (fun φ => φ ⟨z, hz⟩) hg
    simpa using this
  rw [← hl, hgw] at h1
  exact one_ne_zero h1

theorem e16_ext (L : Submodule F (γ → F)) (φ : L →ₗ[F] F) :
    ∃ y : γ → F, ∀ l : L, (l : γ → F) ⬝ᵥ y = φ l := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend φ
  obtain ⟨y, hy⟩ := e16_repr g
  refine ⟨y, fun l => ?_⟩
  rw [dotProduct_comm, ← hy, ← hg]; rfl

theorem e16_exists (R : Submodule F ((α → F) × (γ → F))) :
    ∃ T : RelTriple F α γ, Represents R T := by
  have hex : ∀ x : relDom R, ∃ y, ((x : α → F), y) ∈ R := fun x => (e16_mem_dom R x).1 x.2
  choose c hc using hex
  have key : ∀ (x : relDom R) (l : relAnn R) (y : γ → F), ((x : α → F), y) ∈ R →
      (l : γ → F) ⬝ᵥ y = (l : γ → F) ⬝ᵥ c x := by
    intro x l y h
    have h2 : ((0 : α → F), y - c x) ∈ R := by
      have := R.sub_mem h (hc x)
      simpa using this
    have := l.2 (y - c x) h2
    rw [dotProduct_sub, sub_eq_zero] at this
    exact this
  refine ⟨⟨relDom R, relAnn R, LinearMap.mk₂ F (fun x l => (l : γ → F) ⬝ᵥ c x) ?_ ?_ ?_ ?_⟩,
    rfl, rfl, fun x l y h => ?_⟩
  · intro x x' l
    rw [← dotProduct_add]
    exact (key (x + x') l (c x + c x') (R.add_mem (hc x) (hc x'))).symm
  · intro r x l
    rw [smul_eq_mul, ← smul_eq_mul, ← dotProduct_smul]
    exact (key (r • x) l (r • c x) (R.smul_mem r (hc x))).symm
  · intro x l l'
    simp [add_dotProduct]
  · intro r x l
    simp [smul_dotProduct]
  · rw [LinearMap.mk₂_apply]
    exact (key x l y h).symm

theorem e16_to (R : Submodule F ((α → F) × (γ → F))) (T : RelTriple F α γ)
    (h : Represents R T) : tripleToRel T = R := by
  obtain ⟨hD, hL, hβ⟩ := h
  ext ⟨x, y⟩
  rw [e16_mem_t2r]
  constructor
  · rintro ⟨hx, hl⟩
    obtain ⟨y0, hy0⟩ := (e16_mem_dom R x).1 (hD ▸ hx)
    have hz : y - y0 ∈ relZero R := by
      apply e16_dann
      intro l hlz
      have hlL : l ∈ T.L := by rw [hL]; exact hlz
      have h1 := hl ⟨l, hlL⟩
      have h2 := hβ ⟨x, hx⟩ ⟨l, hlL⟩ y0 hy0
      rw [dotProduct_sub, sub_eq_zero]
      exact h1.trans h2
    have := R.add_mem hy0 ((e16_mem_zero R _).1 hz)
    simpa using this
  · intro hxy
    have hx : x ∈ T.D := by rw [hD]; exact (e16_mem_dom R x).2 ⟨y, hxy⟩
    exact ⟨hx, fun l => (hβ ⟨x, hx⟩ l y hxy).symm⟩

theorem e16_of (T : RelTriple F α γ) : Represents (tripleToRel T) T := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    rw [e16_mem_dom]
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := e16_ext T.L (T.β ⟨x, hx⟩)
      exact ⟨y, (e16_mem_t2r T x y).2 ⟨hx, hy⟩⟩
    · rintro ⟨y, hy⟩
      exact ((e16_mem_t2r T x y).1 hy).1
  · have hz : ∀ y, y ∈ relZero (tripleToRel T) ↔ ∀ l ∈ T.L, l ⬝ᵥ y = 0 := by
      intro y
      rw [e16_mem_zero, e16_mem_t2r]
      constructor
      · rintro ⟨hx, h⟩ l hl
        have := h ⟨l, hl⟩
        have h0 : (⟨0, hx⟩ : T.D) = 0 := rfl
        rw [h0, map_zero] at this
        simpa using this
      · intro h
        refine ⟨T.D.zero_mem, fun l => ?_⟩
        have h0 : (⟨0, T.D.zero_mem⟩ : T.D) = 0 := rfl
        rw [h0, map_zero, h l l.2]; rfl
    ext l
    rw [e16_mem_ann]
    constructor
    · intro hl y hy
      exact (hz y).1 hy l hl
    · intro h
      apply e16_dann
      intro y hy
      rw [dotProduct_comm]
      exact h y ((hz y).2 fun l hl => by rw [dotProduct_comm]; exact hy l hl)
  · intro x l y hxy
    obtain ⟨hx, h⟩ := (e16_mem_t2r T x y).1 hxy
    exact (h l).symm

theorem e16_inj : Function.Injective
    (tripleToRel : RelTriple F α γ → Submodule F ((α → F) × (γ → F))) := by
  intro T T' h
  have r := e16_of T
  have r' := e16_of T'
  rw [← h] at r'
  obtain ⟨D, L, β⟩ := T
  obtain ⟨D', L', β'⟩ := T'
  obtain ⟨hD, hL, hβ⟩ := r
  obtain ⟨hD', hL', hβ'⟩ := r'
  dsimp only at hD hL hD' hL' hβ hβ'
  have eD : D = D' := hD.trans hD'.symm
  have eL : L = L' := hL.trans hL'.symm
  subst eD
  subst eL
  have : β = β' := by
    apply LinearMap.ext; intro x
    apply LinearMap.ext; intro l
    have hx : (x : α → F) ∈ relDom (tripleToRel ⟨D, L, β⟩) := hD ▸ x.2
    obtain ⟨y, hy⟩ := (e16_mem_dom _ _).1 hx
    rw [hβ x l y hy, hβ' x l y hy]
  rw [this]

end helpers

theorem solution {F : Type} [Field F] [Fintype F] {α γ : Type} [Fintype α] [Fintype γ] :
    (∀ R : Submodule F ((α → F) × (γ → F)), ∃ T : RelTriple F α γ, Represents R T) ∧
    (∀ (R : Submodule F ((α → F) × (γ → F))) (T : RelTriple F α γ),
      Represents R T → tripleToRel T = R) ∧
    (∀ T : RelTriple F α γ, Represents (tripleToRel T) T) ∧
    Function.Bijective (tripleToRel : RelTriple F α γ → Submodule F ((α → F) × (γ → F))) ∧
    (∀ (R₁ R₂ : Submodule F ((α → F) × (γ → F))) (T₁ T₂ T : RelTriple F α γ),
      Represents R₁ T₁ → Represents R₂ T₂ → Represents (relJoin R₁ R₂) T →
      T.D = T₁.D ⊓ T₂.D ∧ T.L = T₁.L ⊓ T₂.L ∧
      ∀ (x : α → F) (l : γ → F) (hx : x ∈ T.D) (hx₁ : x ∈ T₁.D) (hx₂ : x ∈ T₂.D)
        (hl : l ∈ T.L) (hl₁ : l ∈ T₁.L) (hl₂ : l ∈ T₂.L),
        T.β ⟨x, hx⟩ ⟨l, hl⟩ = T₁.β ⟨x, hx₁⟩ ⟨l, hl₁⟩ + T₂.β ⟨x, hx₂⟩ ⟨l, hl₂⟩) := by
  refine ⟨e16_exists, e16_to, e16_of, ⟨e16_inj, fun R => ?_⟩, ?_⟩
  · obtain ⟨T, hT⟩ := e16_exists R
    exact ⟨T, e16_to R T hT⟩
  · rintro R₁ R₂ T₁ T₂ T ⟨hD₁, hL₁, hβ₁⟩ ⟨hD₂, hL₂, hβ₂⟩ ⟨hD, hL, hβ⟩
    have hj : ∀ x y, (x, y) ∈ relJoin R₁ R₂ ↔ ∃ y₁ y₂, (x, y₁) ∈ R₁ ∧ (x, y₂) ∈ R₂ ∧ y = y₁ + y₂ :=
      fun x y => Iff.rfl
    refine ⟨?_, ?_, ?_⟩
    · ext x
      rw [hD, Submodule.mem_inf, hD₁, hD₂, e16_mem_dom, e16_mem_dom, e16_mem_dom]
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨y₁, y₂, h1, h2, -⟩ := (hj x y).1 hy
        exact ⟨⟨y₁, h1⟩, ⟨y₂, h2⟩⟩
      · rintro ⟨⟨y₁, h1⟩, ⟨y₂, h2⟩⟩
        exact ⟨y₁ + y₂, (hj _ _).2 ⟨y₁, y₂, h1, h2, rfl⟩⟩
    · ext l
      rw [hL, Submodule.mem_inf, hL₁, hL₂, e16_mem_ann, e16_mem_ann, e16_mem_ann]
      constructor
      · intro h
        refine ⟨fun y hy => h y ?_, fun y hy => h y ?_⟩
        · exact (hj _ _).2 ⟨y, 0, hy, R₂.zero_mem, by simp⟩
        · exact (hj _ _).2 ⟨0, y, R₁.zero_mem, hy, by simp⟩
      · rintro ⟨h1, h2⟩ y hy
        obtain ⟨y₁, y₂, a, b, rfl⟩ := (hj _ _).1 hy
        rw [dotProduct_add, h1 y₁ a, h2 y₂ b, add_zero]
    · intro x l hx hx₁ hx₂ hl hl₁ hl₂
      obtain ⟨y₁, h1⟩ := (e16_mem_dom R₁ x).1 (hD₁ ▸ hx₁)
      obtain ⟨y₂, h2⟩ := (e16_mem_dom R₂ x).1 (hD₂ ▸ hx₂)
      rw [hβ ⟨x, hx⟩ ⟨l, hl⟩ (y₁ + y₂) ((hj _ _).2 ⟨y₁, y₂, h1, h2, rfl⟩),
        hβ₁ ⟨x, hx₁⟩ ⟨l, hl₁⟩ y₁ h1, hβ₂ ⟨x, hx₂⟩ ⟨l, hl₂⟩ y₂ h2, dotProduct_add]
