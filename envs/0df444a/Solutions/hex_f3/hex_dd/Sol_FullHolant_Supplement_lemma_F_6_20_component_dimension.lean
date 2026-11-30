-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_20_component_dimension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:54:17.327136+00:00
-- url     : https://prove2.me/submissions/db586859-5d89-444c-b96d-6d932e3fcf57

import Mathlib

set_option autoImplicit false

open Finset

/-- Boolean functions constant along the edges of a graph correspond to functions on its
connected components. -/
noncomputable def F620C_equiv {V : Type} (G : SimpleGraph V) :
    {y : V → Bool // ∀ u v, G.Adj u v → y u = y v} ≃ (G.ConnectedComponent → Bool) where
  toFun y := SimpleGraph.ConnectedComponent.lift y.1 (by
    have key : ∀ (v w : V) (p : G.Walk v w), y.1 v = y.1 w := by
      intro v w p
      induction p with
      | nil => rfl
      | cons h _ ih => exact (y.2 _ _ h).trans ih
    intro v w p _
    exact key v w p)
  invFun g := ⟨fun v => g (G.connectedComponentMk v), fun u v h =>
    congrArg g (SimpleGraph.ConnectedComponent.eq.mpr h.reachable)⟩
  left_inv y := by
    apply Subtype.ext
    funext v
    simp
  right_inv g := by
    funext c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v => simp

theorem solution {m : ℕ} (σ τ : Fin m → Fin m) (hσ : ∀ u, σ (σ u) = u) (hτ : ∀ u, τ (τ u) = u)
    (G : SimpleGraph (Fin m))
    (hG : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (v = σ u ∨ v = τ u)) :
    Nat.card {y : Fin m → Bool // ∀ u, y u = y (σ u) ∧ y u = y (τ u)} =
        2 ^ Nat.card G.ConnectedComponent ∧
    ∀ x₀ : Fin m → Bool,
      Nat.card {x : Fin m → Bool // ∀ u, (x u ^^ x (σ u)) = (x₀ u ^^ x₀ (σ u)) ∧
          (x u ^^ x (τ u)) = (x₀ u ^^ x₀ (τ u))} =
        2 ^ Nat.card G.ConnectedComponent := by
  classical
  -- the translation space is the space of edge-constant functions
  have hL : ∀ y : Fin m → Bool,
      (∀ u, y u = y (σ u) ∧ y u = y (τ u)) ↔ (∀ u v, G.Adj u v → y u = y v) := by
    intro y
    constructor
    · intro h u v huv
      rcases ((hG u v).mp huv).2 with rfl | rfl
      · exact (h u).1
      · exact (h u).2
    · intro h u
      constructor
      · by_cases e : σ u = u
        · rw [e]
        · exact h u (σ u) ((hG u (σ u)).mpr ⟨fun h' => e h'.symm, Or.inl rfl⟩)
      · by_cases e : τ u = u
        · rw [e]
        · exact h u (τ u) ((hG u (τ u)).mpr ⟨fun h' => e h'.symm, Or.inr rfl⟩)
  have hcount : Nat.card {y : Fin m → Bool // ∀ u, y u = y (σ u) ∧ y u = y (τ u)} =
      2 ^ Nat.card G.ConnectedComponent := by
    have e1 : {y : Fin m → Bool // ∀ u, y u = y (σ u) ∧ y u = y (τ u)} ≃
        {y : Fin m → Bool // ∀ u v, G.Adj u v → y u = y v} :=
      Equiv.subtypeEquivRight hL
    rw [Nat.card_congr (e1.trans (F620C_equiv G))]
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  refine ⟨hcount, ?_⟩
  intro x₀
  rw [← hcount]
  apply Nat.card_congr
  refine
    { toFun := fun x => ⟨fun u => x.1 u ^^ x₀ u, fun u => ?_⟩
      invFun := fun y => ⟨fun u => y.1 u ^^ x₀ u, fun u => ?_⟩
      left_inv := fun x => by apply Subtype.ext; funext u; simp
      right_inv := fun y => by apply Subtype.ext; funext u; simp }
  · obtain ⟨h1, h2⟩ := x.2 u
    constructor
    · beta_reduce
      generalize x.1 u = a, x.1 (σ u) = b, x₀ u = c, x₀ (σ u) = d at h1 ⊢
      revert h1; cases a <;> cases b <;> cases c <;> cases d <;> simp
    · beta_reduce
      generalize x.1 u = a, x.1 (τ u) = b, x₀ u = c, x₀ (τ u) = d at h2 ⊢
      revert h2; cases a <;> cases b <;> cases c <;> cases d <;> simp
  · obtain ⟨h1, h2⟩ := y.2 u
    constructor
    · beta_reduce
      generalize y.1 u = a, y.1 (σ u) = b, x₀ u = c, x₀ (σ u) = d at h1 ⊢
      revert h1; cases a <;> cases b <;> cases c <;> cases d <;> simp
    · beta_reduce
      generalize y.1 u = a, y.1 (τ u) = b, x₀ u = c, x₀ (τ u) = d at h2 ⊢
      revert h2; cases a <;> cases b <;> cases c <;> cases d <;> simp
