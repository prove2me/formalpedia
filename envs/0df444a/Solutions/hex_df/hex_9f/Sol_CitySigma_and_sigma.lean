-- Prove2me | solution 1 for CitySigma.and_sigma
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-04T22:25:13.222763+00:00
-- url     : https://prove2.me/submissions/2d373d7a-0d39-4945-94d5-622cf3c17945

import Mathlib
import Definitions.hex_13.hex_71.Def_CitySigma

-- ===== SigmaLemmas =====

namespace CitySigma

theorem prob_eq_natCard {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    prob E = (Nat.card {x // E x} : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  unfold prob
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem prob_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) :
    prob E = prob F := by
  have : E = F := funext fun ω => propext (h ω)
  rw [this]

theorem prob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    prob (fun ω => E (e ω)) = prob E := by
  rw [prob_eq_natCard, prob_eq_natCard, Fintype.card_congr e,
    Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))]

theorem prob_prod {α β : Type*} [Fintype α] [Fintype β] (E : α → Prop) (F : β → Prop) :
    prob (fun p : α × β => E p.1 ∧ F p.2) = prob E * prob F := by
  rw [prob_eq_natCard, prob_eq_natCard, prob_eq_natCard,
    Nat.card_congr (Equiv.subtypeProdEquivProd (p := E) (q := F)), Nat.card_prod,
    Fintype.card_prod]
  push_cast
  rw [div_mul_div_comm]

theorem prob_true {α : Type*} [Fintype α] [Nonempty α] :
    prob (fun _ : α => True) = 1 := by
  rw [prob_eq_natCard, Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)),
    Nat.card_eq_fintype_card]
  have : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  exact div_self this.ne'

theorem prob_eq_const {α : Type*} [Fintype α] (c₀ : α) :
    prob (fun d : α => d = c₀) = 1 / (Fintype.card α : ℝ) := by
  rw [prob_eq_natCard]
  congr 1
  simp

theorem prob_prod3 {α₁ α₂ α₃ : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    (E₁ : α₁ → Prop) (E₂ : α₂ → Prop) (E₃ : α₃ → Prop) :
    prob (fun p : α₁ × α₂ × α₃ => E₁ p.1 ∧ E₂ p.2.1 ∧ E₃ p.2.2) =
      prob E₁ * prob E₂ * prob E₃ := by
  have h1 := prob_prod E₁ (fun q : α₂ × α₃ => E₂ q.1 ∧ E₃ q.2)
  have h2 := prob_prod E₂ E₃
  rw [h1, h2]; ring

theorem prob_prod5 {α₁ α₂ α₃ α₄ α₅ : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃]
    [Fintype α₄] [Fintype α₅]
    (E₁ : α₁ → Prop) (E₂ : α₂ → Prop) (E₃ : α₃ → Prop) (E₄ : α₄ → Prop) (E₅ : α₅ → Prop) :
    prob (fun p : α₁ × α₂ × α₃ × α₄ × α₅ =>
      E₁ p.1 ∧ E₂ p.2.1 ∧ E₃ p.2.2.1 ∧ E₄ p.2.2.2.1 ∧ E₅ p.2.2.2.2) =
      prob E₁ * prob E₂ * prob E₃ * prob E₄ * prob E₅ := by
  have h1 := prob_prod E₁ (fun q : α₂ × α₃ × α₄ × α₅ =>
    E₂ q.1 ∧ E₃ q.2.1 ∧ E₄ q.2.2.1 ∧ E₅ q.2.2.2)
  have h2 := prob_prod3 E₂ E₃ (fun q : α₄ × α₅ => E₄ q.1 ∧ E₅ q.2)
  have h3 := prob_prod E₄ E₅
  rw [h1, h2, h3]; ring

end CitySigma

-- ===== SigmaAnd =====

namespace CitySigma

theorem and_sigma {Ch : Type} [Fintype Ch] (S₁ S₂ : SigmaProtocol Ch) :
    (S₁.Complete → S₂.Complete → (andSigma S₁ S₂).Complete) ∧
    (S₁.SpecialSound → S₂.SpecialSound → (andSigma S₁ S₂).SpecialSound) ∧
    (S₁.SHVZK → S₂.SHVZK → (andSigma S₁ S₂).SHVZK) ∧
    (S₁.SimAccepts → S₂.SimAccepts → (andSigma S₁ S₂).SimAccepts) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h₁ h₂ x w hw ρ c
    obtain ⟨hw₁, hw₂⟩ := hw
    simp [andSigma, h₁ _ _ hw₁, h₂ _ _ hw₂]
  · intro h₁ h₂ x a c z c' z' hne hv hv'
    simp only [andSigma, Bool.and_eq_true] at hv hv' ⊢
    exact ⟨h₁ _ _ _ _ _ _ hne hv.1 hv'.1, h₂ _ _ _ _ _ _ hne hv.2 hv'.2⟩
  · intro h₁ h₂ x w hw c (t : (S₁.A × S₂.A) × (S₁.Z × S₂.Z))
    obtain ⟨hw₁, hw₂⟩ := hw
    have L : prob (fun ρ : (andSigma S₁ S₂).Rho =>
        ((andSigma S₁ S₂).commit x w ρ, (andSigma S₁ S₂).respond x w ρ c) =
          t) =
        prob (fun p : S₁.Rho × S₂.Rho =>
          (S₁.commit x.1 w.1 p.1, S₁.respond x.1 w.1 p.1 c) = (t.1.1, t.2.1) ∧
          (S₂.commit x.2 w.2 p.2, S₂.respond x.2 w.2 p.2 c) = (t.1.2, t.2.2)) := by
      apply prob_congr
      intro ρ
      simp only [andSigma, Prod.ext_iff]
      tauto
    have R : prob (fun s : (andSigma S₁ S₂).SR =>
        (andSigma S₁ S₂).sim x c s =
          t) =
        prob (fun p : S₁.SR × S₂.SR =>
          S₁.sim x.1 c p.1 = (t.1.1, t.2.1) ∧ S₂.sim x.2 c p.2 = (t.1.2, t.2.2)) := by
      apply prob_congr
      intro s
      simp only [andSigma, Prod.ext_iff]
      tauto
    rw [L, R, prob_prod (fun ρ => (S₁.commit x.1 w.1 ρ, S₁.respond x.1 w.1 ρ c) = (t.1.1, t.2.1))
      (fun ρ => (S₂.commit x.2 w.2 ρ, S₂.respond x.2 w.2 ρ c) = (t.1.2, t.2.2)),
      prob_prod (fun s => S₁.sim x.1 c s = (t.1.1, t.2.1)) (fun s => S₂.sim x.2 c s = (t.1.2, t.2.2)),
      h₁ _ _ hw₁ c (t.1.1, t.2.1), h₂ _ _ hw₂ c (t.1.2, t.2.2)]
  · intro h₁ h₂ x c s
    simp only [andSigma, Bool.and_eq_true]
    exact ⟨h₁ _ _ _, h₂ _ _ _⟩

end CitySigma

open CitySigma in
theorem solution {Ch : Type} [Fintype Ch] (S₁ S₂ : SigmaProtocol Ch) :
    (S₁.Complete → S₂.Complete → (andSigma S₁ S₂).Complete) ∧
    (S₁.SpecialSound → S₂.SpecialSound → (andSigma S₁ S₂).SpecialSound) ∧
    (S₁.SHVZK → S₂.SHVZK → (andSigma S₁ S₂).SHVZK) ∧
    (S₁.SimAccepts → S₂.SimAccepts → (andSigma S₁ S₂).SimAccepts) := by
  apply CitySigma.and_sigma <;> assumption
