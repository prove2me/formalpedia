-- Prove2me | solution 1 for MixedPB.budget_increase_variants_anonymous_neutral_currency_free
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:36:54.533538+00:00
-- url     : https://prove2.me/submissions/a55e4e33-382b-436f-815e-fe6847edfeed

import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease
import Theorems.hex_fc.hex_f0.Thm_MixedPB_preallocation_invariant_under_change_of_currency
import Theorems.hex_49.hex_b5.Thm_MixedPB_preallocation_and_ejr_plus_anonymous

set_option autoImplicit false

open MixedPB

namespace BIncSym

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma comp_eq (τ : Fin n ≃ Fin n) (f g : Fin n → ℝ) :
    (fun i => f (τ i)) = (fun i => g (τ i)) ↔ f = g := by
  constructor
  · intro h; funext j; simpa using congrFun h (τ.symm j)
  · rintro rfl; rfl

lemma reb_budget (I I' : Instance n P) (hbud : I'.budget = I.budget) (α : ℝ) (π b : Fin n → ℝ) :
    IsRebalanced I' α π b ↔ IsRebalanced I α π b := by
  unfold IsRebalanced BudgetProfile; rw [hbud]

lemma share_budget (I I' : Instance n P) (hbud : I'.budget = I.budget) (α β : ℝ) (x : ℕ) :
    IncreasedShare I' α β x = IncreasedShare I α β x := by
  unfold IncreasedShare; rw [hbud]

/-! ### Anonymity -/

section anon
variable (I I' : Instance n P) (τ : Fin n ≃ Fin n)
  (happ : ∀ i, I'.approvals i = I.approvals (τ i)) (hcost : I'.cost = I.cost)
  (hbud : I'.budget = I.budget)
include happ hcost hbud

lemma pf_anon (P₀ : Finset P) (π : Fin n → ℝ) :
    PaymentFeasible I' P₀ (fun i => π (τ i)) ↔ PaymentFeasible I P₀ π := by
  unfold PaymentFeasible
  have hc : costSet I' P₀ = costSet I P₀ := by unfold costSet; rw [hcost]
  rw [Equiv.sum_comp τ π, hc]
  constructor
  · rintro ⟨h0, h1⟩; exact ⟨fun j => by simpa using h0 (τ.symm j), h1⟩
  · rintro ⟨h0, h1⟩; exact ⟨fun i => h0 (τ i), h1⟩

lemma reb_anon (α : ℝ) (π b : Fin n → ℝ) :
    IsRebalanced I' α (fun i => π (τ i)) (fun i => b (τ i)) ↔ IsRebalanced I α π b := by
  rw [reb_budget I I' hbud]
  exact (preallocation_and_ejr_plus_anonymous I I' τ happ hcost hbud (fun _ => 1) 0 ∅ ∅).1 α π b

lemma prof_anon (P₀ : Finset P) (α : ℝ) (π b : Fin n → ℝ) :
    IsPreallocationProfile I' P₀ α (fun i => π (τ i)) (fun i => b (τ i)) ↔
      IsPreallocationProfile I P₀ α π b := by
  unfold IsPreallocationProfile
  rw [pf_anon I I' τ happ hcost hbud, reb_anon I I' τ happ hcost hbud]

end anon

/-! ### Neutrality -/

section neutral
variable (I I' : Instance n P) (σ : P ≃ P)
  (hcost : ∀ p, I'.cost (σ p) = I.cost p) (hbud : I'.budget = I.budget)
include hcost hbud

lemma prof_neutral (P₀ : Finset P) (α : ℝ) (π b : Fin n → ℝ) :
    IsPreallocationProfile I' (P₀.map σ.toEmbedding) α π b ↔ IsPreallocationProfile I P₀ α π b := by
  have hc : costSet I' (P₀.map σ.toEmbedding) = costSet I P₀ := by
    unfold costSet; rw [Finset.sum_map]; exact Finset.sum_congr rfl fun p _ => hcost p
  unfold IsPreallocationProfile PaymentFeasible
  rw [hc, reb_budget I I' hbud]

lemma pf_neutral (P₀ : Finset P) (π : Fin n → ℝ) :
    PaymentFeasible I' (P₀.map σ.toEmbedding) π ↔ PaymentFeasible I P₀ π := by
  have hc : costSet I' (P₀.map σ.toEmbedding) = costSet I P₀ := by
    unfold costSet; rw [Finset.sum_map]; exact Finset.sum_congr rfl fun p _ => hcost p
  unfold PaymentFeasible; rw [hc]

end neutral

/-! ### Change of currency -/

section currency
variable (I I' : Instance n P) (s : ℝ) (hs : 0 < s) (hbud : I'.budget = s * I.budget)
  (hcost : ∀ p, I'.cost p = s * I.cost p)
include hs hbud hcost

lemma share_currency (α β : ℝ) (x : ℕ) :
    IncreasedShare I' α (s * β) x = IncreasedShare I α β x := by
  unfold IncreasedShare
  rw [hbud, show (x : ℝ) * (s * β) = s * ((x : ℝ) * β) by ring, mul_div_mul_left _ _ hs.ne']

end currency

end BIncSym

open BIncSym in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] :
    (∀ (I I' : Instance n P) (τ : Fin n ≃ Fin n),
      (∀ i, I'.approvals i = I.approvals (τ i)) → I'.cost = I.cost → I'.budget = I.budget →
      ∀ (P₀ : Finset P) (α β : ℝ) (x : ℕ) (π b : Fin n → ℝ),
        (IsExAnteIncrease I' P₀ α β x (fun i => π (τ i)) (fun i => b (τ i)) ↔
          IsExAnteIncrease I P₀ α β x π b) ∧
        (IsIntermediateIncrease I' P₀ α β x (fun i => π (τ i)) (fun i => b (τ i)) ↔
          IsIntermediateIncrease I P₀ α β x π b) ∧
        ∀ bx : Fin n → ℝ,
          (IsExPostIncrease I' P₀ α β x (fun i => π (τ i)) (fun i => b (τ i))
              (fun i => bx (τ i)) ↔ IsExPostIncrease I P₀ α β x π b bx)) ∧
    (∀ (I I' : Instance n P) (σ : P ≃ P),
      (∀ p, I'.cost (σ p) = I.cost p) → I'.budget = I.budget →
      ∀ (P₀ : Finset P) (α β : ℝ) (x : ℕ) (π b : Fin n → ℝ),
        (IsExAnteIncrease I' (P₀.map σ.toEmbedding) α β x π b ↔
          IsExAnteIncrease I P₀ α β x π b) ∧
        (IsIntermediateIncrease I' (P₀.map σ.toEmbedding) α β x π b ↔
          IsIntermediateIncrease I P₀ α β x π b) ∧
        ∀ bx : Fin n → ℝ,
          (IsExPostIncrease I' (P₀.map σ.toEmbedding) α β x π b bx ↔
            IsExPostIncrease I P₀ α β x π b bx)) ∧
    (∀ (I I' : Instance n P) (s : ℝ), 0 < s → I'.budget = s * I.budget →
      (∀ p, I'.cost p = s * I.cost p) →
      ∀ (P₀ : Finset P) (α β : ℝ) (x : ℕ) (π b : Fin n → ℝ),
        (IsExAnteIncrease I' P₀ α (s * β) x (fun i => s * π i) (fun i => s * b i) ↔
          IsExAnteIncrease I P₀ α β x π b) ∧
        (IsIntermediateIncrease I' P₀ α (s * β) x (fun i => s * π i) (fun i => s * b i) ↔
          IsIntermediateIncrease I P₀ α β x π b) ∧
        ∀ bx : Fin n → ℝ,
          (IsExPostIncrease I' P₀ α (s * β) x (fun i => s * π i) (fun i => s * b i)
              (fun i => s * bx i) ↔ IsExPostIncrease I P₀ α β x π b bx)) := by
  refine ⟨fun I I' τ happ hcost hbud P₀ α β x π b => ⟨?_, ?_, fun bx => ?_⟩,
    fun I I' σ hcost hbud P₀ α β x π b => ⟨?_, ?_, fun bx => ?_⟩,
    fun I I' s hs hbud hcost P₀ α β x π b => ⟨?_, ?_, fun bx => ?_⟩⟩
  -- anonymity
  · unfold IsExAnteIncrease
    rw [share_budget I I' hbud, prof_anon I I' τ happ hcost hbud]
  · unfold IsIntermediateIncrease
    rw [share_budget I I' hbud, pf_anon I I' τ happ hcost hbud, reb_anon I I' τ happ hcost hbud]
  · unfold IsExPostIncrease
    rw [prof_anon I I' τ happ hcost hbud]
    exact and_congr_right fun _ => comp_eq τ bx (fun j => b j + (x : ℝ) * β / (n : ℝ))
  -- neutrality
  · unfold IsExAnteIncrease
    rw [share_budget I I' hbud, prof_neutral I I' σ hcost hbud]
  · unfold IsIntermediateIncrease
    rw [share_budget I I' hbud, pf_neutral I I' σ hcost hbud, reb_budget I I' hbud]
  · unfold IsExPostIncrease
    rw [prof_neutral I I' σ hcost hbud]
  -- currency
  · have hC := preallocation_invariant_under_change_of_currency I I' s hs hbud hcost P₀
      (IncreasedShare I α β x) 0 π b
    unfold IsExAnteIncrease
    rw [share_currency I I' s hs hbud hcost]
    exact hC.2.2.1
  · have hC := preallocation_invariant_under_change_of_currency I I' s hs hbud hcost P₀
      (IncreasedShare I α β x) 0 π b
    unfold IsIntermediateIncrease
    rw [share_currency I I' s hs hbud hcost, hC.1, hC.2.1]
  · have hC := preallocation_invariant_under_change_of_currency I I' s hs hbud hcost P₀ α 0 π b
    unfold IsExPostIncrease
    rw [hC.2.2.1]
    refine and_congr_right fun _ => ?_
    rw [funext_iff, funext_iff]
    refine forall_congr' fun i => ?_
    rw [show s * b i + (x : ℝ) * (s * β) / (n : ℝ) = s * (b i + (x : ℝ) * β / (n : ℝ)) by ring,
      mul_right_inj' hs.ne']
