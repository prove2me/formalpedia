-- Prove2me | solution 1 for MixedPB.greedy_or_best_single_project_half_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:17:07.205791+00:00
-- url     : https://prove2.me/submissions/6464f73e-ec07-4524-ba80-29bcdefea07d

import Theorems.hex_be.hex_a3.Thm_MixedPB_proposition_2_greedy_alpha_efficiency

set_option autoImplicit false

open MixedPB

namespace GreedyHalf

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma welfare_eq (I : Instance n P) (S : Finset P) :
    welfare I S = ∑ q ∈ S, I.cost q * (supporters I q).card := by
  unfold welfare costSatisfaction costSet
  have : ∀ i, ∑ q ∈ S ∩ I.approvals i, I.cost q
      = ∑ q ∈ S, if i ∈ supporters I q then I.cost q else 0 := by
    intro i
    rw [← Finset.sum_filter]
    congr 1; ext q; simp [supporters, Finset.mem_inter]
  rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
    Finset.univ_inter]; ring

lemma welfare_insert (I : Instance n P) (S : Finset P) (p : P) (hp : p ∉ S) :
    welfare I (insert p S) = welfare I S + welfare I {p} := by
  rw [welfare_eq, welfare_eq, welfare_eq, Finset.sum_insert hp, Finset.sum_singleton]
  ring

end GreedyHalf

open GreedyHalf in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P] [Nonempty P]
    (I : Instance n P) (B : ℝ) (hB : 0 < B) (hBI : B ≤ I.budget)
    (hcost : ∀ p, I.cost p ≤ B) (v : GreedyVariant) (Q : Finset P)
    (hQ : IsGreedyOutcome I v B ∅ Q) :
    ∃ p, FeasibleAt I B {p} ∧ ∀ S, FeasibleAt I B S →
      welfare I S ≤ welfare I Q + welfare I {p} ∧
      welfare I S ≤ 2 * max (welfare I Q) (welfare I {p}) := by
  have hinput : AdmissibleRuleInput I B ∅ := ⟨hB, hBI, by simp [costSet, hB.le]⟩
  have hshare : AvailableShare I B ∅ (B / I.budget) := by
    unfold AvailableShare; simp [costSet]
  have hαB : B / I.budget * I.budget = B := by
    field_simp [I.budget_pos.ne']
  have heff : EfficientUpToOne I B Q := by
    have h := proposition_2_greedy_alpha_efficiency I B (B / I.budget) ∅ Q hinput hshare
    rw [hαB] at h
    cases v
    · exact h.1 hQ
    · exact h.2 hQ
  have hnonneg : ∀ S : Finset P, 0 ≤ welfare I S := by
    intro S
    rw [welfare_eq]
    exact Finset.sum_nonneg fun q _ => mul_nonneg (I.cost_pos q).le (Nat.cast_nonneg _)
  have hfin : ∀ p, FeasibleAt I B {p} := by
    intro p; unfold FeasibleAt costSet; rw [Finset.sum_singleton]; exact hcost p
  have key : ∃ p, ∀ S, FeasibleAt I B S → welfare I S ≤ welfare I Q + welfare I {p} := by
    rcases heff with h | ⟨p, hp, h⟩
    · obtain ⟨p⟩ := ‹Nonempty P›
      exact ⟨p, fun S hS => le_add_of_le_of_nonneg (h S hS) (hnonneg _)⟩
    · exact ⟨p, fun S hS => by rw [← welfare_insert I Q p hp]; exact h S hS⟩
  obtain ⟨p, hp⟩ := key
  refine ⟨p, hfin p, fun S hS => ⟨hp S hS, ?_⟩⟩
  have := hp S hS
  have h1 := le_max_left (welfare I Q) (welfare I {p})
  have h2 := le_max_right (welfare I Q) (welfare I {p})
  linarith
