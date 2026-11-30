-- Prove2me | solution 1 for AgnosticTNS.Aux.R619.tree_degree_ge_two
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:55:04.148133+00:00
-- url     : https://prove2.me/submissions/1eccb9ee-b2ae-4ad3-a97e-4783261cdc85

import Mathlib
open Classical
namespace AgnosticTNS.Aux.R619pf

lemma two_le_maxDegree (n : ℕ) (T : SimpleGraph (Fin n)) (hn : 3 ≤ n) (hT : T.IsTree) :
    2 ≤ T.maxDegree := by
  by_contra h
  push Not at h
  have hdeg : ∀ v, T.degree v ≤ 1 := fun v => by
    have := T.degree_le_maxDegree v; omega
  have hsum := T.sum_degrees_eq_twice_card_edges
  have hcard := hT.card_edgeFinset
  have hle : ∑ v, T.degree v ≤ ∑ _v : Fin n, 1 := Finset.sum_le_sum fun v _ => hdeg v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
  rw [Fintype.card_fin] at hcard
  omega


end AgnosticTNS.Aux.R619pf

open AgnosticTNS.Aux.R619pf in
theorem solution (m : ℕ) (T : SimpleGraph (Fin m)) (hm : 3 ≤ m) (hT : T.IsTree) :
    2 ≤ T.maxDegree ∧ max 2 T.maxDegree = T.maxDegree ∧
      ∀ d χ k : ℕ, (d * χ) ^ (k * max 2 T.maxDegree) = (d * χ) ^ (k * T.maxDegree) := by
  have h := two_le_maxDegree m T hm hT
  have e : max 2 T.maxDegree = T.maxDegree := max_eq_right h
  exact ⟨h, e, fun d χ k => by rw [e]⟩
