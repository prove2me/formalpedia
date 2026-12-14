-- Prove2me | solution 1 for ConeL2G.claim_4_5
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:06:03.806592+00:00
-- url     : https://prove2.me/submissions/754d42ec-bcc3-41f1-aab5-8235c04d5cad

import Mathlib
import Definitions.hex_61.hex_6a.Def_mm_spectral
import Definitions.hex_ce.hex_d0.Def_ConeL2G_properColorings
import Definitions.hex_1a.hex_1a.Def_ConeL2G_unifMass

open ConeL2G Finset

theorem solution {K : ℕ} (L : Fin 2 → Finset (Fin K)) (g₁ g₂ : Fin K → ℝ)
    (hsum : ∑ c ∈ L 0, g₁ c = 0 ∨ ∑ c ∈ L 1, g₂ c = 0) :
    MarkovMixing.innerPi (unifMass ⊤ L) (fun x => g₁ (x 0)) (fun x => g₂ (x 1)) =
      -(1 / ((properColorings ⊤ L).card : ℝ)) * ∑ c ∈ L 0 ∩ L 1, g₁ c * g₂ c := by
  let pairs := L 0 ×ˢ L 1
  let F := fun p : Fin K × Fin K => g₁ p.1 * g₂ p.2
  have hmem (x : Fin 2 → Fin K) :
      x ∈ properColorings ⊤ L ↔ (x 0 ∈ L 0 ∧ x 1 ∈ L 1) ∧ x 0 ≠ x 1 := by
    simp [properColorings, MarkovMixing.IsProperColoring, Fin.forall_fin_two,
      SimpleGraph.top_adj, show x 1 ≠ x 0 ↔ x 0 ≠ x 1 from ne_comm]
  have hoff : (∑ x ∈ properColorings ⊤ L, g₁ (x 0) * g₂ (x 1)) =
      ∑ p ∈ pairs with p.1 ≠ p.2, F p := by
    refine sum_nbij' (fun x => (x 0, x 1)) (fun p => ![p.1, p.2]) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simpa [pairs, hmem] using hx
    · intro p hp
      simpa [pairs, hmem] using hp
    · intro x _
      exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    · intro p _
      rfl
    · intro x _
      rfl
  have hdiag : (∑ c ∈ L 0 ∩ L 1, g₁ c * g₂ c) =
      ∑ p ∈ pairs with p.1 = p.2, F p := by
    refine sum_nbij' (fun c => (c, c)) Prod.fst ?_ ?_ ?_ ?_ ?_
    · intro c hc
      simpa [pairs] using hc
    · rintro ⟨a, b⟩ hp
      obtain ⟨hab, rfl⟩ : (a ∈ L 0 ∧ b ∈ L 1) ∧ a = b := by simpa [pairs] using hp
      exact mem_inter.mpr hab
    · intro c _
      rfl
    · intro p hp
      exact Prod.ext rfl (mem_filter.mp hp).2
    · intro c _
      rfl
  have htotal : ∑ p ∈ pairs, F p = 0 := by
    simp only [pairs, F, sum_product, ← mul_sum, ← sum_mul]
    rcases hsum with h | h <;> simp [h]
  have hcancel : (∑ x ∈ properColorings ⊤ L, g₁ (x 0) * g₂ (x 1)) +
      (∑ c ∈ L 0 ∩ L 1, g₁ c * g₂ c) = 0 := by
    rw [hoff, hdiag]
    exact (sum_filter_not_add_sum_filter pairs (fun p => p.1 = p.2) F).trans htotal
  simp only [MarkovMixing.innerPi, unifMass, mul_ite, mul_zero, ← sum_filter,
    filter_mem_eq_inter, univ_inter, ← sum_mul]
  rw [eq_neg_of_add_eq_zero_left hcancel, neg_mul, neg_mul, mul_comm]
