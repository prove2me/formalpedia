-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Checks.ratio_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:43:59.502934+00:00
-- url     : https://prove2.me/submissions/a57cb43c-9eb7-4345-a822-6aa3d4b7f497

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

lemma rcert_cut_nonneg (G : Network) (hV : G.Valid) (X : Finset ℕ) : 0 ≤ cut G X := by
  unfold cut weight
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  split_ifs
  · exact (hV e he).2.2
  · exact le_refl 0

theorem solution (G : Network) (hV : G.Valid) (r : ℕ) (b : ℕ → ℕ) (p q : ℝ) (hq : 0 < q) :
    -- a side with negative objective q f(Y) - p b(Y) has a strictly lower ratio than p/q ...
    (∀ Y, RootSide G r Y → 0 < mass b Y → q * cut G Y - p * mass b Y < 0 →
      cut G Y / mass b Y < p / q) ∧
    -- ... a nonnegative minimum objective is the same as p/q being a lower bound on all ratios
    -- of positive-mass sides (zero-mass sides have objective q f(Y) ≥ 0 automatically) ...
    ((∀ Y, RootSide G r Y → 0 ≤ q * cut G Y - p * mass b Y) ↔
      (∀ Y, RootSide G r Y → 0 < mass b Y → p / q ≤ cut G Y / mass b Y)) ∧
    -- ... and a positive-mass side of ratio exactly p/q has objective zero; if the minimum
    -- objective is zero (nonnegative), that side minimizes f(Y)/b(Y)
    (∀ Y₀, RootSide G r Y₀ → 0 < mass b Y₀ → cut G Y₀ / mass b Y₀ = p / q →
      q * cut G Y₀ - p * mass b Y₀ = 0 ∧
      ((∀ Y, RootSide G r Y → 0 ≤ q * cut G Y - p * mass b Y) →
        ∀ Y, RootSide G r Y → 0 < mass b Y → cut G Y₀ / mass b Y₀ ≤ cut G Y / mass b Y)) := by
  -- the key equivalence for a positive-mass side
  have key : ∀ Y, 0 < mass b Y →
      (p / q ≤ cut G Y / mass b Y ↔ 0 ≤ q * cut G Y - p * mass b Y) := by
    intro Y hm
    have hm' : (0 : ℝ) < mass b Y := by exact_mod_cast hm
    rw [div_le_div_iff₀ hq hm']
    constructor <;> intro h <;> nlinarith
  have hlt : ∀ Y, 0 < mass b Y →
      (cut G Y / mass b Y < p / q ↔ q * cut G Y - p * mass b Y < 0) := by
    intro Y hm
    have := key Y hm
    constructor
    · intro h; by_contra h'; push_neg at h'; exact absurd (this.2 h') (not_le.2 h)
    · intro h; by_contra h'; push_neg at h'; exact absurd (this.1 h') (not_le.2 h)
  refine ⟨fun Y _ hm hneg => (hlt Y hm).2 hneg, ⟨fun h Y hY hm => (key Y hm).2 (h Y hY),
    fun h Y hY => ?_⟩, fun Y₀ hY₀ hm₀ hr => ⟨?_, fun h Y hY hm => ?_⟩⟩
  · rcases Nat.eq_zero_or_pos (mass b Y) with h0 | hm
    · rw [h0]; simp only [Nat.cast_zero, mul_zero, sub_zero]
      exact mul_nonneg hq.le (rcert_cut_nonneg G hV Y)
    · exact (key Y hm).1 (h Y hY hm)
  · have hm' : (0 : ℝ) < mass b Y₀ := by exact_mod_cast hm₀
    rw [div_eq_div_iff hm'.ne' hq.ne'] at hr
    linarith
  · rw [hr]; exact (key Y hm).2 (h Y hY)
