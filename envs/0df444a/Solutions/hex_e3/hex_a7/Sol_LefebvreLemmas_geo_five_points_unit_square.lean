-- Prove2me | solution 1 for LefebvreLemmas.geo_five_points_unit_square
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:15:19.484283+00:00
-- url     : https://prove2.me/submissions/eb2c8410-a20d-4e75-a97b-09b127f06b56

import Mathlib

set_option autoImplicit false
theorem solution (p : Fin 5 → ℝ × ℝ)
    (hp : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1) :
    ∃ i j, i ≠ j ∧ ((p i).1 - (p j).1) ^ 2 + ((p i).2 - (p j).2) ^ 2 ≤ 1 / 2 := by
  classical
  let box (i : Fin 5) := (decide ((p i).1 ≤ 1/2), decide ((p i).2 ≤ 1/2))
  obtain ⟨i,j,hij,hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by decide)
  refine ⟨i,j,hij,?_⟩
  have coord (s t : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) (hb : decide (s ≤ 1/2) = decide (t ≤ 1/2)) : (s-t)^2 ≤ 1/4 := by
    have hab : -(1/2 : ℝ) ≤ s-t ∧ s-t ≤ 1/2 := by
      have hiff : s ≤ 1/2 ↔ t ≤ 1/2 := decide_eq_decide.mp hb
      by_cases u : s ≤ 1/2
      · have v := hiff.mp u
        constructor <;> linarith [hs.1, ht.1]
      · have v : ¬ t ≤ 1/2 := fun h => u (hiff.mpr h)
        constructor <;> linarith [hs.2, ht.2]
    nlinarith [mul_nonneg (sub_nonneg.mpr hab.2) (sub_nonneg.mpr hab.1)]
  obtain ⟨hi₁,hi₂,hi₃,hi₄⟩ := hp i
  obtain ⟨hj₁,hj₂,hj₃,hj₄⟩ := hp j
  linarith [coord _ _ ⟨hi₁,hi₂⟩ ⟨hj₁,hj₂⟩ (congrArg Prod.fst hbox), coord _ _ ⟨hi₃,hi₄⟩ ⟨hj₃,hj₄⟩ (congrArg Prod.snd hbox)]
