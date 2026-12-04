-- Prove2me | solution 1 for LefebvreLemmas.ineq_card_sq_le_sum_mul_sum_inv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:37:58.939141+00:00
-- url     : https://prove2.me/submissions/baf98b21-5824-401d-9091-7a32be7baee9

import Mathlib
set_option autoImplicit false
universe u
theorem solution {ι : Type u} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 < a i) :
    (s.card : ℝ) ^ 2 ≤ (∑ i ∈ s, a i) * ∑ i ∈ s, 1 / a i := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (r := fun _ => (1:ℝ)) (f := a) (g := fun i => 1 / a i) (fun i hi => (ha i hi).le) (fun i hi => (one_div_pos.mpr (ha i hi)).le) (fun i hi => by simp [one_div, (ha i hi).ne'])
  simpa using h
