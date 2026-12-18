-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_3_3_separation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:42.594332+00:00
-- url     : https://prove2.me/submissions/59c89020-bc69-47ad-833d-6127884680f3

import Mathlib

theorem solution {X J : Type} [Fintype J] (F : Set X) (G : X → J → ℝ)
    (feasibleBudget : (J → ℝ) → Prop) (lam B : J → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hsep : ∀ B', feasibleBudget B' → B' ≠ B → ∑ j, lam j * B j < ∑ j, lam j * B' j)
    (xs y : X) (hxs : xs ∈ F) (hy : y ∈ F) (hyB : ∀ j, G y j ≤ B j)
    (hmin : ∀ x ∈ F, ∑ j, lam j * G xs j ≤ ∑ j, lam j * G x j)
    (hGfeas : feasibleBudget (G xs)) :
    ∑ j, lam j * G xs j ≤ ∑ j, lam j * B j ∧ G xs = B := by
  have h1 : ∑ j, lam j * G xs j ≤ ∑ j, lam j * B j :=
    (hmin y hy).trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hyB j) (hlam j))
  refine ⟨h1, ?_⟩
  by_contra hne
  have := hsep (G xs) hGfeas hne
  linarith
