-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_3_2_strictly_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:54:45.0924+00:00
-- url     : https://prove2.me/submissions/e11af139-a7f1-468d-a8ac-5fb7ecae8167

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_8e.hex_4b.Thm_CarbonPricingTraffic_theorem_3_2
import Theorems.hex_cb.hex_15.Thm_CarbonPricingTraffic_section_4_3_strictly_monotone_equilibrium_map

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) (B : J → ℝ) (hB : N.BudgetFeasible (Inst.constExt g0) B) :
    N.StrictlyImplementable τ (Inst.constExt g0) B := by
  obtain ⟨hB0, x, ⟨l, hl0, hx⟩, hxB⟩ := theorem_3_2 N τ hτ g0 B hB
  obtain ⟨xf, hWE, -⟩ := (section_4_3_strictly_monotone_equilibrium_map N τ hτ hsm g0).1
  refine ⟨hB0, l, hl0, ⟨x, hx, hxB⟩, fun y hy => ?_⟩
  have h1 : x = xf l := by have := hx; rw [hWE] at this; exact this
  have h2 : y = xf l := by have := hy; rw [hWE] at this; exact this
  rw [h2, ← h1]
  exact hxB
