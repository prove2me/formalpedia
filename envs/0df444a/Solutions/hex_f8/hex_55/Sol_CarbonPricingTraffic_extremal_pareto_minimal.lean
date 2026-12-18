-- Prove2me | solution 1 for CarbonPricingTraffic.extremal_pareto_minimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:21:05.724327+00:00
-- url     : https://prove2.me/submissions/3a693398-fb31-46a3-b695-52f2ad4224a6

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] (g : J → N.Flow → N.Flow)
    (B : J → ℝ) :
    (N.BudgetFeasible g B → ∀ B' : J → ℝ, B ≤ B' → N.BudgetFeasible g B') ∧
    (N.Extremal g B → N.ParetoMinimal g B) := by
  have hup : ∀ B₀ : J → ℝ, N.BudgetFeasible g B₀ → ∀ B' : J → ℝ, B₀ ≤ B' → N.BudgetFeasible g B' := by
    rintro B₀ ⟨h0, x, hx, hR⟩ B' hle
    exact ⟨fun j => (h0 j).trans (hle j), x, hx, fun j => (hR j).trans (hle j)⟩
  refine ⟨hup B, fun ⟨hBf, hext⟩ => ⟨hBf, fun B' hB' hle => ?_⟩⟩
  by_contra hne
  set B₂ : J → ℝ := fun j => 2 * B j - B' j with hB₂
  have hB₂ge : B ≤ B₂ := fun j => by
    simp only [hB₂]; linarith [hle j]
  have hB₂f := hup B hBf B₂ hB₂ge
  have hne2 : B' ≠ B₂ := by
    intro h
    apply hne
    funext j
    have := congrFun h j
    simp only [hB₂] at this
    linarith
  apply hext B' B₂ (1 / 2) hB' hB₂f hne2 (by norm_num) (by norm_num)
  funext j
  simp only [hB₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
