-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_grey_anchor
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T05:56:45.597903+00:00
-- url     : https://prove2.me/submissions/7e7b76f9-7a75-409e-8353-dca4e565bff7

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem solution :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.reciprocalAbsMechanism T 0 = ⊤ ↔ T.killing = 0 := by
  intro T
  have hz : (fun z : ℝ≥0 => Kyprianou.Ch10.Mechanism.jumpIntegrand 0 z) = (0 : ℝ≥0 → ℝ) := by
    funext z
    simp only [Kyprianou.Ch10.Mechanism.jumpIntegrand]
    split <;> simp
  have hI : (∫ z : ℝ≥0, Kyprianou.Ch10.Mechanism.jumpIntegrand 0 z ∂ T.jumps) = 0 := by
    rw [hz]
    simp
  have h0 : Kyprianou.Ch10.Mechanism.psi T 0 = -(T.killing : ℝ) := by
    simp [Kyprianou.Ch10.Mechanism.psi, hI]
  by_cases hk : T.killing = 0
  · have hp : Kyprianou.Ch10.Mechanism.psi T 0 = 0 := by
      rw [h0]
      simp [hk]
    simp [Kyprianou.Ch10.reciprocalAbsMechanism, hp, hk]
  · have hn : Kyprianou.Ch10.Mechanism.psi T 0 ≠ 0 := by
      rw [h0]
      simp [hk]
    simp [Kyprianou.Ch10.reciprocalAbsMechanism, hn, hk]
