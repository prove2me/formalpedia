-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_mechanism_psi_zero
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T05:56:45.56491+00:00
-- url     : https://prove2.me/submissions/5dc13637-5272-4d6f-985d-2a5b559d3c0e

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal

theorem solution :
    ∀ (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.Mechanism.psi T 0 = -(T.killing : ℝ) := by
  intro T
  have hz : (fun z : ℝ≥0 => Kyprianou.Ch10.Mechanism.jumpIntegrand 0 z) = (0 : ℝ≥0 → ℝ) := by
    funext z
    simp only [Kyprianou.Ch10.Mechanism.jumpIntegrand]
    split <;> simp
  have hI : (∫ z : ℝ≥0, Kyprianou.Ch10.Mechanism.jumpIntegrand 0 z ∂ T.jumps) = 0 := by
    rw [hz]
    simp
  simp [Kyprianou.Ch10.Mechanism.psi, hI]
