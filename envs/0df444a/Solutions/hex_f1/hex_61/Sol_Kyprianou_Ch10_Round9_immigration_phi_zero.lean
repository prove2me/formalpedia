-- Prove2me | solution 1 for Kyprianou.Ch10.Round9.immigration_phi_zero
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T14:32:53.576134+00:00
-- url     : https://prove2.me/submissions/292b720b-1dab-4786-8f5a-0028acdc5393

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The complete immigration mechanism vanishes at the zero parameter. -/
theorem solution :
    ∀ (B : Kyprianou.Ch10.Immigration.Parameters),
      Kyprianou.Ch10.Immigration.phi B 0 = 0 := by
  intro B
  have hker : ∀ z : ℝ≥0, Kyprianou.Ch10.Immigration.kernel 0 z = 0 := by
    intro z
    simp [Kyprianou.Ch10.Immigration.kernel]
  unfold Kyprianou.Ch10.Immigration.phi
  simp only [hker]
  simp [MeasureTheory.lintegral_zero]
