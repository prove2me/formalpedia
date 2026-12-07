-- Prove2me | solution 2 for PI.EF.Rect.mem_rectClosed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:12:07.338037+00:00
-- url     : https://prove2.me/submissions/95275645-68a4-4c68-acda-78ab3e14a531

import Mathlib
import Definitions.hex_2f.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_RectIntEqZeroOfDifferentiableOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.EF PI.EF.Rect
open Complex MeasureTheory intervalIntegral Set Filter Topology Real
theorem solution {z w s : ℂ} :
    s ∈ rectClosed z w ↔ (z.re ≤ s.re ∧ s.re ≤ w.re) ∧ (z.im ≤ s.im ∧ s.im ≤ w.im) := by 
  exact Iff.rfl
