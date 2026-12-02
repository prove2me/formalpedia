-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.centralLogClosedForm_sin_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:15:36.308157+00:00
-- url     : https://prove2.me/submissions/2bd77b01-3a4f-4d41-bfbe-0924af2edab7

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    centralLogClosedForm (Real.sin θ ^ 2) =
      -4 * Real.log (Real.cos (θ / 2)) := by
  have hlow : -(Real.pi / 2) ≤ θ := by
    nlinarith [hθ.1, Real.pi_pos]
  have hsqrt : Real.sqrt (1 - Real.sin θ ^ 2) = Real.cos θ := by
    exact (Real.cos_eq_sqrt_one_sub_sin_sq hlow hθ.2).symm
  have hhalf : (1 + Real.cos θ) / 2 = Real.cos (θ / 2) ^ 2 := by
    rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
    ring_nf
  have hcospos : 0 < Real.cos (θ / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> nlinarith [hθ.1, hθ.2, Real.pi_pos]
  unfold centralLogClosedForm
  rw [hsqrt, hhalf, Real.log_pow]
  ring
end SquareMaximality.ClosedWalk
