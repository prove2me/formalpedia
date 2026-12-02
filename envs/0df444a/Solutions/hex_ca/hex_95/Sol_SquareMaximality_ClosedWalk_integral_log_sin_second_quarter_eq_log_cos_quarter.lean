-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.integral_log_sin_second_quarter_eq_log_cos_quarter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:17:23.838152+00:00
-- url     : https://prove2.me/submissions/50e8ee37-2944-4602-8423-a7c6874a05ac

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
theorem _root_.solution :
    (∫ θ in Real.pi / 4..Real.pi / 2, Real.log (Real.sin θ)) =
      ∫ u in (0 : ℝ)..Real.pi / 4, Real.log (Real.cos u) := by
  calc
    (∫ θ in Real.pi / 4..Real.pi / 2, Real.log (Real.sin θ)) =
        ∫ θ in Real.pi / 4..Real.pi / 2,
          Real.log (Real.cos (Real.pi / 2 - θ)) := by
      apply intervalIntegral.integral_congr
      intro θ _hθ
      change Real.log (Real.sin θ) =
        Real.log (Real.cos (Real.pi / 2 - θ))
      rw [Real.cos_pi_div_two_sub]
    _ = ∫ u in (0 : ℝ)..Real.pi / 4, Real.log (Real.cos u) := by
      rw [intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => Real.log (Real.cos u)) (Real.pi / 2)]
      congr 1 <;> ring
end SquareMaximality.ClosedWalk
