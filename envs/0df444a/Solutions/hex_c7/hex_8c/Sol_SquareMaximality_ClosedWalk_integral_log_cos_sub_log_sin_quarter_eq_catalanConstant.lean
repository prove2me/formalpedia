-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.integral_log_cos_sub_log_sin_quarter_eq_catalanConstant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:24:00.651902+00:00
-- url     : https://prove2.me/submissions/76f70a46-ac33-4bcc-9bf6-fb79e2aa3735

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Theorems.hex_81.hex_1b.Thm_SquareMaximality_ClosedWalk_neg_integral_log_tan_quarter_eq_catalanConstant
import Theorems.hex_f6.hex_44.Thm_SquareMaximality_ClosedWalk_integral_log_tan_quarter_eq_log_sin_sub_log_cos

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution :
    (∫ θ in (0 : ℝ)..Real.pi / 4, Real.log (Real.cos θ)) -
        (∫ θ in (0 : ℝ)..Real.pi / 4, Real.log (Real.sin θ)) =
      catalanConstant := by
  rw [← neg_sub,
    ← integral_log_tan_quarter_eq_log_sin_sub_log_cos,
    neg_integral_log_tan_quarter_eq_catalanConstant]
end SquareMaximality.ClosedWalk
