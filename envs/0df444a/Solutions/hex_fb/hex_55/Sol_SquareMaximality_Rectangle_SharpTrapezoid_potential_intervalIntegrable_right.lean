-- Prove2me | solution 1 for SquareMaximality.Rectangle.SharpTrapezoid.potential_intervalIntegrable_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:08:10.340996+00:00
-- url     : https://prove2.me/submissions/575e9d5a-f44b-4d50-b344-c52bc8332b31

import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.SharpTrapezoid
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid Entropy
namespace SquareMaximality.Rectangle.SharpTrapezoid
theorem _root_.solution (x : ℝ) :
    IntervalIntegrable (potential x) volume (0 : ℝ) 1 := by
  have hanalytic : AnalyticOnNhd ℝ
      (fun y : ℝ =>
        2 - Real.cos (Real.pi * x) - Real.cos (Real.pi * y))
      (uIcc (0 : ℝ) 1) := fun _ _ => by fun_prop
  have hlog := hanalytic.meromorphicOn.intervalIntegrable_log
  change IntervalIntegrable
    (fun y : ℝ => Real.log
      (2 - Real.cos (Real.pi * x) - Real.cos (Real.pi * y)))
    volume 0 1
  simpa only [Function.comp_def] using hlog
end SquareMaximality.Rectangle.SharpTrapezoid
