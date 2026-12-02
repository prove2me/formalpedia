-- Prove2me | solution 1 for SquareMaximality.Rectangle.SharpTrapezoid.sharpTrapezoidFormula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:28:25.010872+00:00
-- url     : https://prove2.me/submissions/b106cd5e-a5af-4667-bb31-77c873cc36df

import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Theorems.hex_c3.hex_d7.Thm_SquareMaximality_Rectangle_SharpTrapezoid_integral_gridPotentialSum_eq
import Theorems.hex_a9.hex_df.Thm_SquareMaximality_Rectangle_SharpTrapezoid_gridKernelSum_eq_C_add_alpha
import Theorems.hex_56.hex_b5.Thm_SquareMaximality_Rectangle_SharpTrapezoid_gridKernelSum_eq_log_two_add_integral

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.SharpTrapezoid
open Set MeasureTheory
open scoped Interval
open Concrete Kernel Trapezoid Entropy
namespace SquareMaximality.Rectangle.SharpTrapezoid
theorem _root_.solution : Trapezoid.SharpTrapezoidFormula where
  formula := by
    intro a ha
    have haRne : (a : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
    rw [trapezoid, ← gridKernelSum_eq_C_add_alpha]
    rw [gridKernelSum_eq_log_two_add_integral ha,
      integral_gridPotentialSum_eq ha]
    field_simp [haRne]
    ring
end SquareMaximality.Rectangle.SharpTrapezoid
