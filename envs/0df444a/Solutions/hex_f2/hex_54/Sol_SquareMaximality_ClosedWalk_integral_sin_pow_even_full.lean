-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.integral_sin_pow_even_full
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:16:20.10446+00:00
-- url     : https://prove2.me/submissions/08381b41-89d4-4ea4-a1a4-8d36d61d374c

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Theorems.hex_45.hex_33.Thm_SquareMaximality_ClosedWalk_wallisProduct_eq_normalizedCentralBinom

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (n : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * n)) =
      Real.pi * normalizedCentralBinom n := by
  rw [integral_sin_pow_even,
    wallisProduct_eq_normalizedCentralBinom]
end SquareMaximality.ClosedWalk
