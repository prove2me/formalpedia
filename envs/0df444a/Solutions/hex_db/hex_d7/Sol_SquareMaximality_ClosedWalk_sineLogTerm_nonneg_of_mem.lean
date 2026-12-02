-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.sineLogTerm_nonneg_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:15:58.64898+00:00
-- url     : https://prove2.me/submissions/cc5bd9f6-3f89-4aed-842f-d7a426ad0ea7

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Theorems.hex_70.hex_d2.Thm_SquareMaximality_ClosedWalk_normalizedCentralBinom_nonneg

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    0 ≤ sineLogTerm n θ := by
  unfold sineLogTerm centralLogTerm
  have hsin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
      (hθ.2.trans (by nlinarith [Real.pi_pos]))
  exact mul_nonneg
    (div_nonneg (normalizedCentralBinom_nonneg _) (by positivity))
    (pow_nonneg hsin _)
end SquareMaximality.ClosedWalk
