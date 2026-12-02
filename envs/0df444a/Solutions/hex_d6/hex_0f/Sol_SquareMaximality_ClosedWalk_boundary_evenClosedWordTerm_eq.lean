-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.boundary_evenClosedWordTerm_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:13:10.067555+00:00
-- url     : https://prove2.me/submissions/d69a774c-b2ba-4412-a675-60595af554a8

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Theorems.hex_3c.hex_8e.Thm_SquareMaximality_ClosedWalk_closedWordCount_even


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (a : ℕ) :
    Boundary.evenClosedWordTerm a =
      normalizedCentralBinom (a + 1) ^ 2 / (2 * (a + 1 : ℝ)) := by
  unfold Boundary.evenClosedWordTerm normalizedCentralBinom
  rw [closedWordCount_even, ← Nat.centralBinom_eq_two_mul_choose]
  have hpow : (4 : ℝ) ^ (2 * (a + 1)) = ((4 : ℝ) ^ (a + 1)) ^ 2 := by
    rw [show 2 * (a + 1) = (a + 1) * 2 by omega, pow_mul]
  push_cast
  rw [hpow]
  field_simp
end SquareMaximality.ClosedWalk
