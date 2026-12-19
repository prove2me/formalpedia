-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.powerGradient_mul_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T08:53:58.668435+00:00
-- url     : https://prove2.me/submissions/59c8f52b-4bab-4ace-9aab-a21086efbe16

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.Compact
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Definitions.hex_1b.hex_9c.Def_HlawkaSchatten_ScalarBregman

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus

open HlawkaDiagonal_v1.HlawkaSchatten
open Filter
open scoped Topology
/-- The normalized power gradient has degree `p - 1`. -/
theorem solution (p x : ℝ) {c : ℝ} (hc : 0 < c) :
    _root_.HlawkaSchatten.powerGradient p (c * x) = c ^ (p - 1) * _root_.HlawkaSchatten.powerGradient p x := by
  have hpow : c ^ (p - 1) = c ^ (p - 2) * c := by
    calc
      c ^ (p - 1) = c ^ ((p - 2) + 1) := by congr 1; ring
      _ = c ^ (p - 2) * c ^ (1 : ℝ) := Real.rpow_add hc _ _
      _ = c ^ (p - 2) * c := by rw [Real.rpow_one]
  simp only [_root_.HlawkaSchatten.powerGradient, abs_mul, abs_of_pos hc,
    Real.mul_rpow hc.le (abs_nonneg x), hpow]
  ring
