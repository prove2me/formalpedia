-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.reciprocalValues_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:19:32.454331+00:00
-- url     : https://prove2.me/submissions/d07d98b3-f5e8-472b-8c39-87292a5e2c0f

import Definitions.hex_6c.hex_44.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpReciprocal
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_b1.hex_33.Def_HlawkaSchatten_DiagonalConstruction_CyclicWitness
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Theorems.hex_97.hex_57.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_cyclicA_pos
import Theorems.hex_7f.hex_fa.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_cyclic_pairGapSum
import Theorems.hex_6a.hex_78.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_cyclic_tripleGap
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The zero-total cyclic trial has positive equal gaps and quotient one. -/
theorem _root_.solution {p : ℝ} (hp : 1 < p) : (reciprocalValues p).Nonempty := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hA : 0 < _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p 2 := cyclicA_pos (by norm_num)
  have hB : _root_.HlawkaSchatten.DiagonalConstruction.cyclicB p 2 = _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p 2 := by norm_num [_root_.HlawkaSchatten.DiagonalConstruction.cyclicB, _root_.HlawkaSchatten.DiagonalConstruction.cyclicA, add_comm]
  have ht : _root_.HlawkaSchatten.tripleGap (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicX 2) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicY 2) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicZ 2) = 3 * _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p 2 := by
    rw [cyclic_tripleGap hp0 (by norm_num)]
    norm_num
  have hd : _root_.HlawkaSchatten.pairGapSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicX 2) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicY 2) (_root_.HlawkaSchatten.DiagonalConstruction.cyclicZ 2) = 3 * _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p 2 := by
    rw [cyclic_pairGapSum (by norm_num), hB]
    ring
  refine ⟨1, _root_.HlawkaSchatten.DiagonalConstruction.cyclicX 2, _root_.HlawkaSchatten.DiagonalConstruction.cyclicY 2, _root_.HlawkaSchatten.DiagonalConstruction.cyclicZ 2, ?_, ?_⟩
  · rw [ht]
    positivity
  · rw [gapQuotient, hd, ht, div_self (by positivity)]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
