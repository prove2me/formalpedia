-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Scale.log_N_le_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:23:24.582496+00:00
-- url     : https://prove2.me/submissions/1222670e-6b3a-4f8a-82a2-d6f9758d37fc

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_7b.hex_fd.Def_OAIQ842AE000

section
-- module Solutions.OAIQ842AE.ABC_ScaleBounds
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic bounds for scale parameters
-/

section
namespace OAI.NumberTheory.ABC.Scale

variable (σ : Scale)

theorem S_pos : 0 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS
theorem S_gt_one : 1 < σ.S := lt_of_lt_of_le (by norm_num) σ.hS

theorem B_pos : 0 < σ.B := pow_pos σ.S_pos _

end OAI.NumberTheory.ABC.Scale
end
end

section
-- module Solutions.OAIQ842AE.ABC_ScaleLogs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Log bounds for scale parameters. -/

namespace OAI.NumberTheory.ABC.Scale

open Real (exp log)

private lemma ceil_exp_le {x : ℝ} (hx : 0 ≤ x) :
    (⌈exp x⌉₊ : ℝ) ≤ 2 * exp x :=
  Nat.ceil_le_two_mul (le_trans (by norm_num) (Real.one_le_exp hx))

private lemma log_ceil_exp_le {x : ℝ} (hx : 0 ≤ x) :
    log ⌈exp x⌉₊ ≤ 1 + x := by
  rw [Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (Real.exp_pos x))),
    Real.exp_add]
  refine (ceil_exp_le hx).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos x).le)
  exact le_trans (by norm_num) (Real.add_one_le_exp 1)

section

variable (σ : Scale)

lemma one_le_S : 1 ≤ σ.S := σ.S_gt_one.le
lemma one_le_B : 1 ≤ σ.B := one_le_pow₀ σ.one_le_S
lemma one_le_nB : 1 ≤ σ.n * σ.B :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast σ.hn) σ.one_le_B

lemma log_N_le_q842_oai : log σ.N ≤ 1001 * σ.n * σ.B := by
  refine (log_ceil_exp_le (mul_nonneg (by positivity) σ.B_pos.le)).trans ?_
  linarith only [σ.one_le_nB]

end

end OAI.NumberTheory.ABC.Scale
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Scale.log_N_le_q842_oai := @OAI.NumberTheory.ABC.Scale.log_N_le_q842_oai
