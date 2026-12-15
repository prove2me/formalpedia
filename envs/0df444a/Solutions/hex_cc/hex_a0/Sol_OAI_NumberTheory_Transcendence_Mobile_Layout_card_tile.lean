-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.card_tile
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:39:36.630705+00:00
-- url     : https://prove2.me/submissions/d8a48ab2-7d0f-4a6a-ae72-157fcbcfc348

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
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
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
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
import Definitions.hex_71.hex_c8.Def_OAIQ840LP003
import Definitions.hex_08.hex_9f.Def_OAIQ840LP004

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Carry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instGroup _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instInv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instMul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instOne _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Carries

Recipes use lifts of residue classes modulo the level `n`. If a
coordinate changes by a short amount, its least nonnegative lift
will usually change by that amount; below we make this quantitative
by an elementary summation along a permutation. We also use a faster
sawtooth to trade off frequency of exceptions for smaller amplitude.
This requires no extra arithmetic on the level.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

/-! ## Vector estimates and lifts of labels -/

open Matrix
open Real (exp log)
open MatrixApprox

variable {B : Type} {r s : ℝ}

namespace Layout

variable {n : ℕ}

variable [NeZero n]

variable {e : Layout}

lemma card_box (hr : 0 ≤ r) : (Fintype.card (Box r) : ℝ) ≤ exp (r + 5) := by
  have h1 : 0 ≤ ⌈exp r⌉ := by positivity
  rw [Fintype.card_coe, ← Int.cast_natCast (R := ℝ),
    Int.card_Icc_of_le _ _ (by omega), Real.exp_add]
  push_cast
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 5) (Real.exp_pos r).le
  linarith [Int.ceil_lt_add_one (exp r), Real.one_le_exp hr]

lemma card_carry (e : Layout) : (Fintype.card e.Carry : ℝ) ≤ exp (5 * e.s + 5) :=
  card_box (by positivity)

lemma card_tile_oai (e : Layout) (hr : 0 ≤ r) :
    (Fintype.card (e.Tile r) : ℝ) ≤
      exp (((Fintype.card e.B : ℝ)^2 + Fintype.card e.B) * (r+5) + (5 * e.s + 5)) := by
  apply le_trans (Nat.cast_le.mpr (Fintype.card_le_of_injective _ (tileEmb e r).injective))
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_prod,
    Nat.cast_mul, Nat.cast_pow, Real.exp_add, sq, ← Nat.cast_mul, ← Nat.cast_add,
    Real.exp_nat_mul]
  gcongr
  · exact card_box hr
  · exact card_carry _

end Layout

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.card_tile_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.card_tile_oai
