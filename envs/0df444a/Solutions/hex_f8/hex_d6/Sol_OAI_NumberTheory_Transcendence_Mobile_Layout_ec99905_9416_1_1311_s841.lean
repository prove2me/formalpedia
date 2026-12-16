-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1311_s841
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T13:43:44.722267+00:00
-- url     : https://prove2.me/submissions/14d7fadb-5ab8-4b00-ba12-837871363027
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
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
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_1c.hex_2c.Def_OAIQ841OZ012
import Theorems.hex_66.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s841
import Theorems.hex_c6.hex_35.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_921_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable (e : Layout) [Big e]

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

private theorem ec99905_9416_1_812 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 23200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 23200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 23200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a)

private theorem ec99905_9416_1_925 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a) ec99905_9416_1_133 (ec99905_9416_1_583 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_812 e a ec99905_9416_1_133 ec99905_9416_1_262 (ec99905_9416_1_583 e a) (ec99905_9416_1_921_s841 e a)

private theorem ec99905_9416_1_928 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a) ec99905_9416_1_67 (ec99905_9416_1_518 e a) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_812 e a ec99905_9416_1_67 (ec99905_9416_1_29 e) (ec99905_9416_1_518 e a) (ec99905_9416_1_925 e a)

private theorem ec99905_9416_1_931 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a) ec99905_9416_1_44 (ec99905_9416_1_464 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_812 e a ec99905_9416_1_44 (ec99905_9416_1_0 a) (ec99905_9416_1_464 e) (ec99905_9416_1_928 e a)

private theorem ec99905_9416_1_936 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a) ec99905_9416_1_20 (ec99905_9416_1_361 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_812 e a ec99905_9416_1_20 ec99905_9416_1_63 (ec99905_9416_1_361 e) (ec99905_9416_1_931 e a)

private theorem ec99905_9416_1_1261 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a) ec99905_9416_1_20 (ec99905_9416_1_361 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_936 e a

private theorem ec99905_9416_1_1311_s841_oai :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 23200) ec99905_9416_1_265 (ec99905_9416_1_802 e a) ec99905_9416_1_20 (ec99905_9416_1_361 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (a : Real) ↦ ec99905_9416_1_1261 e a

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1311_s841_oai := @OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_1311_s841_oai
