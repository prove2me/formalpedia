-- Prove2me | solution 1 for MIPRE.QLD.errSmall_qldErr
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-17T09:29:28.358007+00:00
-- url     : https://prove2.me/submissions/aa96a9ee-2e53-4b75-9f0e-b7ed1c2c4258

/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Background/QLD/QLDError.lean (solution of MIPRE.QLD.errSmall_qldErr);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Lean.Elab.Tactic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Opposite
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Center
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.Group.Invertible.Basic
import Mathlib.Algebra.Group.Invertible.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Opposite
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Subsemigroup.Defs
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Commute
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.GroupWithZero.Invertible
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Module.Torsion.Pi
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.NoZeroSMulDivisors.Basic
import Mathlib.Algebra.NoZeroSMulDivisors.Defs
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Opposites
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.IsBotOne
import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.NatCast
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Nonneg.Basic
import Mathlib.Algebra.Order.Nonneg.Module
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Algebra.Order.Sub.Defs
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.Subsemiring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.Star.Module
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Cone.Closure
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Real.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Countable.Defs
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.ENNReal.Operations
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Embedding
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.FunLike.IsApply
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.NNReal.Star
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Commute
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Operations
import Mathlib.Data.Set.Restrict
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Sigma.Basic
import Mathlib.Data.Subtype
import Mathlib.Data.ULift
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.IsEmpty.Basic
import Mathlib.Logic.IsEmpty.Defs
import Mathlib.Logic.Nonempty
import Mathlib.Logic.Nontrivial.Defs
import Mathlib.Logic.Pairwise
import Mathlib.Logic.Unique
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.MeasureTheory.OuterMeasure.Defs
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Extr
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.MinMax
import Mathlib.Order.Monotone.Defs
import Mathlib.Order.Nat
import Mathlib.Order.Notation
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Attr.Register
import Mathlib.Tactic.CancelDenoms.Core
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FieldSimp.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.Linarith.Preprocessing
import Mathlib.Tactic.LinearCombination.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.Eq
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.Common
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Star
import Mathlib.Topology.Algebra.Star.Real
import Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Topology.Bases
import Mathlib.Topology.Basic
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Closure
import Mathlib.Topology.Constructions
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousMap.ContinuousSqrt
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.Real
import Mathlib.Topology.UnitInterval
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_d4.hex_db.Def_MIPRE_Foundations_Distances
import Definitions.hex_d9.hex_5d.Def_MIPRE_Background_LIDT_Game
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_92.hex_c1.Def_MIPRE_Foundations_CL_Canonical
import Definitions.hex_a4.hex_49.Def_MIPRE_Background_LIDT_CLGame
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_44.hex_8e.Def_MIPRE_Foundations_Closeness
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_08.hex_11.Def_MIPRE_Foundations_OpBound
import Definitions.hex_5a.hex_a0.Def_MIPRE_Foundations_OpBound_B
import Definitions.hex_66.hex_0b.Def_MIPRE_Foundations_StateDistance
import Definitions.hex_06.hex_9d.Def_MIPRE_Foundations_StateDistance_B
import Definitions.hex_22.hex_57.Def_MIPRE_Foundations_POVMValue
import Definitions.hex_6f.hex_54.Def_MIPRE_Foundations_Sign
import Definitions.hex_88.hex_14.Def_MIPRE_Foundations_CrossConsistency
import Definitions.hex_26.hex_fb.Def_MIPRE_Foundations_CrossConsistency_B
import Definitions.hex_11.hex_4a.Def_MIPRE_Foundations_PVM
import Definitions.hex_f7.hex_ce.Def_MIPRE_Foundations_PVM_B
import Definitions.hex_39.hex_6c.Def_MIPRE_Foundations_Commutation
import Definitions.hex_98.hex_26.Def_MIPRE_Foundations_Dilation
import Definitions.hex_8b.hex_2e.Def_MIPRE_Foundations_Expanded
import Definitions.hex_65.hex_e6.Def_MIPRE_Foundations_LowDegree_SchwartzZippel
import Definitions.hex_c1.hex_af.Def_MIPRE_Foundations_LowDegree_Anticomm
import Definitions.hex_19.hex_15.Def_MIPRE_Foundations_Weyl
import Definitions.hex_20.hex_9a.Def_MIPRE_Foundations_Parseval
import Definitions.hex_c6.hex_1c.Def_MIPRE_Foundations_Linearity
import Definitions.hex_d3.hex_02.Def_MIPRE_Foundations_Sandwich
import Definitions.hex_a6.hex_42.Def_MIPRE_Foundations_Pasting
import Definitions.hex_0d.hex_25.Def_MIPRE_Foundations_POVMMix
import Definitions.hex_e8.hex_5c.Def_MIPRE_Foundations_POVMMix_B
import Definitions.hex_96.hex_6d.Def_MIPRE_Foundations_GameAdapt
import Definitions.hex_98.hex_c7.Def_MIPRE_Foundations_RegisterReindex
import Definitions.hex_eb.hex_bf.Def_MIPRE_Foundations_RegisterReindex_B
import Definitions.hex_f4.hex_a8.Def_MIPRE_Background_LIDT_Adapter_Geometry
import Definitions.hex_48.hex_9a.Def_MIPRE_Foundations_LowDegree_LineRestrict
import Definitions.hex_ac.hex_23.Def_MIPRE_Background_LIDT_Coefficients
import Definitions.hex_4d.hex_b6.Def_MIPRE_Background_LIDT_Coefficients_B
import Definitions.hex_d3.hex_f5.Def_MIPRE_Background_LIDT_Adapter_Seeds
import Definitions.hex_eb.hex_56.Def_MIPRE_Background_LIDT_Adapter_Reparam
import Definitions.hex_cd.hex_70.Def_MIPRE_Background_LIDT_Adapter_Parameters
import Definitions.hex_e2.hex_e5.Def_MIPRE_Background_LIDT_Adapter_Strategy
import Definitions.hex_0c.hex_b4.Def_MIPRE_Background_LIDT_Adapter_Weights
import Definitions.hex_db.hex_56.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_ParametersBase
import Definitions.hex_61.hex_cb.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_AxisParallelLine
import Definitions.hex_5c.hex_ef.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_DiagonalLine
import Definitions.hex_a8.hex_6d.Def_MIPRE_Background_LIDT_Bridge_Field
import Definitions.hex_98.hex_93.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_LinePolynomials
import Definitions.hex_a4.hex_ae.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_LowDegreePolynomial
import Definitions.hex_84.hex_df.Def_MIPRE_Background_LIDT_Bridge_Polynomial
import Definitions.hex_43.hex_65.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_Basic
import Definitions.hex_0e.hex_c3.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_Order
import Definitions.hex_b9.hex_88.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_TracePairing
import Definitions.hex_6d.hex_44.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_BlockDiagonal
import Definitions.hex_eb.hex_88.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteMatrix_NormalizedTrace
import Definitions.hex_89.hex_10.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_Distribution
import Definitions.hex_f1.hex_ff.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_QuantumState
import Definitions.hex_6a.hex_43.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_SubMeasurementCore
import Definitions.hex_9e.hex_70.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_OperatorExpectations
import Definitions.hex_6b.hex_aa.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_SubMeasurementFamilies
import Definitions.hex_53.hex_87.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_ParametersFiniteAnswers
import Definitions.hex_8c.hex_40.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_PMFAverages
import Definitions.hex_d5.hex_ef.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_OpFamily
import Definitions.hex_ed.hex_19.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_Defs
import Definitions.hex_5a.hex_c7.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyCore
import Definitions.hex_f3.hex_d0.Def_MIPRE_Background_LIDT_Bridge_Measurement
import Definitions.hex_0d.hex_9b.Def_MIPRE_Background_LIDT_Bridge_Strategy
import Definitions.hex_db.hex_e8.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyRole_Core
import Definitions.hex_29.hex_b2.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyBiProj_DirectSum
import Definitions.hex_31.hex_27.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyBiProj_Measurements
import Definitions.hex_92.hex_a4.Def_MIPRE_Background_LIDT_Bridge_Value
import Definitions.hex_11.hex_bc.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Defs
import Definitions.hex_21.hex_0c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_MainTheorem_ScalarBounds_Definitions
import Definitions.hex_c4.hex_c0.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_MainTheorem_ScalarBounds_EnvelopeBounds
import Definitions.hex_62.hex_98.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_Measurement
import Definitions.hex_b0.hex_cd.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Defs
import Definitions.hex_67.hex_d5.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Statements
import Definitions.hex_43.hex_75.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_MeasurementLift
import Definitions.hex_29.hex_1b.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_Defs
import Definitions.hex_8a.hex_19.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_ComparisonCore
import Definitions.hex_0e.hex_c3.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_DistanceBounds
import Definitions.hex_34.hex_ab.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_ConsistencyBridges
import Definitions.hex_2f.hex_be.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichPrep_InnerProduct
import Definitions.hex_68.hex_4c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_SwitchSandwichMain_Completeness
import Definitions.hex_56.hex_23.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_BipartiteSelfConsistency_Core
import Definitions.hex_5f.hex_5a.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_CauchySchwarz
import Definitions.hex_73.hex_17.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Projectivization
import Definitions.hex_2f.hex_ca.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayer_Core
import Definitions.hex_df.hex_ff.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_CompletionTransfer
import Definitions.hex_20.hex_50.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_ProjectorONB
import Definitions.hex_01.hex_19.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayer_RankReduction_Sigma
import Definitions.hex_42.hex_f8.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayer_RankReduction_LowRank
import Definitions.hex_25.hex_46.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayer_QCompleteness
import Definitions.hex_0b.hex_f7.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayerIdentities_PositiveGram_Rows
import Definitions.hex_4f.hex_52.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayerIdentities_PositiveGram_Completion
import Definitions.hex_a6.hex_f5.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayerIdentities_LayerAlgebra
import Definitions.hex_c6.hex_68.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_QXPLayerIdentities_ProjectorApprox
import Definitions.hex_45.hex_ff.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_Completion
import Definitions.hex_ee.hex_85.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_Triangles_Core
import Definitions.hex_59.hex_79.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_ProjectivizationChain_Basic
import Definitions.hex_00.hex_fd.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_MainTheorem_SourceScalars
import Definitions.hex_44.hex_7d.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Basic_LinePolynomialEmbedding
import Definitions.hex_33.hex_4f.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyPolynomialFamilies
import Definitions.hex_df.hex_15.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Statements
import Definitions.hex_21.hex_7a.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyRole_Algebra
import Definitions.hex_f6.hex_51.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyFailures
import Definitions.hex_61.hex_80.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Defs_Core
import Definitions.hex_a3.hex_05.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Core
import Definitions.hex_0f.hex_50.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_CommutativityPoints_Defs
import Definitions.hex_97.hex_67.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Defs_Core
import Definitions.hex_a5.hex_c0.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Defs_Stability
import Definitions.hex_a3.hex_68.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Defs_Normalization
import Definitions.hex_94.hex_0b.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Scaffold_Core
import Definitions.hex_34.hex_a1.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Scaffold_Products
import Definitions.hex_f1.hex_48.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_CommutativityPoints_Approximation
import Definitions.hex_a1.hex_3e.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_EvaluatedSliceBounds_PhaseOneThree
import Definitions.hex_7d.hex_0b.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_EvaluatedSliceCommutation_Averages
import Definitions.hex_7e.hex_7c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Transport_EvaluationSpecialization
import Definitions.hex_84.hex_05.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Transport_Pullback
import Definitions.hex_09.hex_f1.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_Polynomials
import Definitions.hex_ba.hex_a5.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_PolynomialAgreement
import Definitions.hex_4a.hex_b0.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Averages
import Definitions.hex_5f.hex_72.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Machinery_Marginalization_Core
import Definitions.hex_f9.hex_c9.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Machinery_Marginalization_Y
import Definitions.hex_41.hex_43.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Machinery_Normalization
import Definitions.hex_ca.hex_74.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Bridges_Closeness
import Definitions.hex_36.hex_26.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_Bridges_QSDD
import Definitions.hex_8f.hex_1c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Transport_FullSlice_ZeroBounds
import Definitions.hex_ab.hex_ca.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Main_Auxiliary_HEvalTransport
import Definitions.hex_1d.hex_74.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_Main_Auxiliary_ScalarMarginalization
import Definitions.hex_6e.hex_cf.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_CommutativityPoints_SharedHelpers_SharedLine
import Definitions.hex_6d.hex_b5.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_CommutativityPoints_BridgeTheorems_DropBridges
import Definitions.hex_6e.hex_e4.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_GCommStability_Scalar_RawSecond
import Definitions.hex_aa.hex_eb.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_ScalarApproximation_PaperChainPhaseFive
import Definitions.hex_f5.hex_3e.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_GCommStability_Scalar_First
import Definitions.hex_79.hex_58.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_ScalarApproximation_ProcessedG_PhaseTwo
import Definitions.hex_ab.hex_8b.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Commutativity_ScalarApproximation_ProcessedG_MainChain
import Definitions.hex_af.hex_7a.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Defs_Tuples
import Definitions.hex_2e.hex_10.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Defs_Interpolation
import Definitions.hex_13.hex_98.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Defs_Families
import Definitions.hex_28.hex_b6.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Sandwich_Switcheroo
import Definitions.hex_9d.hex_ed.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Sandwich_GHatSandwich
import Definitions.hex_c3.hex_76.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Sandwich_PastedFamilies
import Definitions.hex_62.hex_fb.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Statements
import Definitions.hex_d5.hex_1d.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_SwitcherooSetup_Centers
import Definitions.hex_11.hex_38.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_SwitcherooSetup_Terms
import Definitions.hex_cb.hex_04.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_SwitcherooContraction_Split
import Definitions.hex_7d.hex_07.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_SwitcherooContraction_ScalarTerms
import Definitions.hex_a9.hex_f8.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_SwitcherooCompletion
import Definitions.hex_fe.hex_7d.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_CommutingWithG_Complete
import Definitions.hex_43.hex_be.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_GHatFacts
import Definitions.hex_f8.hex_52.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_Setup_Definitions
import Definitions.hex_7b.hex_79.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_Setup_StepLemmas_Split
import Definitions.hex_ed.hex_67.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_MoveChain_Base
import Definitions.hex_6a.hex_eb.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_MoveChain_Lifting
import Definitions.hex_79.hex_49.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_MoveChain_Chain
import Definitions.hex_b0.hex_b6.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_MoveChain_FlatChain
import Definitions.hex_71.hex_e2.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_CommuteGHalfSandwich_MoveChain_BackChain
import Definitions.hex_4c.hex_a2.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_TruncatedSums
import Definitions.hex_ec.hex_da.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_Weights
import Definitions.hex_30.hex_bb.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_Scalar
import Definitions.hex_e1.hex_97.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_FromHToG_Core_BernoulliTail
import Definitions.hex_92.hex_7f.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_FromHToG_Core_FactBundles
import Definitions.hex_02.hex_9d.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_FromHToG_MoveLemmas_Basic
import Definitions.hex_f9.hex_5b.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_FromHToG_AdjacentStages_StageA0M1
import Definitions.hex_29.hex_96.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_FromHToG_AdjacentStages_Chain_HalfSandwich
import Definitions.hex_18.hex_5d.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_FromHToG_AdjacentStages_Chain_FinalMove
import Definitions.hex_74.hex_6d.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_FromHToG_PaperBounds
import Definitions.hex_b4.hex_b2.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_MatrixChernoff
import Definitions.hex_a3.hex_d2.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LdSandwichLineOnePoint_EndpointEquivs
import Definitions.hex_7c.hex_05.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Core_LdGbcon
import Definitions.hex_0c.hex_c7.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LdSandwichLineOnePoint_Endpoint
import Definitions.hex_95.hex_4f.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LdSandwichLineOnePoint_PrefixMoved
import Definitions.hex_e3.hex_7c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LdSandwichLineOnePoint_CSSetup
import Definitions.hex_a3.hex_f8.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LineInterpolation_Core
import Definitions.hex_cb.hex_9c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LineInterpolation_BadLine
import Definitions.hex_62.hex_ad.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_LineInterpolation_BadMass
import Definitions.hex_b0.hex_c6.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_HBConsistency
import Definitions.hex_2d.hex_ec.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_HAConsistency
import Definitions.hex_a2.hex_21.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_DegreeZero
import Definitions.hex_e5.hex_bd.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_OverAllOutcomes_ErrorAndMass
import Definitions.hex_aa.hex_e6.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_OverAllOutcomes_NonglobalDecomposition
import Definitions.hex_4c.hex_5f.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_ComparisonLemmas_OverAllOutcomes_Final
import Definitions.hex_82.hex_83.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Pasting_Bernoulli_Final
import Definitions.hex_a6.hex_b2.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Operators
import Definitions.hex_ce.hex_b7.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_GlobalVariance_Defs_Families
import Definitions.hex_97.hex_cf.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Defs
import Definitions.hex_eb.hex_b6.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Statements
import Definitions.hex_26.hex_7c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_SpectralTruncation_ProjectiveNonMeasurement
import Definitions.hex_3d.hex_69.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_SpectralTruncation_Conversion
import Definitions.hex_a0.hex_12.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_LocalityPreservingRepair
import Definitions.hex_93.hex_18.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Orthonormalization_RestrictSome
import Definitions.hex_cf.hex_12.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MakingMeasurementsProjective_Orthonormalization
import Definitions.hex_e7.hex_fc.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_SelfConsistency_DataProcessing
import Definitions.hex_c1.hex_06.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Thresholds_Final
import Definitions.hex_b6.hex_8a.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_HelperCompleteness_InputSdp
import Definitions.hex_43.hex_00.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_HelperCompleteness_FiberBounds
import Definitions.hex_c2.hex_92.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_HelperCompleteness_Linearized
import Definitions.hex_06.hex_d4.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Defs_Fourier
import Definitions.hex_38.hex_47.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_MatrixRealization_Core
import Definitions.hex_3b.hex_99.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_MatrixRealization_TraceForms
import Definitions.hex_49.hex_bb.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_MatrixRealization_Base
import Definitions.hex_05.hex_e7.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_MatrixRealization_CanonicalPrimal
import Definitions.hex_55.hex_1e.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_MatrixRealization_Canonical
import Definitions.hex_8b.hex_9f.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_MatrixRealization_Canonical_Witness
import Definitions.hex_dd.hex_20.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_MatrixRealization_Canonical_Saturated
import Definitions.hex_a7.hex_46.Def_MIPRE_Background_LIDT_MIPStarRE_Quantum_FiniteConicDuality
import Definitions.hex_c8.hex_aa.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_MatrixRealization_Canonical_StrongDuality_Basic
import Definitions.hex_1a.hex_79.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_MatrixRealization_Canonical_StrongDuality_Separation
import Definitions.hex_37.hex_c8.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_SdpMatrixBridge
import Definitions.hex_ab.hex_26.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Theorems_Foundations
import Definitions.hex_5d.hex_d8.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Theorems_Matrix
import Definitions.hex_d6.hex_9d.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_ExpansionHypercubeGraph_Theorems_Results
import Definitions.hex_bd.hex_33.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_Averaging
import Definitions.hex_65.hex_14.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_Statements
import Definitions.hex_fe.hex_2c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_AlgebraicIdentity
import Definitions.hex_41.hex_fa.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_CollisionExpansion
import Definitions.hex_6a.hex_e6.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_SelfConsistencyTransport_PointLine
import Definitions.hex_30.hex_54.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_TransportChain_Core
import Definitions.hex_7c.hex_a4.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_SelfConsistencyTransportSum
import Definitions.hex_89.hex_00.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_GlobalVariance_Theorems_PolynomialSumBounds
import Definitions.hex_6f.hex_32.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_HelperCompleteness_Bracketed
import Definitions.hex_80.hex_61.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUDiagonalAndDefs_Selection
import Definitions.hex_5e.hex_8a.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUDiagonalAndDefs_Residual
import Definitions.hex_e0.hex_be.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUDiagonalAndDefs_ScalarChain
import Definitions.hex_49.hex_e0.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUStep12_Algebra
import Definitions.hex_57.hex_85.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUStep12_Raw
import Definitions.hex_c1.hex_41.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUStep12_Selected
import Definitions.hex_40.hex_7a.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUStep34AndTransfer_Factored
import Definitions.hex_8a.hex_66.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUStep34AndTransfer_Selected
import Definitions.hex_0e.hex_af.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUStep34AndTransfer_Variance
import Definitions.hex_b7.hex_45.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_HelperSSC_Core
import Definitions.hex_f5.hex_7f.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_HelperSSC_PostDeleteA
import Definitions.hex_ac.hex_0c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_AddInUPointConsistency
import Definitions.hex_b7.hex_6b.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_Results_SelfImprovementTop_Completeness
import Definitions.hex_e6.hex_10.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_SelfImprovement_Theorems_AddInUFullStatement
import Definitions.hex_91.hex_3c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_SelfImprovementAssembly_Core
import Definitions.hex_ef.hex_77.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_InductionParameterBounds_MainError
import Definitions.hex_62.hex_76.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_SelfImprovementAssembly_AnswerSlice
import Definitions.hex_dd.hex_80.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_RestrictedProbabilities_Base
import Definitions.hex_e4.hex_0e.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_RestrictedProbabilities_Axis
import Definitions.hex_13.hex_28.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_RestrictedProbabilities_Diagonal
import Definitions.hex_15.hex_02.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_RestrictedProbabilities_AnswerValued
import Definitions.hex_6e.hex_d3.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_StageDataConstructors
import Definitions.hex_c4.hex_7c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_AvgSliceErrors_Core
import Definitions.hex_f9.hex_2d.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_CommutativityPoints_AnswerTheorems
import Definitions.hex_f0.hex_ea.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_InductionParameterBounds_SelfImprovement
import Definitions.hex_b9.hex_92.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_MainInductionStep_Theorems_PastingAssembly_Successor
import Definitions.hex_9e.hex_ea.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_SchwartzZippelStep
import Definitions.hex_02.hex_49.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Preliminaries_ComparisonProjective
import Definitions.hex_f5.hex_08.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyBiProjRoleAverage_Core
import Definitions.hex_ac.hex_08.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_StrategyBiProjUnsymmetrization
import Definitions.hex_38.hex_3c.Def_MIPRE_Background_LIDT_MIPStarRE_LDT_Test_MainTheorem_SourceRoleRegister_Completion
import Definitions.hex_3a.hex_ba.Def_MIPRE_Background_LIDT_Bridge_Main
import Definitions.hex_a6.hex_08.Def_MIPRE_Background_LIDT_Adapter_Reduction
import Definitions.hex_e2.hex_c4.Def_MIPRE_Background_LIDT_BlockPoly
import Definitions.hex_bd.hex_3a.Def_MIPRE_Foundations_StrategyDilation
import Definitions.hex_31.hex_23.Def_MIPRE_LCS_Basic
import Definitions.hex_3c.hex_05.Def_MIPRE_LCS_Common
import Definitions.hex_bb.hex_08.Def_MIPRE_LCS_Measurement
import Definitions.hex_72.hex_95.Def_MIPRE_LCS_Observable
import Definitions.hex_79.hex_ba.Def_MIPRE_LCS_Strategy_ObservableToProjector
import Definitions.hex_0a.hex_36.Def_MIPRE_LCS_NonlocalGame
import Definitions.hex_f4.hex_df.Def_MIPRE_LCS_Pauli
import Definitions.hex_63.hex_d1.Def_MIPRE_LCS_MagicSquare_Strategy
import Definitions.hex_07.hex_e6.Def_MIPRE_LCS_MagicSquare_Game
import Definitions.hex_56.hex_5a.Def_MIPRE_Background_QLD_Game
import Definitions.hex_2f.hex_4a.Def_MIPRE_Foundations_WeylEPR
import Definitions.hex_a4.hex_4a.Def_MIPRE_Background_LIDT_Adapter_Value
import Definitions.hex_01.hex_d9.Def_MIPRE_Foundations_Swap
import Definitions.hex_57.hex_42.Def_MIPRE_Foundations_Introspection_ValueStability
import Definitions.hex_2b.hex_d1.Def_MIPRE_Background_QLD_Win
import Definitions.hex_21.hex_65.Def_MIPRE_Background_QLD_Anticomm
import Definitions.hex_d9.hex_fe.Def_MIPRE_Background_QLD_WinMS
import Definitions.hex_ae.hex_0d.Def_MIPRE_Background_Orthonormalization_Orthogonalization_Positivity
import Definitions.hex_eb.hex_d8.Def_MIPRE_Background_Orthonormalization_Orthogonalization_PhiNorm
import Definitions.hex_05.hex_76.Def_MIPRE_Background_Orthonormalization_Orthogonalization_IsometryData
import Definitions.hex_f4.hex_e2.Def_MIPRE_Background_Orthonormalization_Orthogonalization_Assembly
import Definitions.hex_7b.hex_c4.Def_MIPRE_Background_Orthonormalization_Orthogonalization_FinDim_JointDiag
import Definitions.hex_16.hex_38.Def_MIPRE_Background_Orthonormalization_Orthogonalization_FinDim_Blocks
import Definitions.hex_b7.hex_5a.Def_MIPRE_Background_Orthonormalization_Orthogonalization_FinDim_Main
import Definitions.hex_91.hex_e6.Def_MIPRE_Background_QLD_Ortho
import Definitions.hex_73.hex_6c.Def_MIPRE_Background_QLD_Consistency
import Definitions.hex_c2.hex_3a.Def_MIPRE_Background_QLD_Commutation
import Definitions.hex_f1.hex_8b.Def_MIPRE_Background_QLD_Expanded
import Definitions.hex_d6.hex_cd.Def_MIPRE_Background_QLD_Swap
import Definitions.hex_4f.hex_67.Def_MIPRE_Background_QLD_Combined
import Definitions.hex_95.hex_70.Def_MIPRE_Background_QLD_Lines
import Definitions.hex_b6.hex_9e.Def_MIPRE_Foundations_Blocks
import Definitions.hex_fd.hex_26.Def_MIPRE_Background_QLD_Padded
import Definitions.hex_e7.hex_08.Def_MIPRE_Background_QLD_Product
import Definitions.hex_6a.hex_42.Def_MIPRE_Background_QLD_Combine
import Definitions.hex_66.hex_ed.Def_MIPRE_Background_QLD_Legalize
import Definitions.hex_8d.hex_26.Def_MIPRE_Background_QLD_PaddedLines
import Definitions.hex_07.hex_4f.Def_MIPRE_Background_QLD_PaddedStrategy
import Definitions.hex_f3.hex_a9.Def_MIPRE_Background_QLD_Dummy
import Definitions.hex_34.hex_ae.Def_MIPRE_Background_QLD_Products
import Definitions.hex_9b.hex_3b.Def_MIPRE_Background_QLD_Linear
import Definitions.hex_85.hex_bd.Def_MIPRE_Background_QLD_Separate
import Definitions.hex_36.hex_af.Def_MIPRE_Background_QLD_Simul
import Definitions.hex_29.hex_15.Def_MIPRE_Background_QLD_Complete
import Definitions.hex_df.hex_fe.Def_MIPRE_Background_QLD_PauliBasis
import Definitions.hex_8e.hex_85.Def_MIPRE_Background_QLD_Multilinear
import Definitions.hex_46.hex_b2.Def_MIPRE_Background_QLD_ExactPauli
import Definitions.hex_b8.hex_9e.Def_MIPRE_Background_QLD_SwapUnitary
import Definitions.hex_c8.hex_e6.Def_MIPRE_Background_QLD_MTilde
import Definitions.hex_7d.hex_1c.Def_MIPRE_Background_QLD_Pulling
import Definitions.hex_b3.hex_a2.Def_MIPRE_Background_QLD_SwapMeasure
import Definitions.hex_02.hex_05.Def_MIPRE_Background_QLD_PaddedValue
import Definitions.hex_37.hex_15.Def_MIPRE_Background_LIDT_Adapter_Registers
import Definitions.hex_ab.hex_e4.Def_MIPRE_Background_QLD_PaddedLIDT
import Definitions.hex_ec.hex_ea.Def_MIPRE_Background_QLD_ChainProbe
import Definitions.hex_13.hex_7a.Def_MIPRE_Background_QLD_TwoPairs
import Definitions.hex_f8.hex_44.Def_MIPRE_Background_QLD_Mirror
import Definitions.hex_9d.hex_a9.Def_MIPRE_Background_QLD_SwapState
import Definitions.hex_f2.hex_cf.Def_MIPRE_Background_QLD_Chain
import Definitions.hex_9d.hex_a2.Def_MIPRE_Background_QLD_ChainAssembly
import Definitions.hex_c8.hex_f8.Def_MIPRE_Background_QLD_SelfCons
import Definitions.hex_9e.hex_6f.Def_MIPRE_Background_QLD_SwapItemOne
import Definitions.hex_45.hex_be.Def_MIPRE_Background_QLD_ErrorShape
import Definitions.hex_b3.hex_b7.Def_MIPRE_Background_QLD_SwapItemTwo
import Definitions.hex_5b.hex_4b.Def_MIPRE_Background_QLD_QLDError
import Theorems.hex_96.hex_39.Thm_MIPRE_QLD_ErrSmall_of_cases
import Theorems.hex_5d.hex_4e.Thm_MIPRE_QLD_deltaCL_four_mul_le
import Theorems.hex_cd.hex_01.Thm_MIPRE_QLD_errShape_add
import Theorems.hex_57.hex_5e.Thm_MIPRE_QLD_errShape_rpow_le
import Theorems.hex_95.hex_dc.Thm_MIPRE_QLD_errSmall_deltaGS
import Theorems.hex_53.hex_a4.Thm_MIPRE_QLD_errSmall_two_rpow_neg

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE.LIDT
section
theorem clB_pos : 0 < clB := by rw [clB]; norm_num
end
end MIPRE.LIDT

namespace MIPRE.LIDT
section
theorem clB_lt_one : clB < 1 := by rw [clB]; norm_num
end
end MIPRE.LIDT

namespace MIPRE.LIDT
section
theorem one_le_clA : (1 : ℝ) ≤ clA := by rw [clA]; norm_num
end
end MIPRE.LIDT

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.LIDT MIPRE.LIDT.Adapter
open scoped Kronecker ComplexOrder MatrixOrder
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]
variable {dA dB : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
theorem deltaGS_nonneg {q m d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ deltaGS q m d ε := by
  unfold deltaGS deltaPairs deltaPairsD kappaPairs deltaQ
  positivity
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open Finset Matrix MIPRE MIPRE.LIDT MIPRE.LowDegree MIPRE.Weyl
open scoped Kronecker ComplexOrder MatrixOrder
set_option synthInstance.maxSize 1000
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {m d : ℕ}
  [NeZero m]
variable {dA dB : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
  {ψ : dA × dB → ℂ} {MA : Question F m → POVM (Answer F m d) dA}
  {MB : Question F m → POVM (Answer F m d) dB} {δ : ℝ}
theorem deltaSelfCons_nonneg {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (m d q : ℕ) :
    0 ≤ deltaSelfCons δ ε m d q := by
  have h1 : (0 : ℝ) ≤ Real.sqrt (172 * ε) := Real.sqrt_nonneg _
  have h2 : (0 : ℝ) ≤ (m : ℝ) * d / q := by positivity
  rw [deltaSelfCons]
  linarith
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
theorem errShape_eq (a b ε : ℝ) (m d q : ℕ) :
    errShape a b ε m d q = a * ((m : ℝ) * d) ^ a * errSum b ε m d q := rfl
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ} {m d q : ℕ}
theorem errSum_nonneg (b : ℝ) (hε : 0 ≤ ε) (m d q : ℕ) : 0 ≤ errSum b ε m d q := by
  unfold errSum
  positivity
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ} {m d q : ℕ}
theorem one_le_md_real (hm : 1 ≤ m) (hd : 1 ≤ d) : (1 : ℝ) ≤ (m : ℝ) * d := by
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ} {m d q : ℕ}
theorem one_le_q_real (hq : 2 ≤ q) : (1 : ℝ) ≤ q := by
  have : (2 : ℝ) ≤ q := by exact_mod_cast hq
  linarith
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ} {m d q : ℕ}
theorem md_rpow_mono (hmd : 1 ≤ (m : ℝ) * d) {r r' : ℝ} (h : r ≤ r') :
    ((m : ℝ) * d) ^ r ≤ ((m : ℝ) * d) ^ r' :=
  Real.rpow_le_rpow_of_exponent_le hmd h
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ} {m d q : ℕ}
theorem one_le_md_rpow (hmd : 1 ≤ (m : ℝ) * d) {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ ((m : ℝ) * d) ^ r :=
  Real.one_le_rpow hmd hr
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ} {m d q : ℕ}
/-- **The bracket alone is of the shape**, for any `a ≥ 1`. -/
theorem errSum_le_errShape {a b : ℝ} (ha : 1 ≤ a) (hε : 0 ≤ ε) (hmd : 1 ≤ (m : ℝ) * d) :
    errSum b ε m d q ≤ errShape a b ε m d q := by
  rw [errShape_eq]
  have h1 := one_le_md_rpow hmd (by linarith : (0 : ℝ) ≤ a)
  have hS := errSum_nonneg b hε m d q
  have : 1 ≤ a * ((m : ℝ) * d) ^ a := by nlinarith
  nlinarith
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ} {m d q : ℕ}
/-- **Constant multiples.** -/
theorem errShape_const_mul {a b c : ℝ} (ha : 1 ≤ a) (hc : 0 ≤ c) (hε0 : 0 ≤ ε)
    (hmd : 1 ≤ (m : ℝ) * d) :
    c * errShape a b ε m d q ≤ errShape ((c + 1) * a) b ε m d q := by
  have hS := errSum_nonneg b hε0 m d q
  have X1 := md_rpow_mono hmd (show a ≤ (c + 1) * a by nlinarith)
  have hX := one_le_md_rpow hmd (by linarith : (0 : ℝ) ≤ a)
  rw [errShape_eq, errShape_eq]
  calc c * (a * ((m : ℝ) * d) ^ a * errSum b ε m d q)
      = (c * a) * ((m : ℝ) * d) ^ a * errSum b ε m d q := by ring
    _ ≤ ((c + 1) * a) * ((m : ℝ) * d) ^ ((c + 1) * a) * errSum b ε m d q := by
        have : c * a ≤ (c + 1) * a := by nlinarith
        gcongr
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ} {m d q : ℕ}
/-- **Polynomial prefactors** `(md)^r`, `r ≥ 0`. -/
theorem mdpow_mul_errShape {a b r : ℝ} (ha : 1 ≤ a) (hr : 0 ≤ r) (hε0 : 0 ≤ ε)
    (hmd : 1 ≤ (m : ℝ) * d) :
    ((m : ℝ) * d) ^ r * errShape a b ε m d q ≤ errShape (a + r) b ε m d q := by
  have hS := errSum_nonneg b hε0 m d q
  have hX := one_le_md_rpow hmd (by linarith : (0 : ℝ) ≤ a + r)
  rw [errShape_eq, errShape_eq]
  calc ((m : ℝ) * d) ^ r * (a * ((m : ℝ) * d) ^ a * errSum b ε m d q)
      = a * ((m : ℝ) * d) ^ (a + r) * errSum b ε m d q := by
        rw [Real.rpow_add (by linarith)]
        ring
    _ ≤ (a + r) * ((m : ℝ) * d) ^ (a + r) * errSum b ε m d q := by
        gcongr
        linarith
end
end MIPRE.QLD

namespace MIPRE.QLD.ErrSmall
noncomputable section
open MIPRE.LIDT
variable {f g : ℝ → ℕ → ℕ → ℕ → ℝ}
/-- **Monotonicity**: a nonnegative error below a small one is small. -/
theorem mono (hg : ErrSmall g)
    (h : ∀ (ε : ℝ) (m d q : ℕ), 0 ≤ ε → ε ≤ 1 → 1 ≤ m → 1 ≤ d → 2 ≤ q →
      0 ≤ f ε m d q ∧ f ε m d q ≤ g ε m d q) : ErrSmall f := by
  obtain ⟨a, b, ha, hb0, hb1, hg⟩ := hg
  refine ⟨a, b, ha, hb0, hb1, fun ε m d q hε0 hε1 hm hd hq => ?_⟩
  obtain ⟨h0, h1⟩ := h ε m d q hε0 hε1 hm hd hq
  exact ⟨h0, h1.trans (hg ε m d q hε0 hε1 hm hd hq).2⟩
end
end MIPRE.QLD.ErrSmall

namespace MIPRE.QLD.ErrSmall
noncomputable section
open MIPRE.LIDT
variable {f g : ℝ → ℕ → ℕ → ℕ → ℝ}
/-- An error equal to a small one on the parameter range is small. -/
theorem congr (hg : ErrSmall g)
    (h : ∀ (ε : ℝ) (m d q : ℕ), 0 ≤ ε → ε ≤ 1 → 1 ≤ m → 1 ≤ d → 2 ≤ q →
      f ε m d q = g ε m d q) : ErrSmall f := by
  refine hg.mono fun ε m d q hε0 hε1 hm hd hq => ?_
  obtain ⟨a, b, _, _, _, hg⟩ := hg
  rw [h ε m d q hε0 hε1 hm hd hq]
  exact ⟨(hg ε m d q hε0 hε1 hm hd hq).1, le_rfl⟩
end
end MIPRE.QLD.ErrSmall

namespace MIPRE.QLD.ErrSmall
noncomputable section
open MIPRE.LIDT
variable {f g : ℝ → ℕ → ℕ → ℕ → ℝ}
/-- A small error is nonnegative on the parameter range. -/
theorem nonneg (hf : ErrSmall f) {ε : ℝ} {m d q : ℕ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hm : 1 ≤ m)
    (hd : 1 ≤ d) (hq : 2 ≤ q) : 0 ≤ f ε m d q := by
  obtain ⟨a, b, _, _, _, hf⟩ := hf
  exact (hf ε m d q hε0 hε1 hm hd hq).1
end
end MIPRE.QLD.ErrSmall

namespace MIPRE.QLD.ErrSmall
noncomputable section
open MIPRE.LIDT
variable {f g : ℝ → ℕ → ℕ → ℕ → ℝ}
/-- **Sums.** -/
theorem add (hf : ErrSmall f) (hg : ErrSmall g) :
    ErrSmall fun ε m d q => f ε m d q + g ε m d q := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hb₁', hf⟩ := hf
  obtain ⟨a₂, b₂, ha₂, hb₂, hb₂', hg⟩ := hg
  refine ⟨a₁ + a₂, min b₁ b₂, by linarith, lt_min hb₁ hb₂, (min_le_left _ _).trans_lt hb₁',
    fun ε m d q hε0 hε1 hm hd hq => ?_⟩
  obtain ⟨hf0, hf1⟩ := hf ε m d q hε0 hε1 hm hd hq
  obtain ⟨hg0, hg1⟩ := hg ε m d q hε0 hε1 hm hd hq
  exact ⟨add_nonneg hf0 hg0, (add_le_add hf1 hg1).trans
    (errShape_add ha₁ ha₂ hb₁ hb₂ hε0 hε1 (one_le_md_real hm hd) (one_le_q_real hq))⟩
end
end MIPRE.QLD.ErrSmall

namespace MIPRE.QLD.ErrSmall
noncomputable section
open MIPRE.LIDT
variable {f g : ℝ → ℕ → ℕ → ℕ → ℝ}
/-- **Constant multiples**, by a nonnegative constant. -/
theorem const_mul (hf : ErrSmall f) {c : ℝ} (hc : 0 ≤ c) :
    ErrSmall fun ε m d q => c * f ε m d q := by
  obtain ⟨a, b, ha, hb0, hb1, hf⟩ := hf
  refine ⟨(c + 1) * a, b, by nlinarith, hb0, hb1, fun ε m d q hε0 hε1 hm hd hq => ?_⟩
  obtain ⟨hf0, hf1⟩ := hf ε m d q hε0 hε1 hm hd hq
  exact ⟨mul_nonneg hc hf0, (mul_le_mul_of_nonneg_left hf1 hc).trans
    (errShape_const_mul ha hc hε0 (one_le_md_real hm hd))⟩
end
end MIPRE.QLD.ErrSmall

namespace MIPRE.QLD.ErrSmall
noncomputable section
open MIPRE.LIDT
variable {f g : ℝ → ℕ → ℕ → ℕ → ℝ}
/-- **Polynomial prefactors** `(md)^r`, `r ≥ 0`. -/
theorem mdpow_mul (hf : ErrSmall f) {r : ℝ} (hr : 0 ≤ r) :
    ErrSmall fun ε m d q => ((m : ℝ) * d) ^ r * f ε m d q := by
  obtain ⟨a, b, ha, hb0, hb1, hf⟩ := hf
  refine ⟨a + r, b, by linarith, hb0, hb1, fun ε m d q hε0 hε1 hm hd hq => ?_⟩
  obtain ⟨hf0, hf1⟩ := hf ε m d q hε0 hε1 hm hd hq
  have hX : 0 ≤ ((m : ℝ) * d) ^ r := Real.rpow_nonneg (by positivity) _
  exact ⟨mul_nonneg hX hf0, (mul_le_mul_of_nonneg_left hf1 hX).trans
    (mdpow_mul_errShape ha hr hε0 (one_le_md_real hm hd))⟩
end
end MIPRE.QLD.ErrSmall

namespace MIPRE.QLD.ErrSmall
noncomputable section
open MIPRE.LIDT
variable {f g : ℝ → ℕ → ℕ → ℕ → ℝ}
/-- **The polynomial prefactor `md`.** -/
theorem md_mul (hf : ErrSmall f) : ErrSmall fun ε m d q => (m : ℝ) * d * f ε m d q :=
  (hf.mdpow_mul zero_le_one).congr fun ε m d q _ _ _ _ _ => by rw [Real.rpow_one]
end
end MIPRE.QLD.ErrSmall

namespace MIPRE.QLD.ErrSmall
noncomputable section
open MIPRE.LIDT
variable {f g : ℝ → ℕ → ℕ → ℕ → ℝ}
/-- **Powers `t ↦ t^B`, `0 < B ≤ 1`.** The exponent `b` becomes `bB`. -/
theorem rpow (hf : ErrSmall f) {B : ℝ} (hB0 : 0 < B) (hB1 : B ≤ 1) :
    ErrSmall fun ε m d q => f ε m d q ^ B := by
  obtain ⟨a, b, ha, hb0, hb1, hf⟩ := hf
  refine ⟨a, b * B, ha, mul_pos hb0 hB0, by nlinarith, fun ε m d q hε0 hε1 hm hd hq => ?_⟩
  obtain ⟨hf0, hf1⟩ := hf ε m d q hε0 hε1 hm hd hq
  exact ⟨Real.rpow_nonneg hf0 _, (Real.rpow_le_rpow hf0 hf1 hB0.le).trans
    (errShape_rpow_le ha hB0.le hB1 hε0 (one_le_md_real hm hd))⟩
end
end MIPRE.QLD.ErrSmall

namespace MIPRE.QLD.ErrSmall
noncomputable section
open MIPRE.LIDT
variable {f g : ℝ → ℕ → ℕ → ℕ → ℝ}
/-- **Square roots.** -/
theorem sqrt (hf : ErrSmall f) : ErrSmall fun ε m d q => Real.sqrt (f ε m d q) :=
  (hf.rpow (B := 1 / 2) (by norm_num) (by norm_num)).congr
    fun ε m d q _ _ _ _ _ => Real.sqrt_eq_rpow _
end
end MIPRE.QLD.ErrSmall

namespace MIPRE.QLD.ErrSmall
noncomputable section
open MIPRE.LIDT
variable {f g : ℝ → ℕ → ℕ → ℕ → ℝ}
/-- **The bracket's own terms.** An error below the bracket `ε^b + q^{-b} + 2^{-bmd}` at a fixed
`0 < b < 1` is small, with `a = 1`. -/
theorem of_le_errSum {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (h : ∀ (ε : ℝ) (m d q : ℕ), 0 ≤ ε → ε ≤ 1 → 1 ≤ m → 1 ≤ d → 2 ≤ q →
      0 ≤ f ε m d q ∧ f ε m d q ≤ errSum b ε m d q) : ErrSmall f := by
  refine ⟨1, b, le_rfl, hb0, hb1, fun ε m d q hε0 hε1 hm hd hq => ?_⟩
  obtain ⟨h0, h1⟩ := h ε m d q hε0 hε1 hm hd hq
  exact ⟨h0, h1.trans (errSum_le_errShape le_rfl hε0 (one_le_md_real hm hd))⟩
end
end MIPRE.QLD.ErrSmall

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
/-- **`ε` is small**: `ε ≤ ε^{1/2}` on `[0, 1]`. -/
theorem errSmall_eps : ErrSmall fun ε _ _ _ => ε := by
  refine ErrSmall.of_le_errSum (b := 1 / 2) (by norm_num) (by norm_num)
    fun ε m d q hε0 hε1 _ _ _ => ⟨hε0, ?_⟩
  have h1 : ε ≤ ε ^ (1 / 2 : ℝ) := by
    calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      _ ≤ ε ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hε0 hε1 (by norm_num) (by norm_num)
  have h2 : 0 ≤ (q : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h3 : 0 ≤ (2 : ℝ) ^ (-(1 / 2 * (m : ℝ) * d)) := Real.rpow_nonneg (by norm_num) _
  unfold errSum
  linarith
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
/-- **`q^{-B}` is small** for every `B > 0`. -/
theorem errSmall_q_rpow_neg {B : ℝ} (hB : 0 < B) : ErrSmall fun _ _ _ q => (q : ℝ) ^ (-B) := by
  have hb0 : 0 < min B (1 / 2) := lt_min hB (by norm_num)
  refine ErrSmall.of_le_errSum (b := min B (1 / 2)) hb0 ((min_le_right _ _).trans_lt (by norm_num))
    fun ε m d q hε0 _ _ _ hq => ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, ?_⟩
  have h1 : (q : ℝ) ^ (-B) ≤ (q : ℝ) ^ (-min B (1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_q_real hq) (by linarith [min_le_left B (1 / 2)])
  have h2 : 0 ≤ ε ^ min B (1 / 2) := Real.rpow_nonneg hε0 _
  have h3 : 0 ≤ (2 : ℝ) ^ (-(min B (1 / 2) * (m : ℝ) * d)) := Real.rpow_nonneg (by norm_num) _
  unfold errSum
  linarith
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
/-- **`1/q` is small.** -/
theorem errSmall_inv_q : ErrSmall fun _ _ _ q => (q : ℝ)⁻¹ :=
  (errSmall_q_rpow_neg zero_lt_one).congr fun _ _ _ q _ _ _ _ _ => by
    rw [Real.rpow_neg_one]
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
/-- **`md/q` is small**: the collision probability of an axis-parallel line. -/
theorem errSmall_md_div_q : ErrSmall fun _ m d q => (m : ℝ) * d / q :=
  errSmall_inv_q.md_mul.congr fun _ _ _ _ _ _ _ _ _ => by rw [div_eq_mul_inv]
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
/-- **`c/q` is small** for every `c ≥ 0`. -/
theorem errSmall_const_div_q {c : ℝ} (hc : 0 ≤ c) : ErrSmall fun _ _ _ q => c / q :=
  (errSmall_inv_q.const_mul hc).congr fun _ _ _ _ _ _ _ _ _ => by rw [div_eq_mul_inv]
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
/-- **The seeded soundness theorem's error at `(q, 4m, d)`, fed a small failure probability, is
small.** -/
theorem ErrSmall.deltaCL_comp {g : ℝ → ℕ → ℕ → ℕ → ℝ} (hg : ErrSmall g) :
    ErrSmall fun ε m d q => deltaCL q (4 * m) d (g ε m d q) := by
  have hA : 0 ≤ clA := by linarith [one_le_clA]
  have hR : ErrSmall fun ε m d q => clA * 4 ^ clA * (((m : ℝ) * d) ^ clA *
      (g ε m d q ^ clB + (q : ℝ) ^ (-clB) + (2 : ℝ) ^ (-(clB * m * d)))) :=
    ((((hg.rpow clB_pos clB_lt_one.le).add (errSmall_q_rpow_neg clB_pos)).add
      (errSmall_two_rpow_neg clB_pos)).mdpow_mul hA).const_mul (by positivity)
  refine hR.mono fun ε m d q hε0 hε1 hm hd hq => ?_
  have hx := hg.nonneg hε0 hε1 hm hd hq
  refine ⟨?_, deltaCL_four_mul_le hx⟩
  unfold deltaCL
  positivity
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
/-- `δ_ld`, the seeded soundness theorem's error on the padded strategy (`lem:qld-global-pvm`). -/
theorem errSmall_deltaLD : ErrSmall fun ε m d q => deltaLD q m d ε := by
  unfold deltaLD
  exact errSmall_deltaGS.deltaCL_comp
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
/-- `δ_S`, the error of `lem:qld-simultaneous`, at any small `GlobalPair` error. -/
theorem ErrSmall.deltaS_comp {g : ℝ → ℕ → ℕ → ℕ → ℝ} (hg : ErrSmall g) :
    ErrSmall fun ε m d q => deltaS q (g ε m d q) ε := by
  have hP : ErrSmall fun ε m d q => deltaProd (g ε m d q) ε := by
    unfold deltaProd
    exact (hg.const_mul (by norm_num)).add
      ((errSmall_eps.const_mul (by norm_num)).const_mul (by norm_num))
  unfold deltaS deltaSep
  exact ((hP.sqrt.const_mul (by norm_num)).add (errSmall_const_div_q (by norm_num))).add
    (hP.const_mul (by norm_num))
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
/-- **`δ_S` of the chain**: the error of the `MirrorSimul` that `exists_mirrorSimul` builds. -/
theorem errSmall_deltaS : ErrSmall fun ε m d q => deltaS q (deltaLD q m d ε) ε :=
  errSmall_deltaLD.deltaS_comp
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
/-- The constant of `lem:qld-pauli-selfcons`, at any small `MirrorSimul` error. -/
theorem ErrSmall.deltaSelfCons_comp {g : ℝ → ℕ → ℕ → ℕ → ℝ} (hg : ErrSmall g) :
    ErrSmall fun ε m d q => deltaSelfCons (g ε m d q) ε m d q := by
  unfold deltaSelfCons
  exact ((((hg.const_mul (by norm_num)).add (errSmall_eps.const_mul (by norm_num))).add
    ((errSmall_eps.const_mul (by norm_num)).sqrt.const_mul (by norm_num))).add
      errSmall_md_div_q).const_mul (by norm_num)
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
/-- **The constant of `lem:qld-pauli-selfcons` along the chain.** -/
theorem errSmall_deltaSelfCons :
    ErrSmall fun ε m d q => deltaSelfCons (deltaS q (deltaLD q m d ε) ε) ε m d q :=
  errSmall_deltaS.deltaSelfCons_comp
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
/-- **`2 - 2 √(1 - η) ≤ 2 η` for every `η ≥ 0`**, and it is nonnegative. For `η ≤ 1` because
`√t ≥ t` on `[0, 1]`; for `η > 1` because `Real.sqrt` of a negative number is `0`. -/
theorem two_sub_two_sqrt_one_sub {η : ℝ} (hη : 0 ≤ η) :
    0 ≤ 2 - 2 * Real.sqrt (1 - η) ∧ 2 - 2 * Real.sqrt (1 - η) ≤ 2 * η := by
  have h1 : Real.sqrt (1 - η) ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by rw [Real.sqrt_one]; linarith)
  have h2 : 1 - η ≤ Real.sqrt (1 - η) := by
    rcases le_or_gt (1 - η) 0 with h | h
    · exact h.trans (Real.sqrt_nonneg _)
    · have hs := Real.sq_sqrt h.le
      have hs0 := Real.sqrt_nonneg (1 - η)
      nlinarith
  constructor <;> linarith
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
/-- **Item 1's bound, at any small constant.** -/
theorem ErrSmall.itemOne_comp {g : ℝ → ℕ → ℕ → ℕ → ℝ} (hg : ErrSmall g) :
    ErrSmall fun ε m d q =>
      2 - 2 * Real.sqrt (1 - (2 * Real.sqrt (g ε m d q) + 2 * g ε m d q)) := by
  have hη : ErrSmall fun ε m d q => 2 * Real.sqrt (g ε m d q) + 2 * g ε m d q :=
    (hg.sqrt.const_mul (by norm_num)).add (hg.const_mul (by norm_num))
  exact (hη.const_mul (c := 2) (by norm_num)).mono fun ε m d q hε0 hε1 hm hd hq =>
    two_sub_two_sqrt_one_sub (hη.nonneg hε0 hε1 hm hd hq)
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
/-- **The quantity `η = 2 √X + 2 X` item 1 asks to be below one**, at the chain's `X`. -/
theorem errSmall_itemOneEta :
    ErrSmall fun ε m d q =>
      2 * Real.sqrt (deltaSelfCons (deltaS q (deltaLD q m d ε) ε) ε m d q)
        + 2 * deltaSelfCons (deltaS q (deltaLD q m d ε) ε) ε m d q :=
  (errSmall_deltaSelfCons.sqrt.const_mul (by norm_num)).add
    (errSmall_deltaSelfCons.const_mul (by norm_num))
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
/-- **Item 1 of `lem:qld-swap` has the error shape of `thm:qld`.** The bound
`MirrorSimul.exists_aux_close` gives on `‖endState - aux ⊗ EPR‖²`, at the `MirrorSimul` that
`exists_mirrorSimul` builds, is at most `a (md)^a (ε^b + q^{-b} + 2^{-bmd})` for universal
constants `a ≥ 1` and `0 < b < 1`. -/
theorem errSmall_swapItemOne :
    ErrSmall fun ε m d q =>
      2 - 2 * Real.sqrt (1 - (2 * Real.sqrt (deltaSelfCons (deltaS q (deltaLD q m d ε) ε) ε m d q)
        + 2 * deltaSelfCons (deltaS q (deltaLD q m d ε) ε) ε m d q)) :=
  errSmall_deltaSelfCons.itemOne_comp
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
theorem qldHlt_eq (ε : ℝ) (m d q : ℕ) :
    qldHlt ε m d q = 2 * Real.sqrt (deltaSelfCons (qldDelta ε m d q) ε m d q)
      + 2 * deltaSelfCons (qldDelta ε m d q) ε m d q := rfl
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ}
theorem deltaLD_nonneg {q m d : ℕ} (hε : 0 ≤ ε) : 0 ≤ deltaLD q m d ε := by
  have hx := deltaGS_nonneg (q := q) (m := m) (d := d) hε
  have hA : 0 ≤ clA := by linarith [one_le_clA]
  unfold deltaLD deltaCL
  positivity
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ}
theorem deltaS_nonneg {q : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) : 0 ≤ deltaS q δ ε := by
  unfold deltaS deltaSep deltaProd
  positivity
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ}
theorem qldDelta_nonneg (hε : 0 ≤ ε) (m d q : ℕ) : 0 ≤ qldDelta ε m d q :=
  deltaS_nonneg (deltaLD_nonneg hε) hε
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ}
theorem qldHlt_nonneg (hε : 0 ≤ ε) (m d q : ℕ) : 0 ≤ qldHlt ε m d q := by
  have h := deltaSelfCons_nonneg (qldDelta_nonneg hε m d q) hε m d q
  rw [qldHlt_eq]
  positivity
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ}
theorem deltaLegs_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (m d q : ℕ) :
    0 ≤ deltaLegs δ ε m d q := by
  unfold deltaLegs
  positivity
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ}
theorem deltaItemTwo_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (m d q : ℕ) (η : ℝ) :
    0 ≤ deltaItemTwo δ ε m d q η := by
  have h := deltaLegs_nonneg hδ hε m d q
  unfold deltaItemTwo
  positivity
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ}
/-- Item 2's bound of `lem:qld-swap`, along the chain, is nonnegative. -/
theorem qldItemTwo_nonneg (hε : 0 ≤ ε) (m d q : ℕ) :
    0 ≤ deltaItemTwo (qldDelta ε m d q) ε m d q (qldEta ε m d q) :=
  deltaItemTwo_nonneg (qldDelta_nonneg hε m d q) hε m d q _
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ}
theorem qldBound_nonneg (hε : 0 ≤ ε) (m d q : ℕ) : 0 ≤ qldBound ε m d q := by
  have h := qldItemTwo_nonneg hε m d q
  unfold qldBound
  positivity
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ} {m d q : ℕ}
/-- **Inside the regime, the chain's bound, capped at the trivial one.** -/
theorem qldErr_of_regime (hq : 48 * m * d ≤ q) (hlt : qldHlt ε m d q < 1) :
    qldErr ε m d q = min (qldBound ε m d q) 4 :=
  if_pos ⟨hq, hlt⟩
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ} {m d q : ℕ}
theorem qldErr_le_four : qldErr ε m d q ≤ 4 := by
  unfold qldErr
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ} {m d q : ℕ}
theorem qldErr_le_qldBound (hq : 48 * m * d ≤ q) (hlt : qldHlt ε m d q < 1) :
    qldErr ε m d q ≤ qldBound ε m d q := by
  rw [qldErr_of_regime hq hlt]
  exact min_le_left _ _
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
variable {ε : ℝ} {m d q : ℕ}
theorem qldErr_nonneg (hε : 0 ≤ ε) : 0 ≤ qldErr ε m d q := by
  have h := qldBound_nonneg hε m d q
  unfold qldErr
  split_ifs
  · exact le_min h (by norm_num)
  · norm_num
end
end MIPRE.QLD

namespace MIPRE.QLD.ErrSmall
noncomputable section
open MIPRE.LIDT
variable {g η : ℝ → ℕ → ℕ → ℕ → ℝ}
/-- **The legs of `eq:qld-unitary-5`, at any small `MirrorSimul` error**: `deltaLegs` is linear in
`δ`, `ε`, `√(688 ε)` and `md/q`. -/
theorem deltaLegs_comp (hg : ErrSmall g) :
    ErrSmall fun ε m d q => deltaLegs (g ε m d q) ε m d q := by
  unfold deltaLegs
  exact (hg.add (((hg.add (errSmall_eps.const_mul (by norm_num)).sqrt).add
    errSmall_md_div_q).const_mul (by norm_num))).add (errSmall_eps.const_mul (by norm_num))
end
end MIPRE.QLD.ErrSmall

namespace MIPRE.QLD.ErrSmall
noncomputable section
open MIPRE.LIDT
variable {g η : ℝ → ℕ → ℕ → ℕ → ℝ}
/-- **Item 2's bound of `lem:qld-swap`, at any small `MirrorSimul` error and item-1 bound.** -/
theorem deltaItemTwo_comp (hg : ErrSmall g) (hη : ErrSmall η) :
    ErrSmall fun ε m d q => deltaItemTwo (g ε m d q) ε m d q (η ε m d q) := by
  unfold deltaItemTwo
  exact (((hg.deltaLegs_comp.const_mul (by norm_num)).add errSmall_md_div_q).add
    (hη.sqrt.const_mul (by norm_num))).const_mul (by norm_num)
end
end MIPRE.QLD.ErrSmall

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
theorem errSmall_qldDelta : ErrSmall qldDelta := errSmall_deltaS
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
theorem errSmall_qldHlt : ErrSmall qldHlt := errSmall_itemOneEta
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
/-- **Item 1's bound, along the chain, is of the shape of `thm:qld`.** -/
theorem errSmall_qldEta : ErrSmall qldEta := errSmall_swapItemOne
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
/-- **Item 2's bound, along the chain, is of the shape of `thm:qld`.** -/
theorem errSmall_deltaItemTwo :
    ErrSmall fun ε m d q => deltaItemTwo (qldDelta ε m d q) ε m d q (qldEta ε m d q) :=
  errSmall_qldDelta.deltaItemTwo_comp errSmall_qldEta
end
end MIPRE.QLD

namespace MIPRE.QLD
noncomputable section
open MIPRE.LIDT
theorem errSmall_qldBound : ErrSmall qldBound :=
  (errSmall_deltaItemTwo.add (errSmall_qldEta.sqrt.const_mul (c := 9) (by norm_num))).congr
    fun _ _ _ _ _ _ _ _ _ => rfl
end
end MIPRE.QLD

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.QLD
open MIPRE.LIDT
theorem _root_.solution : ErrSmall qldErr := by
  refine errSmall_qldBound.of_cases
    ((errSmall_md_div_q.const_mul (c := 48) (by norm_num)).add errSmall_qldHlt) (C := 4)
    (by norm_num) fun ε m d q hε0 _ _ _ hq => ⟨qldErr_nonneg hε0, qldErr_le_four, fun hlt => ?_⟩
  have hlt' : 48 * ((m : ℝ) * d / q) + qldHlt ε m d q < 1 := hlt
  have hH := qldHlt_nonneg hε0 m d q
  have hq0 : (0 : ℝ) < q := by linarith [one_le_q_real hq]
  have hmd0 : 0 ≤ 48 * ((m : ℝ) * d / q) := by positivity
  have hmd : 48 * ((m : ℝ) * d / q) < 1 := by linarith
  rw [← mul_div_assoc, div_lt_one hq0] at hmd
  have hreg : 48 * m * d ≤ q := by
    have : ((48 * m * d : ℕ) : ℝ) < q := by push_cast; linarith
    exact_mod_cast this.le
  exact qldErr_le_qldBound hreg (by linarith)
end MIPRE.QLD
