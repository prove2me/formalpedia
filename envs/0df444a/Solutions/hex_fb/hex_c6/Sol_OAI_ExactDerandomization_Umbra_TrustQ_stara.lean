-- Prove2me | solution 1 for OAI.ExactDerandomization.Umbra.TrustQ.stara
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-30T16:52:51.924145+00:00
-- url     : https://prove2.me/submissions/697de426-933e-423c-92da-9b959ecb1075

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Algebra.Algebra.Spectrum.Quasispectrum
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Unitization
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Center
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Subsemigroup.Defs
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.Algebra.GroupWithZero.Action.Prod
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.IsBotOne
import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Algebra.Order.Sub.Defs
import Mathlib.Algebra.Order.Sub.Unbundled.Basic
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.Subsemiring.Defs
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.NonUnitalSubalgebra
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.Rat
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Star.StarRingHom
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.NonUnital
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Unitization
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.Unitization
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Completion
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Countable.Defs
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.Operations
import Mathlib.Data.ENNReal.Real
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Cast.Field
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Set.Operations
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Data.Set.Piecewise
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Subtype
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Geometry.Manifold.Algebra.Monoid
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.Logic.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.IsEmpty.Basic
import Mathlib.Logic.IsEmpty.Defs
import Mathlib.Logic.Nontrivial.Defs
import Mathlib.Logic.Relation
import Mathlib.Logic.Unique
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.MeasureTheory.OuterMeasure.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Order.Lattice
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.MinMax
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.Monotone.Defs
import Mathlib.Order.Nat
import Mathlib.Order.Notation
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.NonUnitalSubring.Defs
import Mathlib.RingTheory.NonUnitalSubsemiring.Defs
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.CancelDenoms.Core
import Mathlib.Tactic.FieldSimp.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.Linarith.Preprocessing
import Mathlib.Tactic.LinearCombination.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum.Eq
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Positivity.Core
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.Common
import Mathlib.Tactic.Ring.Compare
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.GroupCompletion
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Star
import Mathlib.Topology.Algebra.Star.Real
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Algebra.UniformMulAction
import Mathlib.Topology.Bases
import Mathlib.Topology.Basic
import Mathlib.Topology.Closure
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Constructions
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Continuous
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.ContinuousSqrt
import Mathlib.Topology.ContinuousMap.Defs
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Separation.GDelta
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Completion
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Topology.UniformSpace.Real
import Definitions.hex_43.hex_b7.Def_ExactDerandomization
import Definitions.hex_66.hex_2e.Def_OAIQ527L000

section
-- module Solutions.OAIQ527.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem dite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : ¬c) :
    dite c a b = b h := dif_neg h
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_AffineSampling
attribute [-instance] _root_.OAI.ExactDerandomization.Est.Spray.instDecidableBusy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Finite averages, affine spectral gaps, and fourth-moment sampling estimates.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-!
Scalar cutoffs. Piecewise using only arithmetic and min/max. We
use fourth moments (instead of eighth), hence fourth-root flatness.
-/
namespace ExactDerandomization.Analysis
noncomputable section

lemma unit_mem (x) : in01 (smooth x) := by unfold in01 smooth; grind

lemma unit_ic : Ic 1 smooth := by intro x y h; unfold smooth; grind

lemma exp4inc {x y : ℝ} (hx : in01 x) (hy : in01 y) (h : x≤y) :
    x^4 ≤ y^4 ∧ y^4-x^4≤4*(y-x) := by
  have hv : y-x≥0 := by linarith
  refine ⟨pow_le_pow_left₀ hx.1 h _,?_⟩
  have H : y^3+y^2*x+y*x^2+x^3≤4 := calc
    _ ≤ (1:ℝ)^3+1^2*1+1*1^2+1^3 := by obtain ⟨_,_⟩:=hx; obtain ⟨_,_⟩:=hy; gcongr
    _ = _ := by norm_num
  nlinarith [mul_le_mul_of_nonneg_right H hv]

lemma icUnitFour : Ic 4 (fun x=>smooth x^4) := by
  intro x y h
  obtain ⟨e,t⟩ := unit_ic x y h
  obtain ⟨s,r⟩ := exp4inc (unit_mem x) (unit_mem y) e
  exact ⟨s,by dsimp <;> linarith⟩

lemma fade_low {x : ℝ} (h : x≤1/2) : fade x=(smooth (2*x)^4)/2 := by
  have hg : 1≤2*(1-x) := by linarith
  have ht : smooth (2*(1-x))=1 := by unfold smooth; grind
  unfold fade; rw [ht]; ring
lemma fade_symm (x : ℝ) : fade (1-x) = 1-fade x := by
  simp only [fade,sub_sub_cancel]
  ring

lemma fade_ic : Ic 8 fade := by
  intro x y e
  obtain ⟨h1,h2⟩ := icUnitFour (2*x) (2*y) (by linarith)
  obtain ⟨h3,h4⟩ := icUnitFour (2*(1-y)) (2*(1-x)) (by linarith)
  dsimp at *; unfold fade; constructor <;> linarith
lemma fade_bot {x : ℝ} (h : x≤0) : fade x=0 := by
  rw [fade_low (by linarith)]
  have e : 2*x≤0 := by linarith
  simp [smooth,e]
lemma fade_top {x : ℝ} (h : 1≤x) : fade x=1 := by
  have := fade_symm x
  rw [fade_bot (by linarith)] at this; linarith
lemma fade_mem (x) : in01 (fade x) := by
  rcases le_total x 0 with h|h
  · simp [fade_bot h,in01]
  rcases le_total 1 x with e|e
  · simp [fade_top e,in01]
  constructor
  · simpa only [fade_bot (le_refl _)] using (fade_ic 0 x h).1
  · simpa only [fade_top (le_refl _)] using (fade_ic x 1 e).1

lemma rising_top {a b x : ℝ} (h:a<b) (e:b≤x) : rising a b x=1 :=
  fade_top (by apply (le_div_iff₀ (sub_pos.2 h)).mpr; linarith)
lemma rising_mem (a b x) : in01 (rising a b x) := fade_mem _

end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Square _root_.OAI.ExactDerandomization.Analysis.Affine Finset

lemma pct_pos {n} (h : 0<n) (k) : 0<pct n k := by unfold pct; unfold side; positivity

lemma side_antitone (n : ℕ) : Antitone (side n) := by
  intro a b e
  exact Nat.add_le_add_right (Nat.div_le_div_left
       (Nat.pow_le_pow_right (by omega) e) (pow_pos (by omega) _)) 1

lemma rate_ratio {n k} (hp : 0<n) :
    (2^k:ℝ)⁻¹ ≤ (side n k:ℝ)/n ∧
     (2^k≤n → (side n k:ℝ)/n ≤ 2 * (2^k:ℝ)⁻¹) := by
  have h0 : 0 < 2^k := pow_pos (show 0< (2:ℕ) by omega) _
  have e := Nat.mod_lt (n-1) h0
  have h : n-1 = (side n k-1)*2^k+(n-1)%(2^k) := by
    simp [side,Nat.div_add_mod']
  have ht : (side n k-1)*2^k+2^k=side n k*2^k := by
    rw [show (side n k -1)*2^k+2^k=(side n k-1+1)*2^k by ring]
    congr 1
  constructor
  · have hu : n≤ side n k*2^k := by omega
    have he : (n:ℝ) ≤ side n k* (2:ℝ)^k := by exact_mod_cast hu
    field_simp <;> linarith
  · intro hg
    have hu : side n k *2^k≤2*n := by omega
    have he : (side n k:ℝ)* (2:ℝ)^k≤2*n := by exact_mod_cast hu
    field_simp <;> linarith

lemma pct_bounds {n k} (h : 2^k≤n) : rate k ≤ pct n k ∧ pct n k ≤16*rate k := by
  have hn : 0<n := lt_of_lt_of_le (by positivity) h
  obtain ⟨h1,h2⟩ := rate_ratio (k:=k) hn
  refine ⟨pow_le_pow_left₀ (by positivity) h1 4,?_⟩
  have he := pow_le_pow_left₀ (by positivity) (h2 h) 4
  unfold pct rate
  calc _ ≤ _ := he
       _ = _ := by ring

variable {n : ℕ} [Fact n.Prime]

lemma contained (k j : ℕ) (e : j≤k) {y : ZMod n} {s} (h : hit k y s) : hit j y s := by
  have := side_antitone n e
  simp only [hit, restr, each] at *; omega

end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Finset
variable {α : Type}

lemma rank_nn (s : Finset α) (f : Vals α) (K) : 0≤ rank s f K :=
   Finset.le_max' _ _ (rkSet_zero s f K)

lemma rank_gt {s : Finset α} {f : Vals α} {K v} (h : 0≤v) :
     v < rank s f K ↔ K < (s.filter (fun i=> v<f i)).card := by
   classical
   let r:=rank s f K
   constructor
   · intro h1
     have he := rank_member s f K
     rw [rkSet,Finset.mem_insert] at he
     rcases he with e|e
     · linarith
     · apply lt_of_lt_of_le (Finset.mem_filter.mp e).2
       apply Finset.card_le_card
       intro i hi
       obtain ⟨e,h⟩ := Finset.mem_filter.1 hi
       exact Finset.mem_filter.mpr ⟨e,lt_of_lt_of_le h1 h⟩
   · intro he
     let u := s.filter (fun i=> v<f i)
     have e : u.Nonempty := card_pos.mp (lt_of_le_of_lt K.zero_le he)
     let m:=(u.image f).min' (e.image _)
     obtain ⟨i,hi,rfl'⟩ : ∃ i∈u, f i=m := mem_image.mp (min'_mem _ _)
     have hm (i) (h : i∈u) : m ≤ f i := min'_le _ _ (mem_image_of_mem _ h)
     obtain ⟨hi,hg⟩ := mem_filter.mp hi
     rw [rfl'] at hg
     refine lt_of_lt_of_le hg (le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ?_)))
     refine ⟨mem_image.2 ⟨i,hi,rfl'⟩, lt_of_lt_of_le he (card_le_card ?_)⟩
     intro j hj; exact mem_filter.2 ⟨(mem_filter.1 hj).1,hm j hj⟩

lemma rank_ge {s : Finset α} {f : Vals α} {K v} (h : 0<v) :
     v ≤ rank s f K ↔ K < (s.filter (fun i=> v≤f i)).card := by
   classical
   constructor
   · intro e
     have he := rank_member s f K
     rw [rkSet,mem_insert] at he
     rcases he with he|he
     · linarith
     apply lt_of_lt_of_le (mem_filter.1 he).2 (card_le_card ?_)
     intro i hi
     obtain ⟨hi,hk⟩ := mem_filter.mp hi
     exact mem_filter.2 ⟨hi,e.trans hk⟩
   · intro he
     let u:=s.filter (fun i=>v≤f i)
     have e : u.Nonempty := card_pos.mp (lt_of_le_of_lt K.zero_le he)
     let m:=(u.image f).min' (e.image _)
     obtain ⟨i,hi,rfl'⟩ : ∃ i∈u, f i=m := mem_image.mp (min'_mem _ _)
     have hm (i) (h : i∈u) : m ≤ f i := min'_le _ _ (mem_image_of_mem _ h)
     obtain ⟨hi,hg⟩ := mem_filter.mp hi
     rw [rfl'] at hg
     refine hg.trans (le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ?_)))
     refine ⟨mem_image.2 ⟨i,hi,rfl'⟩, lt_of_lt_of_le he (card_le_card ?_)⟩
     intro j hj; exact mem_filter.2 ⟨(mem_filter.1 hj).1,hm j hj⟩

lemma rank_le {s : Finset α} {f : Vals α} {K v} (h : 0≤v) (e : ∀ i∈s, f i≤v) :
    rank s f K ≤ v := by
  classical
  by_contra! H
  have hk := (rank_gt h).1 H
  have he : (s.filter fun i=>v<f i).Nonempty := card_pos.mp (lt_of_le_of_lt K.zero_le hk)
  obtain ⟨i,hi⟩ := he
  exact (not_lt_of_ge (e i (mem_filter.1 hi).1)) (mem_filter.1 hi).2

lemma rank_compare {s : Finset α} {f g : Vals α} {K c} (h : 0 ≤ c)
    (e : ∀ i∈s, f i - g i ≤ c) : rank s f K-rank s g K ≤ c := by
  by_contra! hs
  have ht := rank_nn s g K
  have h0 : 0 ≤ c+rank s g K := by linarith
  have hv := (@rank_gt _ s f K _ h0).mp (by linarith)
  apply (lt_irrefl (rank s g K))
  apply (rank_gt ht).mpr
  apply lt_of_lt_of_le hv (card_le_card ?_)
  intro i hi; obtain ⟨hi,hx⟩ := mem_filter.1 hi
  exact mem_filter.2 ⟨hi,by linarith [e i hi]⟩

lemma rank_lip {s : Finset α} {f g : Vals α} {K c} (h : 0 ≤ c)
    (e : ∀ i∈s, |f i - g i| ≤ c) : |rank s f K-rank s g K| ≤ c := by
  rw [abs_le']; constructor
  · exact rank_compare h (fun i hi=> (abs_le'.mp (e i hi)).1)
  · rw [neg_sub]; exact rank_compare h fun i hi=> by have := (abs_le'.mp (e i hi)).2; linarith

end
end ExactDerandomization.Analysis

end

section

namespace ExactDerandomization.Analysis
noncomputable section
open Square _root_.OAI.ExactDerandomization.Analysis.Affine

/- formula over any ring -/
namespace Wrap
variable {R : Type} [CommRing R]

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
lemma act_formula (aff : Bool) (g : Gen) (x : V m) : act aff g x=pol aff g x := by
  have hl (x y : T m) (c) : lead c aff y x=lower aff c x y := by
    cases c with
    | inl b =>
      cases b with
      | inl b => rcases b with ⟨c,d⟩; cases c <;> rfl
      | inr b => cases aff <;> cases b <;> simp [lead,lower,axial,Prod.ext_iff]
    | inr b => rcases b with ⟨c,d⟩; cases c <;> cases d <;> simp [lead,lower,crossTerm,Prod.ext_iff]
  cases g with
  | mk b c=> cases b <;> simp [face,act,pol,leadPerm,hl]

omit [NeZero m] in
lemma reduce_add (x y) : reduceV m (x+y)=reduceV m x+reduceV m y := by
  simp [reduceV,vmap]

omit [NeZero m] in
lemma reducePol (g) (x) : reduceV m (pol true g x)=pol true g (reduceV m x) := by
  let p (v : ℤ × ℤ) := ((v.1: ZMod m),(v.2:ZMod m))
  have he (c) (x y : ℤ × ℤ) : p (lower true c x y) = lower true c (p x) (p y) := by
    cases c with
    | inl b => cases b with
      | inl b=> rcases b with ⟨i,j⟩; cases i <;> simp [lower,p]
      | inr b=> cases b <;> simp [lower,p]
    | inr b=> rcases b with ⟨i,j⟩; cases i <;> cases j <;> simp [lower,p]
  change (p _, p _) = pol true _ (p _,p _)
  cases g with
  | mk b c=> cases b <;> simp [pol,he]

lemma reraise (x : V m) : reduceV m (raiseV x)=x := by
  simp [reduceV,vmap,raiseV]

end Wrap
end
end ExactDerandomization.Analysis

end

section

set_option synthInstance.maxSize 2048
namespace ExactDerandomization.Analysis
noncomputable section
open Square _root_.OAI.ExactDerandomization.Analysis.Affine Finset

namespace Env
variable {n w d : ℕ} [Fact n.Prime]

lemma pathFold (α : Type) [Fintype α] (l) (f : Paths α (l+1)→ℝ) :
    ∑ a,f a = ∑ a:α,∑ b:Paths α l,f (a,b) := Fintype.sum_prod_type _

end Env
end
end ExactDerandomization.Analysis

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ProbabilityHierarchy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Strictly forward substochastic matrices and the hierarchy of probability rewards.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Hie
noncomputable section
open Analysis Finset

lemma fromrad (M x i) (h:i < M) :
    radix M x i / M=x ∧ radix M x i % M=i := by
  simp [radix,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,Nat.add_mul_div_left i x (show 0<M by omega)]
lemma inside {M x j : ℕ} {S : Domain} (h:x∈S) (e:j<M) : radix M x j∈copyZone M S :=
    mem_image.2 ⟨(x,j),mem_product.2 ⟨h,mem_range.2 e⟩,rfl⟩
lemma repr_copy {M x} {S:Domain} (h:x∈copyZone M S) :
    ∃ y∈S,∃ j<M, x=radix M y j := by
  obtain ⟨⟨y,j⟩,e,rfl⟩:=mem_image.1 h
  exact ⟨y,(mem_product.1 e).1,j,mem_range.1 (mem_product.1 e).2,rfl⟩
lemma member_copy {M x} {S:Domain} (h:0<M) :
    x∈copyZone M S ↔ x/M∈S := by
  constructor
  · intro h; obtain ⟨y,e,j,k,rfl⟩:=repr_copy h; rwa [(fromrad M y j k).1]
  intro he
  simpa [radix,Nat.mod_add_div] using inside he (Nat.mod_lt x h)
end
end ExactDerandomization.Hie

end

section

namespace ExactDerandomization.Hie
noncomputable section
open Analysis Finset

namespace Prize

variable (n : ℕ) [Fact n.Prime]

lemma par (H : Prize) (k) : (H.iterate n k).P.p=H.P.p := by
  induction k with
  | zero=>rfl
  | succ k ih=>exact ih

end Prize
end
end ExactDerandomization.Hie

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ProbabilityAtoms
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Rank cutoffs, bounded row atoms, and their Lipschitz estimates.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.At
noncomputable section
open Analysis Hie Finset

lemma rate0 : rate 0=1 := by norm_num [rate]

end
end ExactDerandomization.At

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_CompressionBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Row compression, shutdown thresholds, and accumulated approximation error.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! Scalar, entry and row helpers for the full-array compression. -/
namespace ExactDerandomization.Buf
noncomputable section
open Analysis At Hie Finset

/- scalar helpers -/
lemma addnear {x x' y y' a b:ℝ} (h : |x-x'|≤a) (e : |y-y'|≤b) :
    |x+y-(x'+y')|≤a+b := by
   rw [show x+y-(x'+y')=(x-x')+(y-y') by ring]
   exact (abs_add_le ..).trans (add_le_add h e)
lemma ht_near (x : ℝ) (p : Pt) : ht p≤x ↔ near x p 0 := by simp [ht,near]
lemma near_add {v w p q c d} (h:near c v w) (e:near d p q) :
    near (c+d) (v+p) (w+q) := ⟨addnear h.1 e.1,addnear h.2 e.2⟩
lemma ht_add (p q) : ht (p+q)≤ ht p+ht q := by
   have e := near_add ((ht_near (ht p) p).1 le_rfl) ((ht_near (ht q) q).1 le_rfl)
   rw [add_zero] at e; exact (ht_near ..).2 e

end
end ExactDerandomization.Buf

end

section

/-! Row update with thresholds capped at 4. While the gate is below
permanent shutdown this cap has no effect on the exceptional representation;
the actual calculation can use a buffered shutdown test emptying its real
slots on detecting u > 2. Our analysis uses the full map before that emptying. -/
namespace ExactDerandomization.Buf
noncomputable section
open Analysis At Hie Finset

namespace Params
variable (p : Params)

lemma U_nn (v : Blob) : 0 ≤ p.U v := by unfold U; have :=rank_nn p.S (fun i=> ht (v.ts i)) p.n; grind
lemma U_four (v : Blob) : p.U v ≤ 4 := min_le_left ..
lemma Z_w (v : Blob) : p.U v≤p.Z v∧ p.Z v≤3*p.U v ∧ p.Z v≤4 := by
  have h:=p.U_nn v; have e:=p.U_four v
  unfold Z; grind
lemma Z_nn (v : Blob) : 0≤p.Z v := (p.U_nn v).trans (p.Z_w v).1

end Params

end
end ExactDerandomization.Buf

end

section

/-! Compression run, preloss and beginning of the comparison. -/
namespace ExactDerandomization.Buf
noncomputable section
open Analysis At Hie Finset

namespace Run
variable (r : Run)

lemma base_mid (i) : 0≤(r.mid i).base ∧ (r.mid i).base≤4 := by
  cases i with
  | zero=>simp [mid]
  | succ i=>exact ⟨Params.Z_nn ..,(Params.Z_w ..).2.2⟩

end Run
end
end ExactDerandomization.Buf

end

section

/-! Clamped row run. Since U is capped, the actual row is allowed a
shutdown test, discarding the real slots upon detecting U>1. -/
namespace ExactDerandomization.Buf
noncomputable section
open Analysis At Hie Finset

namespace Run
variable (r : Run)
lemma actual_push (R kap i) : r.actual R kap (i+1)=r.taken i (r.actual R kap i) (R i) (kap i) := rfl
lemma actual_base (R kap i) :
 (r.actual R kap (i+1)).base=(r.pm i).Z (r.shifted i (r.actual R kap i)) := by
   rw [r.actual_push]; unfold taken; split <;> rfl
lemma actual_closed (R kap i) :
   0≤(r.actual R kap i).base ∧ (r.actual R kap i).base≤4 := by
   cases i with
   | zero=>exact r.base_mid _
   | succ i=>rw [r.actual_base]; exact ⟨Params.Z_nn ..,(Params.Z_w ..).2.2⟩

end Run

end
end ExactDerandomization.Buf

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_RecursivePrograms
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD _root_.OAI.ExactDerandomization.Relay.instWireInt
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.Reed.Board.centeral _root_.OAI.ExactDerandomization.Reed.Board.numbers _root_.OAI.ExactDerandomization.Sub.decname
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Measured stack encodings and the realization of recursive programs with simultaneous space bounds.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! Measured encodings. `cord` appends with overhead on just the new
piece, not the previously suspended stack. -/
namespace ExactDerandomization.Relay
open Counter

lemma lb_one : lb 1=1 := rfl

end ExactDerandomization.Relay

end

section

namespace ExactDerandomization.Relay
open Counter

export Wire (enc dec)

end ExactDerandomization.Relay

end

section

namespace ExactDerandomization.Relay
open Counter

lemma forNat_cons {α} (f:α→α) (x : α) (n : ℕ) :
    forNat (fun _=>f) x (n+1)=forNat (fun _=>f) (f x) n := by
   induction n with
   | zero=> rfl
   | succ n ih=>
     rw [forNat,ih]
     rfl

end ExactDerandomization.Relay

end

section

/-! A local recipe layer, with spans accounting for numerical clock difference.
The allowance gap pays for both immediate structural information and any
overshoot in requested precision. -/
namespace ExactDerandomization.Relay
open Counter

lemma movespan {c d t j h e : ℕ} (u:span c d t j h) (hh:d ≤ e) :
    span c e t j h:= u.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hh) _)

namespace Lot
variable (l:Lot)

lemma Mane.spots {l c b d q p a y} (h:Mane l c b d q p a y) : l.state c b a ∧ l.state c b y:=
   by induction h <;> grind

lemma Mane.mono {l c b d q p a y} (h:Mane l c b d q p a y) {D}
   (he:c ≤ D) (hp:1 ≤ c) :
     Mane l D b d q p a y := by
   have hs {v:Site} (e:l.state c b v) : l.state D b v:=⟨e.1,span_mono e.2 he hp⟩
   have ht {v t} (e:l.jump c b d v t) : l.jump D b d v t:=⟨e.1,span_mono e.2 he hp⟩
   induction h
   · apply Mane.edit (by assumption) (hs ‹_›) (hs ‹_›)
   · rename_i q' e f _ _ _ g
     exact .toss e f (hs ‹_›) (hs ‹_›) (ht ‹_›) g
   · exact .seq (by assumption) (by assumption)
   · exact .yes (by assumption) (by assumption)
   · exact .no (by assumption) (by assumption)
   · exact .more (by assumption) (by assumption) (by assumption)
   · exact .stop (by assumption) (hs ‹_›)

theorem Mane.issue {l c b d q p a y} (h:Mane l c b d q p a y) (hb:b=l.book q) (hu:q≤l.F.limit)
   (ht : ∀ x, l.F.meter x=charge c (l.book x).w (l.book x).t) :
     Boots l.x l.F l.P q p a y:= by
   have hs {v:Site} (e:l.state c b v) : l.F.atm q v := by
     refine ⟨hu,e.1,?_⟩
     rw [ht q,← hb]
     obtain ⟨-,he⟩:= e; unfold span charge at *; omega
   have he {v t} (e:l.jump c b d v t) : l.F.pull q v t := by
      obtain ⟨hz,hu⟩:= e
      have hl: (b.w-(l.book t).w)+(l.book t).w=b.w:=by omega
      unfold Fare.pull; rw [ht t,ht q,← hb]; unfold span charge at *
      nlinarith [congrArg (fun w=> c*c*w) hl]
   induction h
   · exact .edit (by assumption) (hs ‹_›) (hs ‹_›)
   · rename_i q' e f _ _ _ g
     exact .toss e f (hs ‹_›) (hs ‹_›) (he ‹_›) g
   · exact .seq (by assumption) (by assumption)
   · exact .yes (by assumption) (by assumption)
   · exact .no (by assumption) (by assumption)
   · exact .more (by assumption) (by assumption) (by assumption)
   · exact .lend (by assumption) (hs ‹_›)

end Lot

lemma marked (o h) : mark (enc (o,(h:ℕ)))=o := by simp [mark]
lemma unseats0 (o h) : unseat (enc ((o:ℕ),h))=(h:ℕ) :=by simp [unseat]
lemma holdcap {c C g o} {a : ℕ} {d t j k : ℕ}
   (h:span C d j k (lb a+1)) (e:span c d t j (lb o+1))
   (hh:2*c+C≤g) (hc:1≤ c) (hx:1≤ C) :
     span g d t k (lb (enc (o,a))+1) := by
   have h1:=lax h (m:=1) (show 1*C≤g by omega) hx
   have h2:=lax e (m:=2) (show 2*c≤g by omega) hc
   have he : lb (enc (o,a)) ≤2*lb o+lb a+2:=measure_pair o a
   have hl:= Nat.mul_le_mul_left (g*d) (show C+c≤g by omega)
   unfold span
   nlinarith

namespace Cog
variable (f:Cub Slip ℕ)

lemma hitmark {x q o r} (h:f.f x (q,o)=r) (a:Site) :
     locate f x (q,hold o a)=(r,a):=by simp [locate,hold,marked,unseats0,h]

lemma focus_word {l c w j d r p a y} (h:Lot.Mane l c ⟨w,j⟩ d r p a y)
    {C g o t q} (he:f.f l.x (q,o)=r)
    (hr:span C d t j (lb o+1))
    (hf:d≤w) (hz:2*C+c≤g) (hc:1≤ c) (hu:1≤ C) :
    Lot.Mane l g ⟨w,t⟩ d q (focus f p) (hold o a) (hold o y):= by
   have ha {a : Site} (h:l.state c ⟨w,j⟩ a) : l.state g ⟨w,t⟩ (hold o a):=
      ⟨h.1, holdcap h.2 (movespan hr hf) hz hu hc⟩
   have hs {a q} (h:l.jump c ⟨w,j⟩ d a q) : l.jump g ⟨w,t⟩ d (enc (o,a)) q := by
      refine ⟨h.1,holdcap h.2 (movespan hr ?_) hz hu hc⟩
      have hp :(l.book q).w+d ≤ w:=h.1; dsimp only; omega
   induction h
   · rename_i e ha1 ha2
     apply Lot.Mane.edit _ (ha ha1) (ha ha2)
     simp [locate,hold,e,marked,unseats0,he]
   · rename_i q' e y1 ha1 ha2 h3 h4
     refine Lot.Mane.toss ?_ ?_ (ha ha1) (ha ha2) (hs h3) h4
     all_goals simp only [hold,marked,unseats0,he,e,y1]
   · exact .seq (by assumption) (by assumption)
   · rename_i e h ih
     refine .yes ?_ ih; simp only [guard0,hitmark f he,e]
   · rename_i e h ih
     refine .no ?_ ih; simp only [guard0,hitmark f he,e]
   · rename_i e h h' ih ih'
     refine .more ?_ ih ih'; simp only [guard0,hitmark f he,e]
   · rename_i e h; refine .stop ?_ (ha h); simp only [guard0,hitmark f he,e]

end Cog
end ExactDerandomization.Relay

end

section

namespace ExactDerandomization.Relay

variable {α β : Type} [Wire α] [Wire β]

lemma gear_at (f:PT (Lore α) Bool) (h:Kn f) (x q a c) :
   (gear f h).f x (q,Pause a c)=f x (q,a) := by simp [gear,Pause]
lemma etches (f:PT (Lore α) β) (h:Kn f) {l : Lot} {c b d q i j w}
    (hz:f l.x (q,i)=j) (hv:l.state c b (Pause i w)) (hy:l.state c b (Pause j w)) :
    Lot.Mane l c b d q (etch f h) (Pause i w) (Pause j w):=
   .edit (by simp [topNote,Pause,hz]) hv hy

end ExactDerandomization.Relay

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_DyadicArithmetic
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Fret.Seats.home _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.Reed.Board.centeral _root_.OAI.ExactDerandomization.Reed.Board.numbers _root_.OAI.ExactDerandomization.Sub.decname
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Redundant dyadic digits, signed arithmetic, and bounded-precision numerical queries.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! signed/word arithmetic -/
namespace ExactDerandomization.Relay
open Counter

variable {α} [Wire α]
lemma Zbound (x:ℤ) {k:ℕ} (h:x.natAbs < 2^k)(hs:1≤k):
    lb (enc x)≤3*k+2:=by
   have hu:lb x.toNat≤k:=modest (by omega) hs
   have hv:lb (-x).toNat≤k:=modest (by omega) hs
   have he:lb (enc x)≤2*lb x.toNat+lb (-x).toNat+2:=bead_small _ _
   omega

end ExactDerandomization.Relay

end

section

/-! Finite-horizon redundant digit contract. -/
namespace ExactDerandomization.Rill
open Relay Counter Finset

lemma safe_d {w V H} (h:Checked w V H){t}(he:t≤H): (dsign w t).natAbs≤6 := by
    have hh := abs_le.1 (h.2 t he)
    have hv : |(dsign w t:ℝ)|≤6:= by
      cases t with
      | zero=>
        simp [dsign,pow_zero] at *
        obtain ⟨ha,hb⟩:=abs_le.1 h.1
        rw [abs_le]; constructor <;>linarith
      | succ t=>
        obtain ⟨ha,hb⟩:=abs_le.1 (h.2 t (by omega)); obtain ⟨hz,hx⟩:=hh
        rw [pow_succ] at hz hx
        simp [dsign,abs_le]; constructor <;> linarith
    have hg := abs_le.1 hv; have ht: -(6:ℤ)≤dsign w t ∧ dsign w t≤ 6:=by exact_mod_cast hg
    omega
lemma slate_le (v:ℤ){k}(h:v.natAbs ≤ k) : enc v≤bead k k:= by
    apply bead_mono <;> omega
namespace Port
variable (p:Port)

lemma alone (hp:p.OK) (t c:ℕ) {x} (_:1 ≤ c)(h:lb x+1 ≤ c*c) :
   p.l.state c ⟨p.w,t⟩ (p.s x):=by
   refine ⟨hp.2.2,?_⟩
   have hu : 1≤p.w:=hp.1.trans_le hp.2.1
   unfold span; dsimp only <;> nlinarith [Nat.mul_le_mul_left (c*c) hu]

lemma stale (hp:p.OK) (t c:ℕ) (h:20 ≤ c):
   p.l.state c ⟨p.w,t⟩ (p.s 0):=p.alone hp t c (by omega) (by rw [lb_zero]; nlinarith)

end Port

lemma sumsign (w:Tape)(H:ℕ):
    ∑ i ∈ range (H+1), dsign w i*(2:ℤ)^(H-i)= w H:=by
   induction H with
   | zero=> simp [dsign]
   | succ H ih=>
      have hu :
          ∑ i∈range (H+1),dsign w i*2^(H+1-i) = w H*2:=by
         rw [← ih,sum_mul]
         apply sum_congr rfl; intro i hi
         have hh:=mem_range.1 hi
         rw [show H+1-i=H-i+1 by omega,pow_succ,mul_assoc]
      rw [sum_range_succ,hu]
      simp [dsign] <;> ring

lemma suffixes (w:Tape)(H:ℕ):
    ∑ i ∈ range (H+1), dsign w (H-i)*(2:ℤ)^i=w H:=by
    rw [← sumsign w H]
    let f(i:ℕ) := dsign w i*(2:ℤ)^(H-i)
    have he : ∑ i ∈ range (H+1), f i=∑ i∈range (H+1),f (H-i):=by

       symm; simpa using sum_range_reflect f (H+1)
    rw [show ∑ i ∈ range (H+1), dsign w i*(2:ℤ)^(H-i) =∑ i∈range (H+1),f (H-i) from he]
    apply sum_congr rfl; intro i hi; have hx:= mem_range.1 hi
    simp [f,show H-(H-i)=i by omega]
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter Finset
namespace Oven
variable (p:Oven)(a:Port)

lemma bank_step (w:ℕ→Tape) (H x i:ℕ): bank w H x (i+1)= bank w H x i+(2:ℤ)^x*dsign (w i) (H-x):=
   sum_range_succ _ _

lemma ave (w:DW)(H x:ℕ)(b:Bool)(i:ℕ):
    p.perch a w H x b (i+1) = score b (p.perch a w H x b i) (dsign (w b i) (H-x)):=by
   cases b <;> simp [score,perch,plusone,chT,chF,chart,bank_step,add_assoc]

lemma enrol (w:DW)(H x q):
    hoop a.l.x (q,p.chT a w H x (p.labels a true))= p.chF a w H x 0:=rfl
lemma progress (w:DW)(H x q):
    march a.l.x (q,p.chF a w H x (p.labels a false))=p.chT a w H (x+1) 0:=by
   simp [march,chF,chT,chart,evenH,sums,bank,sum_range_succ,pow_succ]
lemma sum_data (w:ℕ→Tape) (n t:ℕ) :
    sums w n t (t+1)=∑ i∈range n,w i t:=by
    rw [sums]; unfold bank; rw [sum_comm]
    refine sum_congr rfl fun j hj=>?_
    simpa [mul_comm] using suffixes (w j) t
lemma finished (w:DW)(H):
   p.chT a w H (H+1) 0= (H+1,2^(H+1),0,
                ∑ i∈range (p.labels a true),w true i H, ∑ i ∈ range (p.labels a false),w false i H):= by
   simp [chT,chart,evenH,sum_data,bank]

namespace Thaw
variable {p a k w F T}(h:p.Thaw a k T w F)
include h
lemma windy {b H i m}(ht:H≤p.ext a T)(hv:m≤p.labels a b):
   |bank (w b) H i m| ≤ 6*(m:ℤ)*2^i:=by
   induction m with
   | zero=> simp [bank]
   | succ m ih=>
     have he:=ih (by omega)
     have hp := safe_d (h.child b m hv).1 (show H-i≤p.ext a T by omega)
     have hm : |dsign (w b m) (H-i)|≤(6:ℤ):= by
       rw [abs_le]; omega
     rw [bank_step]
     apply le_trans (abs_add_le _ _)
     push_cast
     rw [abs_mul,abs_of_nonneg (show 0 ≤ (2:ℤ)^i by positivity)]
     nlinarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ (2:ℤ)^i by positivity)]

lemma timed {b H i}(ht:H≤p.ext a T):
    |p.evenH a w b H i| ≤ 6*p.labels a b*((2:ℤ)^i-1):=by
    induction i with
    | zero=>simp [evenH,sums]
    | succ i ih=>
      have hh:p.evenH a w b H (i+1) =
         p.evenH a w b H i+bank (w b) H i (p.labels a b):=sum_range_succ _ _
      rw [hh,pow_succ]
      apply le_trans (abs_add_le _ _)
      linarith [h.windy (b:=b) (i:=i) ht le_rfl]

lemma cutL {b H i n}(ht:H≤p.ext a T)(he:n≤p.labels a b):
    lb (enc (p.evenH a w b H i+bank (w b) H i n)) ≤ 3*(5+k*a.d+i)+2:= by
    let m:=p.labels a b
    let v:=p.evenH a w b H i+bank (w b) H i n
    apply Zbound _ _ (by omega)
    have hp: |v|≤12*m*(2:ℤ)^i:= by
       unfold v
       apply (abs_add_le ..).trans
       have hc: (n:ℤ) ≤ m:=by exact_mod_cast he
       have hh: |p.evenH a w b H i|≤6*m*((2:ℤ)^i-1):=h.timed ht
       nlinarith [h.windy (i:=i) ht he,mul_le_mul_of_nonneg_right hc (show 0 ≤ (2:ℤ)^i by positivity)]
    have hc: v.natAbs ≤ 12*m*2^i:=by
       have hg : ((v.natAbs:ℕ):ℤ)=|v|:=Int.natCast_natAbs v
       exact_mod_cast le_trans hg.le hp
    change v.natAbs < _
    rw [pow_add,pow_add]
    have hz:= h.count b
    change m < _ at hz
    apply hc.trans_lt
    apply Nat.mul_lt_mul_of_pos_right (show 12*m<2^5*2^(k*a.d) by omega) (by positivity)

lemma seed_size {b H i n}(ht:H≤p.ext a T)(hn:n≤p.labels a b):
    lb (enc (p.perch a w H i b n))+1 ≤ 200*(i+k*a.d):= by
   have he:k*a.d≥1:=by have hk:=h.pos; have hh:=h.ht.1; exact Nat.mul_pos (by omega) hh
   have h1:=lb_shift i; have h2:=lb_le_inc i
   have hg:=modest (lt_of_le_of_lt hn (h.count b)) he
   have hi(x y:ℤ) (he1:lb (enc x)≤3*(5+k*a.d+i)+2)(he2:lb (enc y)≤3*(5+k*a.d+i)+2):
          lb (enc ((i,2^i,n,x,y):Comb))+1 ≤ 200*(i+k*a.d):=by
     have hq0:=measure_pair x y
     have hq1:=measure_pair n (x,y)
     have hq2:=measure_pair ((2:ℕ)^i) (n,x,y)
     have hq3:=measure_pair i ((2:ℕ)^i,n,x,y)
     change Relay.measure _+1≤_
     change Relay.measure x≤_ at he1
     change Relay.measure y≤_ at he2
     change Relay.measure ((2:ℕ)^i)=_ at h1
     change Relay.measure i≤_ at h2
     change Relay.measure n≤_ at hg
     omega
   cases b
   · exact hi _ _ (h.cutL ht le_rfl) (h.cutL ht hn)
   exact hi _ _ (h.cutL ht hn) (h.cutL ht (Nat.zero_le _))

end Thaw
end Oven
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter Finset
namespace Oven

namespace Thaw

variable {p:Oven} {a:Port} {k w F T}(h:p.Thaw a k T w F)
include h
omit h in
lemma age {t}(ht:t≤T):p.ext a t≤p.ext a T:= Nat.add_le_add_right ht _

lemma mounted {b T' t i n} (ht:t≤T)(he:T'=p.ext a t)(hi:i≤T'+1) (hn:n≤p.labels a b):
    span (bill k) a.d t (T'-i) (lb (enc (p.perch a w T' i b n))+1):= by
   have hc := h.seed_size (T:=T) (ht:=he ▸ (Oven.Thaw.age (p := p) (a := a) ht)) (i:=i) hn
   have hw:= h.pos; have hs := h.low; have hp:= h.ht.1
   let j:=T'-i
   have hj:j+i ≤ t+k*a.d+1:=by
      unfold j; unfold ext at he; omega
   unfold span bill
   change _ + 500*k*j ≤ _
   have hu:200 ≤500*k:=by omega
   have hl:(500*k)*(k+2) ≤500*k*(500*k):=by nlinarith
   have hz:(500*k)*(k*a.d+1)+200*k*a.d≤(500*k)*(500*k)*a.d:=by
        nlinarith [Nat.mul_le_mul_right a.d hl,Nat.mul_le_mul_left k hp]
   nlinarith [Nat.mul_le_mul_right i hu,Nat.mul_le_mul_left (500*k) hj]
lemma admits {b H t i n} (ht:t≤T)(he:H=p.ext a t)(hi:i≤H+1)(hn:n≤p.labels a b):
    a.l.state (price k) ⟨a.w,t⟩ (a.s (enc (p.perch a w H i b n))) := by
    refine ⟨h.ht.2.2,?_⟩
    have hc0:= h.pos
    have hp:1≤bill k:=by unfold bill; omega
    apply movespan _ h.ht.2.1
    have hs:=span_mono (h.mounted ht he hi hn) (D:=price k) (by unfold price; omega) hp
    unfold span price at *
    dsimp only at *
    omega

omit h in
lemma postcardQ (t): p.era a.l.x (postcard a.info t)=p.ext a t:=by simp [era, postcard,ext]
omit h in
lemma frameon (b:Bool) (H i n:ℕ) : (p.perch a w H i b n).1=i ∧ (p.perch a w H i b n).2.2.1=n:= by
    cases b <;> simp [perch,chT,chF,chart]

lemma frequent (b:Bool) {H t i n} (ht:t≤T)(he:H=p.ext a t)(hi:i≤H)(hn:n<p.labels a b):
    a.comp t (price k) (p.per b) (a.s (enc (p.perch a w H i b n)))
                                      (a.s (enc (p.perch a w H i b (n+1)))):= by
   let o:= p.perch a w H i b n
   let z:=p.rel a b n
   let f:=p.scans b
   have hv : z.comp (H-i) k f (z.s 0) (z.s (enc (dsign (w b n) (H-i)))) :=
               (h.child b n hn).2.digits _ ((Nat.sub_le ..).trans (he ▸ (Oven.Thaw.age (p := p) (a := a) ht)))
   let g (b:Bool) :Cub Slip ℕ := ⟨p.pointer b,p.pointerK b⟩
   have hh:p.pointer b a.l.x (postcard a.info t, enc o)=postcard z.info (H-i):= by
      have hr:o.2.2.1=n:=((frameon (p := p) (a := a) (w := w)) b H i n).2
      have hz:o.1=i:=((frameon (p := p) (a := a) (w := w)) b H i n).1
      dsimp only [pointer]; rw [dec_round,hr,hz,(postcardQ (p := p) (a := a)),← he]
      simp [rel,postcard,z]
   have ht1:=h.pos
   have hw:a.comp t (price k) (Cog.focus (g b) (p.scans b))
       (hold (enc o) (z.s 0)) (hold (enc o) (z.s (enc (dsign (w b n) (H-i))))) :=
         Cog.focus_word _ hv hh (h.mounted ht he (Nat.le_trans hi (by omega)) hn.le) h.ht.2.1
           (by unfold price bill; omega) (by omega) (by unfold bill; omega)
   refine .seq ?_ (.seq hw ?_)
   · exact etches _ _ (i:=o) rfl (h.admits ht he (hi.trans (by omega)) hn.le) hw.spots.1
   refine etches _ _ (i:=((enc o,enc (dsign (w b n) (H-i))):ℕ×ℕ))
                  ?_ hw.spots.2 (h.admits ht he (show i ≤ H+1 by omega) hn)
   simp [backq,o, p.ave]

omit h in
lemma testH (b:Bool)(H i n t):
   (gear _ (p.testK b)).f a.l.x (postcard a.info t,Pause (p.perch a w H i b n) a.src)=
                  decide (n<p.labels a b):=by
   rw [gear_at]; simp [test,postcard,((frameon (p := p) (a := a) (w := w)) b H i n).2,labels]

lemma throughoutH {H t i n} (b:Bool)(ht:t≤ T) (he:H=p.ext a t)(hi:i≤H)(hn:n≤p.labels a b):
     a.comp t (price k) (p.throughout b)
       (Pause (p.perch a w H i b n) a.src)
       (Pause (p.perch a w H i b (p.labels a b)) a.src) := by
   induction hn using Nat.decreasingInduction with
   | self=> exact .stop (by rw [(testH (p := p) (a := a) (w := w))]; simp) (h.admits ht he (hi.trans (by omega)) le_rfl)
   | of_succ n hf ih=> exact .more (by rw [(testH (p := p) (a := a) (w := w))]; simp [hf])
                                  (h.frequent b ht he hi hf) ih

lemma followQ {H i t}(ht:t≤T)(he:H=p.ext a t)(hi:i≤H):
   a.comp t (price k) p.coal (Pause (p.chT a w H i 0) a.src) (Pause (p.chT a w H (i+1) 0) a.src):=by
   have hz := h.throughoutH true ht he hi (Nat.zero_le _)
   have hu := h.throughoutH false ht he hi (Nat.zero_le _)
   have hp := h.admits ht he (Nat.succ_le_succ hi) (Nat.zero_le (p.labels a true))
   refine .seq hz (.seq ?_ (.seq hu ?_))
   · exact etches _ _ (p.enrol a w H i _) hz.spots.2 hu.spots.1
   exact etches _ _ (p.progress a w H i _) hu.spots.2 hp

omit h in
lemma icy (H i t):
   (gear _ p.stillK).f a.l.x (postcard a.info t,Pause (p.chT a w H i 0) a.src)=
                       decide (i ≤ p.ext a t):=by
    rw [gear_at]; simp [still,chart,chT,(postcardQ (p := p) (a := a)) t]

lemma gloveQ {H i t}(ht:t≤T)(he:H=p.ext a t)(hi:i≤H+1):
   a.comp t (price k) p.cold (Pause (p.chT a w H i 0) a.src)
                                  (Pause (p.chT a w H (H+1) 0) a.src):= by
   induction hi using Nat.decreasingInduction with
   | self=> exact .stop (by rw [(icy (p := p) (a := a) (w := w)),he]; simp) (h.admits (b:=true) (i:=H+1) (n:=0) ht he le_rfl (Nat.zero_le (p.labels a true)))
   | of_succ i hi ih=> exact .more (by rw [(icy (p := p) (a := a) (w := w)),← he]; simp; omega)
                          (h.followQ (i:=i) ht he (by omega)) ih

lemma finds {H t}(ht:t≤T)(he:H=p.ext a t):
   a.comp t (price k) p.astir (a.s 0) (Pause (p.chT a w H (H+1) 0) a.src):= by
   have hz := h.gloveQ ht he (Nat.zero_le _)
   refine .seq (etches (α:=ℕ) (i:=0) _ _ ?_ (a.stale h.ht t (price k) ?_) hz.spots.1) hz
   · simp [start,chT,chart,evenH,bank,sums]
   · have ht:=h.pos; unfold price bill; omega

end Thaw
end Oven
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter

lemma rangeQ (z:ℤ) : codeQ z≤ 31:=by unfold codeQ; omega
lemma resolve {n m:ℤ} (h: (n-2*m).natAbs ≤ 6) :
    diffd (codeQ n) (codeQ m)= n-2*m:=by
   unfold codeQ diffd; omega
lemma lifting {p c H q w R}(h:p.OK)(hv:100≤ c)(hh:Raised p c H q w)(he:Checked w R H):
     p.Feeds (liftarm q) (powder c) H w R:= by
   have hz(v :ℤ) : lb (codeQ v)+1≤ 8:= by
      have he:=lb_mono (rangeQ v); rw [show lb 31=5 by rfl] at he; omega
   refine ⟨he,⟨fun t ht=>?_⟩⟩
   have hc:c ≤ powder c:=by unfold powder; omega
   have hb : 1 ≤ c:= by omega
   let d:=dsign w t
   have hd: lb (enc d)+1 ≤ powder c * powder c:=by
      have he0:=lb_mono (slate_le _ (safe_d he ht))
      change lb (enc d)≤_ at he0
      have hh:lb capD≤20:=by decide
      change lb (bead 6 6)≤20 at hh
      nlinarith
   have hs(y:ℕ) := p.alone h t (powder c) (x:=y) (by omega)
   apply Lot.Mane.seq ((hh t ht).mono hc hb)
   by_cases hy:t=0
   · subst t
     apply Lot.Mane.yes
     · change (gear highZ highK).f _ (postcard p.info 0,Pause (codeQ (w 0)) p.src)=_
       rw [gear_at]; simp [highZ,postcard]
     · have hx:diffd (codeQ (w 0)) 0=dsign w 0:= by
           have he1:= safe_d he ht
           apply (resolve (n:=w 0) (m:=0) (by simpa [dsign] using he1)).trans
           simp [dsign]
       exact etches _ _ (i:=codeQ (w 0)) hx (((hh _ ht).mono hc hb).spots.2) (hs _ hd)
   · apply Lot.Mane.no
     · change (gear highZ highK).f _ (postcard p.info t,Pause (codeQ (w t)) p.src)=_
       rw [gear_at]; simp [highZ,postcard,hy]
     let G:Cub Slip ℕ:= ⟨_,earlyK⟩
     let a:=codeQ (w t)
     have ho:span 10 p.d t (t-1) (lb a+1):=by
        have hh:=h.1; have hz:=hz (w t)
        unfold span a; omega
     have hs0: p.comp t (powder c) (Cog.focus G q)
                 (hold a (p.s 0)) (hold a (p.s (codeQ (w (t-1))))) := by
       apply Cog.focus_word G (hh (t-1) (by omega)) ?_ ho h.2.1 (by unfold powder; omega) hb (by omega)
       simp [G,postcard,earlier]
     refine .seq ?_ (.seq hs0 ?_)
     · exact etches _ _ (i:=codeQ (w t)) rfl (((hh t ht).mono hc hb).spots.2) hs0.spots.1
     have hv := safe_d he ht
     rw [dsign,ite_eq_right hy] at hv
     exact etches _ _ (i:=((codeQ (w t),codeQ (w (t-1))):ℕ×ℕ)) ((resolve hv).trans (by simp [dsign,hy]))
                       hs0.spots.2 (hs _ hd)

end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter

namespace Coin

theorem place0 (a b)(h:1≤ b) : v (place a b)=(a:ℝ)/b:=by unfold v place; simp [show b-1+1=b by omega]
@[simp] lemma mul0 (a b):v (mult a b)=v a*v b:=by
    rw [mult,place0 _ _ (Nat.mul_pos (by omega) (by omega))]; simp only [v, Nat.cast_mul, Int.cast_mul]; rw [div_mul_div_comm]
@[simp] lemma add0 (a b):v (join a b)=v a+v b:=by
    rw [join, place0 _ _ (Nat.mul_pos (by omega) (by omega))]; simp only [v]; push_cast; field_simp
@[simp] lemma inv0 (a):v (inv a)=(v a)⁻¹:=by
   unfold inv; split
   · next he=> simp [he,v,ofZ]
   next he=>
     rw [place0 _ _ (by omega)]
     split
     · next h=>
       have ht: (a.1.natAbs:ℝ)=(a.1:ℝ):= by
          have he:a.1.natAbs=a.1.toNat:=by omega
          rw [he]; exact_mod_cast (show ((a.1.toNat:ℕ):ℤ)=a.1 by omega)
       rw [ht]; simp [v]
     · next h=>
       have ht: (a.1.natAbs:ℝ)=-(a.1:ℝ):= by
          have he:a.1.natAbs=(-a.1).toNat:=by omega
          rw [he]; exact_mod_cast (show (((-a.1).toNat:ℕ):ℤ)=-a.1 by omega)
       rw [ht]; simp only [v]; push_cast; field_simp
lemma low_eq (a b) : low a b=true ↔ v a ≤ v b:=by
   rw [v,v,div_le_div_iff₀ (by positivity) (by positivity),low,decide_eq_true_eq]
   norm_cast

@[simp] lemma min0 (a b):v (minimum a b)=min (v a) (v b):=by
    unfold minimum; split
    · next h=> simp [(low_eq _ _).1 h]
    · next h=> have ht:= low_eq a b; grind
@[simp] lemma max0 (a b):v (maximum a b)=max (v a) (v b):=by
    unfold maximum; split <;> have h:=low_eq a b <;> grind

lemma floorok (a:Coin): (floor0 a:ℝ)≤v a∧ v a ≤ (floor0 a:ℝ)+1:=by
   have h:(0:ℤ)<(a.2+1:ℕ):=by positivity
   have ht : 0<((a.2+1:ℕ):ℝ):=by positivity
   constructor
   · rw [v,le_div_iff₀ ht]
     exact_mod_cast (show floor0 a * ((a.2+1:ℕ):ℤ)≤ a.1 from (Int.le_ediv_iff_mul_le h).mp le_rfl)
   rw [v,div_le_iff₀ ht]
   have hp: a.1 < (floor0 a+1)*((a.2+1:ℕ):ℤ) := (Int.ediv_lt_iff_lt_mul h).mp (by dsimp only [floor0]; omega)
   exact_mod_cast hp.le

end Coin
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter Finset

namespace Meld
variable (p:Meld)
open Oven

variable (a:Port)

lemma profile {T w k F} (h: p.P.Thaw a k T w F) {H} (hz:H≤p.P.ext a T)(b:Bool) :
     |(fp p a w H b).v-tally p a F b| ≤ 2*(p.P.labels a b)/(2:ℝ)^H := by
   let n:=p.P.labels a b
   have he : 0< (2:ℝ)^H:=by positivity
   have hp (j:ℕ) (hi:j<n) : |(w b j H:ℝ)/(2:ℝ)^H-F b j|≤2/(2:ℝ)^H := by
      have h1 := (h.child b j hi).1.2 H hz
      rw [div_sub' (ne_of_gt he),abs_div,abs_of_pos he,div_le_div_iff_of_pos_right he]
      simpa [mul_comm] using h1
   unfold fp tally; rw [Coin.place0 _ _ (Nat.one_le_pow _ _ (by omega))]
   push_cast; rw [sum_div,←sum_sub_distrib]
   calc
     _ ≤ _ := abs_sum_le_sum_abs ..
     _ ≤ ∑ _∈range n,2/(2:ℝ)^H:=sum_le_sum fun j hj=> hp j (mem_range.1 hj)
     _= _ := by simp [n] <;> ring

lemma plugv (w:DW)(t):
   (p.plug a w t).v=2^t*(p.f.f a.l.x (a.info,p.fp a w (p.P.ext a t) true,p.fp a w (p.P.ext a t) false)).v:=by
   let H:=p.P.ext a t
   unfold plug result
   rw [p.P.finished]; dsimp only
   rw [show ((dec (postcard a.info t)):History)=(a.info,t) from Wire.eq _]
   have hm: min (2^(H+1)) (2^t)=2^t:=min_eq_right
                      (Nat.pow_le_pow_right (Nat.zero_lt_two) (by unfold H Oven.ext; omega))
   have hz(h): (2^(h+1))/2=(2:ℕ)^h:=by rw [pow_succ]; omega
   change (Coin.mult (Coin.ofZ ((min (_^(H+1)) (2^t):ℕ):ℤ)) _).v=_
   rw [hm]; unfold fp; simp only [Coin.mul0,Coin.ofv,hz]; norm_cast

theorem recipe {k T w F L V}(h:p.P.Thaw a k T w F)(hl:p.Lip a L V F):
    Checked (p.out a w) V T := by
   refine ⟨hl.on,fun t ht=>?_⟩
   let H:=p.P.ext a t
   let E:= (2:ℝ)^t
   let D:= (2:ℝ)^H
   let x:=p.fp a w H true
   let y:=p.fp a w H false
   have h1 := p.profile a h (Oven.Thaw.age (p := p.P) (a := a) ht) true
   have h2 := p.profile a h (Oven.Thaw.age (p := p.P) (a := a) ht) false
   have hu:=hl.ht; have hg:=hl.rate; push_cast at hg
   let M:=(2:ℝ)^p.P.margin.f a.l.x a.info
   let n:ℝ:=p.P.labels a true; let m:ℝ:=p.P.labels a false
   let e:=|x.v-p.tally a F true|; let d:=|y.v-p.tally a F false|
   change e≤ 2*n/D at h1
   change d≤ 2*m/D at h2
   have hv:0<D:=by dsimp [D] <;> positivity
   have he1:1≤ E:=one_le_pow₀ (by norm_num)
   have hm:1≤ M:=one_le_pow₀ (by norm_num)
   have hn:0≤n:=by dsimp [n] <;> positivity
   have hn2:0 ≤ m:=by dsimp [m] <;> positivity
   have hp:D=E*M:=by unfold D H Oven.ext; rw [pow_add]
   change L*4*(n+m+1) ≤ M at hg
   have hh : 2*(n+m)≤D:= by nlinarith [mul_le_mul_of_nonneg_right hu (show 0≤n+m by linarith)]
   rw [le_div_iff₀ hv] at h1 h2
   have hh1:e≤1:=by nlinarith
   have hh2:d≤1:=by nlinarith
   have heq:=hl.met _ _ hh1 hh2
   let Z:=(p.f.f a.l.x (a.info,x,y)).v
   change |Z-V|≤L*(e+d) at heq
   have hr:E*(L*(e+d)) ≤ 1:=by
      have h0: E* (L*(e+d))*D ≤ E*(L*(2*n+2*m)) :=by
          have hx := mul_le_mul_of_nonneg_left
                  (show (e+d)*D≤ 2*n+2*m by linarith)
                  (show 0≤ E*L by apply mul_nonneg <;> linarith)
          nlinarith
      have hx : E*(L*(2*n+2*m)) ≤ D:= le_trans (mul_le_mul_of_nonneg_left
                  (show L*(2*n+2*m)≤ M by nlinarith) (show 0≤E by linarith)) hp.symm.le
      nlinarith
   have heq1:|E*Z-E*V|≤1:=by
        rw [←mul_sub,abs_mul,abs_of_nonneg (show 0≤E by linarith)]
        exact (mul_le_mul_of_nonneg_left heq (show 0≤E by linarith)).trans hr
   have hz:=Coin.floorok (p.plug a w t)
   rw [p.plugv] at hz
   let Y:ℝ:=p.out a w t
   change Y ≤ E*Z ∧ E*Z≤Y+1 at hz
   change |Y-E*V| ≤2
   rw [abs_le] at heq1 ⊢; constructor <;> linarith

theorem stream {k T w F L V}(h:p.P.Thaw a k T w F)(hl:p.Lip a L V F):
    a.Feeds p.cooked (powder (price k)) T (p.out a w) V := by
   have hs:=h.pos
   have hp:100≤price k:=by unfold price bill; omega
   apply lifting h.ht hp _ (p.recipe a h hl)
   intro t ht
   have hz:= h.finds ht rfl
   have hB: lb (codeQ (p.out a w t))+1≤ price k*price k:=by
     have hq:=lb_mono (rangeQ (p.out a w t))
     rw [show lb 31=5 by rfl] at hq; nlinarith
   exact .seq hz (etches _ _ rfl hz.spots.2 (a.alone h.ht t (price k) (by omega) hB))

end Meld
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter Analysis Finset

lemma rankN_v (S:Finset ℕ)(p:ℕ→ℕ)(k:ℕ):
   (rankN S p k:ℝ)=rank S (fun i=>(p i:ℝ)) k:=by unfold rankN; exact Classical.choose_spec (existsN S p k)

lemma aboveN {S p k i}:
    i < rankN S p k ↔ k < countgt S p i:= by
   classical
   have h1:= @rank_gt ℕ S (fun j=>(p j:ℝ)) k (i:ℝ) (Nat.cast_nonneg _)
   rw [←rankN_v] at h1
   simpa [countgt] using h1
lemma topN {S p k i}(h:0 < i):
    i ≤ rankN S p k ↔ k < countge S p i:= by
   classical
   have h1:= @rank_ge ℕ S (fun j=>(p j:ℝ)) k (i:ℝ) (by exact_mod_cast h)
   rw [← rankN_v] at h1
   simpa [countge] using h1

lemma earns {S p k i}(h:emin S p k i):
    p i=rankN S p k∧0 < rankN S p k:=by
    have he: rankN S p k ≤ p i:=le_of_not_gt (mt aboveN.1 (not_lt_of_ge h.2.1))
    have hg: p i ≤ rankN S p k:=(topN h.1).2 h.2.2
    exact ⟨le_antisymm hg he,lt_of_lt_of_le h.1 hg⟩
lemma excels {S p k}(h:0 < rankN S p k):∃ i∈S,emin S p k i:= by
   classical
   let f:=fun j=>(p j:ℝ)
   have hh:=rank_member S f k
   unfold f at hh; rw [← rankN_v] at hh
   rcases mem_insert.1 hh with h1|h1
   · have hz: (0:ℝ)<↑(rankN S p k):=by exact_mod_cast h
     linarith
   obtain ⟨i,hi,e⟩:= mem_image.1 (mem_filter.1 h1).1
   have hk:p i=rankN S p k:= by exact_mod_cast e
   refine ⟨i,hi, hk.symm ▸ h, Nat.le_of_not_lt (by
      rw [← aboveN,hk]
      simp), (topN (hk.symm ▸ h)).1 hk.le⟩

lemma scaled_rank {S:Finset ℕ} {p:ℕ→ℝ}{k:ℕ}{L:ℝ}(h:0<L):
    rank S (fun i=>L*p i) k=L*rank S p k:= by
   classical
   let a:=rank S (fun i=>L*p i) k
   let b:=rank S p k
   have h1:=rank_nn S p k
   have h2:=rank_nn S (fun i=>L*p i) k
   change a=L*b
   by_contra! hx
   rcases lt_or_gt_of_ne hx with ht|ht
   · have hz:a/L<b:=(div_lt_iff₀ h).2 (by linarith)
     have hm:= (rank_gt (div_nonneg h2 h.le)).1 hz
     simp only [div_lt_iff₀ h] at hm
     suffices a<a by linarith
     rw [show a<a↔ k<(S.filter (fun i=>a<L*p i)).card from rank_gt h2]
     simpa only [a,mul_comm L] using hm
   · have dm:L*b<a:=ht
     have hm:= (rank_gt (mul_nonneg h.le h1)).1 dm
     suffices b<b by linarith
     apply (rank_gt h1).mpr
     simpa [h] using hm

lemma clipped_rank (S:Finset ℕ)(p:ℕ→ℝ)(k:ℕ) :
    rank S (fun i=>max 0 (p i)) k=rank S p k:= by
   classical
   let a:=rank S (fun i=>max 0 (p i)) k; let b:=rank S p k
   have h1:0≤a:=rank_nn ..; have h2:0≤b:=rank_nn ..
   by_contra hn
   change a≠b at hn
   rcases lt_or_gt_of_ne hn with he|he
   · have hm:= (rank_gt h1).mp he
     apply (lt_irrefl a)
     apply (rank_gt h1).mpr
     simpa only [lt_max_iff,not_lt.mpr h1,false_or] using hm
   · have e:= show b<a from he
     have hm:= (rank_gt h2).mp e
     apply (lt_irrefl b)
     apply (rank_gt h2).mpr
     simpa only [lt_max_iff,not_lt.mpr h2,false_or] using hm

lemma sweepV {S:Finset ℕ}{f:ℕ→ Tape}{V:ℕ→ℝ}{k H}
    (h:∀ i∈S,Checked (f i) (V i) H):
    Checked (fun t=> (rankN S (fun i=> (f i t).toNat) k:ℤ)) (rank S V k) H:=by
   have hp:=rank_nn S V k
   refine ⟨by rw [abs_of_nonneg hp]; exact rank_le (by norm_num) (fun i hi=> (abs_le.1 (h i hi).1).2),
              fun t ht=>?_⟩
   let a(i):ℝ:=f i t
   have hz:= rank_lip (s:=S) (f:=a) (g:=fun i=>2^t * V i) (K:=k) (show (0:ℝ)≤2 by norm_num)
                (fun i hi=>(h i hi).2 t ht)
   have he : (fun i=>max 0 (a i))=(fun i=> ((f i t).toNat:ℝ)):=by
       ext i; by_cases hk:0≤ f i t
       · rw [max_eq_right (by dsimp [a]; exact_mod_cast hk)]
         dsimp [a]; have hz : ((f i t).toNat:ℤ)=f i t:=by omega
         exact_mod_cast hz.symm
       rw [show (f i t).toNat=0 by omega]
       have hh0 := (show a i ≤ 0 by dsimp [a]; exact_mod_cast (by omega: f i t≤0))
       simp [hh0]
   rw [← clipped_rank S a, he,scaled_rank (by positivity)] at hz
   push_cast
   rw [rankN_v]
   exact hz
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill
open Relay Counter Finset Analysis
namespace Survey
variable (p:Survey)(a:Port)

namespace Clue
variable {p a c T F w}(h:p.Clue a c T F w)
include h
lemma coal (i j) (hi:i<p.topC a)(hj:j<p.topC a):
    p.light.Thaw (p.nest a i j) c T
                   (fun b _=> if b then w i else w j) (fun b _=> if b then F i else F j):=by
   refine ⟨h.cp,h.ok,Nat.zero_le _,fun b=>?_,fun b l _=>?_⟩
   · have hh:1 ≤ c*a.d:= by have ht:=h.cp; have :=h.ok.1; nlinarith
     change 1< 2^(c*a.d); exact lt_of_lt_of_le (by omega:1< c*a.d+1) (growing _)
   · cases b
     · have hp:p.light.rel (p.nest a i j) false l=p.oper a j:=by
          simp [Oven.rel,light,startP,nest,oper]
       rw [hp]; exact h.bench j hj
     · have hp:p.light.rel (p.nest a i j) true l=p.oper a i:=by simp [Oven.rel,light,startP,nest,oper]
       rw [hp]; exact h.bench i hi
omit h in
lemma tight_exam (A B:ℕ):lb (enc (scrutiny A B))+1≤300:=by
    obtain ⟨a0,a1,a2⟩:=show (scrutiny A B).1≤1 ∧ (scrutiny A B).2.1≤1 ∧ (scrutiny A B).2.2≤32 from by
       unfold scrutiny; have hs := rangeQ (A:ℤ); grind
    generalize he:scrutiny A B=f at *
    rcases f with ⟨x,y,z⟩
    have he:= measure_pair x (y,z); have hf:=measure_pair y z
    change x≤1 at a0; change y≤1 at a1; change z≤32 at a2
    have ht: Relay.measure x≤lb 1:=lb_mono a0
    have hu: Relay.measure y≤lb 1:=lb_mono a1
    have hp:Relay.measure z≤lb 32:=lb_mono a2
    change Relay.measure (x,y,z)+1≤300
    rw [lb_one] at ht hu; rw [show lb 32=6 by rfl] at hp; omega
lemma bite {i j t}(ht:t≤T)(hi:i<p.topC a)(hj:j<p.topC a):
    (p.nest a i j).comp t (Oven.price c) p.fetchOne
            (a.s 0) (Pause (scrutiny (w i t).toNat (w j t).toNat) a.src):=by
   let v: DW:= fun b _ => if b then w i else w j
   have h1:= (h.coal i j hi hj).finds ht rfl
   let z:=p.nest a i j
   apply Lot.Mane.seq h1
   have hp:300≤Oven.price c:=by have he:=h.cp; unfold Oven.price Oven.bill; omega
   refine etches _ _ ?_ h1.spots.2 (z.alone h.ok _ _ ?_ ?_)
   · rw [Oven.finished]
     simp [asses,Oven.labels,light,Oven.ext]
   · omega
   have hc:= tight_exam (w i t).toNat (w j t).toNat
   nlinarith

lemma license0 {i j t s:ℕ} {e:Exam} (hi:i≤p.topC a)(hj:j≤p.topC a)
    (g1:e.1≤p.topC a)(g2:e.2.1≤p.topC a)(g3:e.2.2≤32)(g4:s≤32):
    span (Oven.price c) a.d t t (lb (enc ((i,j,e,s):Hoard))+1):=by
    rcases e with ⟨x,y,z⟩
    change x≤_ at g1; change y≤_ at g2; change z≤_ at g3
    have hl:=h.ok.1; have hp:=h.cp
    have HA:=h.amp
    have hh {t} (h:t≤p.topC a): Relay.measure t≤ c*a.d :=
        modest (h.trans_lt HA) (by nlinarith)
    have ht {p:ℕ}(h:p≤32): Relay.measure p≤6:=lb_mono (y:=32) h
    have hz:=measure_pair x (y,z); have hx:=measure_pair y z
    have hv:=measure_pair (x,y,z) s
    have hm:=measure_pair j ((x,y,z),s)
    have hu:=measure_pair i (j,(x,y,z),s)
    have h1:=hh hi; have h2:=hh hj; have h3:=hh g1; have h4:=hh g2
    have h5:=ht g3; have h6:=ht g4
    unfold span Oven.price Oven.bill
    have he1: Relay.measure ((i,j,(x,y,z),s):Hoard)+1 ≤ 100*(c*a.d+1):=by omega
    change Relay.measure ((i,j,(x,y,z),s):Hoard)+1+_≤_
    nlinarith [Nat.mul_le_mul_right a.d (show 200*c≤2000*c*(2000*c) by nlinarith)]

lemma good0 {i j t s : ℕ} {e:Exam} (hi:i≤p.topC a)(hj:j≤p.topC a)
    (g1:e.1≤p.topC a)(g2:e.2.1≤p.topC a)(g3:e.2.2≤32)(g4:s≤32):
    a.l.state (priceB c) ⟨a.w,t⟩ (Pause ((i,j,e,s):Hoard) a.src):= by
   have hz:= h.license0 (t:=t) hi hj g1 g2 g3 g4
   have hp := h.cp
   have ht:=span_mono hz (D:=priceB c) (by unfold priceB; omega)
                           (by unfold Oven.price Oven.bill; omega)
   refine ⟨h.ok.2.2,movespan ?_ h.ok.2.1⟩
   unfold span Pause at *; dsimp only; omega

end Clue
end Survey
end ExactDerandomization.Rill

end

section

namespace ExactDerandomization.Rill.Survey
open Relay Counter Finset Analysis

lemma volley (N:ℕ→ℕ)(i j s:ℕ):
   chargeQ (i,j,sec N i j,s) (scrutiny (N i) (N j))=(i,j+1,sec N i (j+1),s):=by
   dsimp only [chargeQ,scrutiny,sec,countgt,countge,residue]
   simp only [swing, Nat.add_one_ne_zero,ite_false, if_false]
lemma sec0 (N:ℕ→ℕ)(i:ℕ):sec N i 0=(0,0,0):=by simp [sec,countgt,countge]
lemma secb (N:ℕ→ℕ)(i j:ℕ):
   (sec N i j).1≤j ∧ (sec N i j).2.1≤j ∧ (sec N i j).2.2≤32:=by
   dsimp only [sec,countgt,countge,residue]
   refine ⟨?_,?_,?_⟩
   · simpa using card_filter_le (range j) (fun x=> N i < N x)
   · simpa using card_filter_le (range j) (fun x=> N i≤N x)
   have he:=rangeQ (N i); grind

namespace Clue
variable {p:Survey} {a:Port} {c:ℕ} { T F w}(h:p.Clue a c T F w)
include h

lemma rootP {i j t s}(hi:i≤p.topC a)(hj:j≤p.topC a)(hs:s≤32):
    a.l.state (priceB c) ⟨a.w,t⟩ (Pause ((i,j,sec (N w t) i j,s):Hoard) a.src):=
    let g:=secb (N w t) i j
    h.good0 hi hj (g.1.trans hj) (g.2.1.trans hj) g.2.2 hs

lemma pollen {i j t s}(ht:t≤T)(hi:i<p.topC a)(hj:j<p.topC a)(hs:s≤32) :
    a.comp t (priceB c) p.per (Pause ((i,j,sec (N w t) i j,s):Hoard) a.src)
          (Pause ((i,j+1,sec (N w t) i (j+1),s):Hoard) a.src):=by
   let G:Cub Slip ℕ := ⟨_,passK⟩
   let o:Hoard:=(i,j,sec (N w t) i j,s)
   let v:= scrutiny (N w t i) (N w t j)
   have ht0:=h.bite ht hi hj
   have hh:=secb (N w t) i j
   have hg:=h.cp
   have he:a.comp t (priceB c) (Cog.focus G p.fetchOne) (hold (enc o) (a.s 0))
                                      (hold (enc o) (Pause v a.src)) := by
      apply Cog.focus_word G ht0 ?_ (h.license0 hi.le hj.le (hh.1.trans hj.le) (hh.2.1.trans hj.le) hh.2.2 hs)
                     h.ok.2.1 (by unfold priceB; omega) (by unfold Oven.price Oven.bill; omega)
                                                 (by unfold Oven.price Oven.bill; omega)
      simp [G,passQ,postcard,nest]
   refine .seq (etches _ _ (i:=o) rfl (h.rootP hi.le hj.le hs) he.spots.1) (.seq he ?_)
   exact etches _ _ (i:=((enc o,enc v):ℕ×ℕ)) (by simp [regain,o,v,volley]) he.spots.2 (h.rootP hi.le hj hs)

omit h in
lemma checkplane (t i j e s b):
   (gear _ (p.moreK b)).f a.l.x (postcard a.info t,Pause ((i,j,e,s):Hoard) a.src)=
                    decide ((if b then i else j)<p.topC a):= by
   rw [gear_at]; simp [moreB,topC,postcard]
lemma field0 {i j t s}(ht:t≤T)(hi:i<p.topC a)(hj:j≤p.topC a)(hs:s≤32):
    a.comp t (priceB c) p.pane (Pause ((i,j,sec (N w t) i j,s):Hoard) a.src)
                     (Pause ((i,p.topC a,sec (N w t) i (p.topC a),s):Hoard) a.src):=by
   induction hj using Nat.decreasingInduction with
   | self=> exact .stop (by rw [(checkplane (p := p) (a := a))]; simp) (h.rootP hi.le le_rfl hs)
   | of_succ j hj ih=> exact .more (by rw [(checkplane (p := p) (a := a))]; simp [hj]) (h.pollen ht hi hj hs) ih
omit h in
lemma carr (t i):car p a w t i≤32:= by
    unfold car; split <;> first | omega|exact le_trans (rangeQ _) (by omega)
omit h in
lemma intensity {i t}(hi:i<p.topC a):
    p.totalize a.l.x (postcard a.info t,i,p.topC a,sec (N w t) i (p.topC a), car p a w t i)=
           (i+1,0,sec (N w t) (i+1) 0,car p a w t (i+1)):=by
   classical
   let Q(j):Prop:= emin (range (p.topC a)) (N w t) (p.targetK a) j
   have hn:p.topC a≠0:=by omega
   rw [sec0]; unfold totalize; simp only [postcard,dec_round,sec,ite_eq_right hn]
   by_cases ht:Q i
   · obtain ⟨h1,h2,h3⟩:=ht
     have he: car p a w t (i+1)=codeQ (N w t i):=by
         unfold car; rw [ite_eq_left ⟨i,by omega,show Q i from ⟨h1,h2,h3⟩⟩, (earns (show Q i from ⟨h1,h2,h3⟩)).1]
     simp only [residue,show N w t i≠0 by omega,ite_false, if_false,he]; simp_all [targetK]
   · have he: car p a w t (i+1)=car p a w t i:=by
       have hl : (∃ j < i+1,Q j) ↔ ∃ j < i,Q j:=by
          constructor
          · rintro ⟨j,e,h⟩; refine ⟨j,?_ ,h⟩
            have hg : j ≠ i:=fun h0=>by subst j; contradiction
            omega
          rintro ⟨j,e,h⟩; exact ⟨j,by omega,h⟩
       unfold car; simp_rw [show (∃ j < i+1,emin ..) ↔ _ from hl]
       simp [Q]
     unfold Q emin targetK at ht
     rw [he]; unfold residue; grind

lemma stream0 {t i}(ht:t≤T)(hi:i≤p.topC a):
    a.comp t (priceB c) p.bulb (Pause ((i,0,sec (N w t) i 0,car p a w t i):Hoard) a.src)
         (Pause ((p.topC a,0,sec (N w t) (p.topC a) 0,car p a w t (p.topC a)):Hoard) a.src):= by
   induction hi using Nat.decreasingInduction with
   | self=> exact .stop (by rw [(checkplane (p := p) (a := a))]; simp) (h.rootP le_rfl (Nat.zero_le _) ((carr (p := p) (a := a) (w := w)) t _))
   | of_succ i hi ih=>
     have hp:=h.field0 ht hi (Nat.zero_le _) ((carr (p := p) (a := a) (w := w)) t i)
     refine .more (by rw [(checkplane (p := p) (a := a))]; simp [hi]) (.seq hp (etches _ _ ((intensity (p := p) (a := a) (w := w)) hi) hp.spots.2 ih.spots.1))
                   ih

lemma tasked :
    a.Feeds p.poll (powder (priceB c)) T
       (fun t=> (rankN (range (p.topC a)) (N w t) (p.targetK a):ℤ)) (rank (range (p.topC a)) F (p.targetK a)):= by
    have hp: 100≤priceB c:=by have hg:=h.cp; unfold priceB Oven.price Oven.bill; omega
    apply lifting h.ok hp
    · intro t ht
      have he := h.stream0 ht (Nat.zero_le _)
      have hx: car p a w t (p.topC a)=codeQ (rankN (range (p.topC a)) (N w t) (p.targetK a)):= by
         unfold car
         split <;> first | rfl|
           next hh=>
              generalize hA:rankN (range (p.topC a)) (N w t) (p.targetK a)=r
              by_cases hz : 0 < r
              · rw [← hA] at hz; obtain ⟨i,hi,hk⟩:=excels hz; exact (hh ⟨_,mem_range.1 hi,hk⟩).elim
              rw [show r=0 by omega]; rfl
      refine .seq (etches _ _ (i:=0) ?_ (a.stale h.ok t (priceB c) (by omega)) he.spots.1)
              (.seq he (etches _ _ hx he.spots.2 ?_))
      · simp [car,sec0,zeroQ]
      apply a.alone h.ok t (priceB c) (by omega)
      have ht : lb (codeQ (rankN (range (p.topC a)) (N w t) (p.targetK a)))≤lb 31:=lb_mono (rangeQ _)
      rw [show lb 31=5 by rfl] at ht
      change lb (codeQ (rankN (range (p.topC a)) (N w t) (p.targetK a)))+1 ≤ _
      nlinarith
    exact sweepV (fun i hi=>(h.bench i (mem_range.1 hi)).1)
end Clue
end ExactDerandomization.Rill.Survey

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_QueryPrograms
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.Reed.Board.centeral _root_.OAI.ExactDerandomization.Reed.Board.numbers _root_.OAI.ExactDerandomization.SiteX.Studio.stalk _root_.OAI.ExactDerandomization.Sub.decname
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Bounded query programs with explicit scratch space and finite-margin guarantees.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! cost calculus for prefix recipes. -/
namespace ExactDerandomization.Fret
open Relay Counter Rill Analysis Finset
lemma unit1 (d):1 ≤ unitB d:=one_le_pow₀ (by norm_num)
lemma mass1(r d):1 ≤ massB r d:= unit1 _
lemma mass0(r d):0< massB r d:= by unfold massB; positivity
lemma swellB {c d:ℕ}(h:1 ≤ d) : (c:ℝ)< massB c d:= by
    have h1: c<2^c:=by have he:=growing c; omega
    have hh:= lt_of_lt_of_le h1
            (Nat.pow_le_pow_right Nat.zero_lt_two (show c  ≤  c*d by nlinarith))
    unfold massB; exact_mod_cast hh
lemma mass_mul (r k d):massB (r+k) d=massB r d*massB k d:=by unfold massB; rw [add_mul,pow_add]
lemma mass_mono {r k:ℕ}(h:r ≤ k)(d:ℕ):massB r d ≤ massB k d:=by
    unfold massB; gcongr ;norm_num

lemma amplitude {p:Port} {c T i f v}(h:Ears p c T i f v): |v| ≤  massB i p.d:= by
    obtain ⟨w,h,-⟩:=h
    obtain ⟨hb,-⟩:=h
    rw [abs_div,abs_of_pos (mass0 ..),div_le_one (mass0 ..)] at hb
    exact hb
lemma fewer {p:Port}{f c H w F}(h:p.Feeds f c H w F){D T}(he:1 ≤ c)(hk:c  ≤ D)(hv:T ≤  H):
    p.Feeds f D T w F :=
   ⟨⟨h.1.1,fun t hi=>h.1.2 t (hi.trans hv)⟩,
       ⟨fun t hi=>(h.2.digits t (hi.trans hv)).mono hk he⟩⟩
lemma counted {p:Port}{k}(h:Align p k)(i):
    (amount k i p.l.x p.info:ℝ)=massB i p.d:=by
    rw [amount,h.2.2,massB,Nat.mul_comm,pow_mul]; push_cast; rfl
lemma scalen {p:Port}{k}(h:Align p k)(i):(scaleC k i p.l.x p.info).v=massB i p.d:=by
    rw [scaleC,Coin.ofv]; push_cast; exact counted h i

namespace Bid

variable (p:Bid)

lemma behold {x y:ℝ}{d :ℕ}(s:0< d) (e i j o:ℕ) (u:p.Fit e i j)
    (he:|x| ≤ massB i d)(ht:|y| ≤ massB j d)
    {a b:ℝ}(hi:|a-x/massB i d| ≤ 1)(hk:|b-y/massB j d| ≤ 1):
       |p.truef (a*massB i d) (b*massB j d)/massB o d - p.truef x y/massB o d|  ≤
          massB (e+i+j) d*(|a-x/massB i d|+|b-y/massB j d|):=by
    let I:=massB i d; let J:=massB j d
    have hh1:=mass0 i d; have hh2:=mass0 j d
    let v:= |a-x/I|; let w:=|b-y/J|
    have h1: |a*I-x|=I*v:=by
       unfold I v; rw [show a*I-x=I*(a-x/I) from by unfold I; field_simp]
       rw [abs_mul,abs_of_pos hh1]
    have h2: |b*J-y|=J*w:= by
       have he':b*J-y=J*(b-y/J):=by unfold J; field_simp
       rw [he',abs_mul]; exact congrArg (fun t=> t*w) (abs_of_pos hh2)
    have ha: |a*I|  ≤ 2*I := by
       change v ≤ 1 at hi; change 0<I at hh1; change |x| ≤ I at he
       have hh:= abs_add_le (a*I-x) x
       rw [sub_add_cancel] at hh; nlinarith
    have hb:|b*J| ≤ 2*J:=by
       change w ≤ 1 at hk; change 0<J at hh2; change |y| ≤ J at ht
       have hh:= abs_add_le (b*J-y) y; rw [sub_add_cancel] at hh; nlinarith
    have hz:=u.sturdy s ha hb (le_trans he (by linarith)) (le_trans ht (by linarith))
    rw [←sub_div,abs_div,abs_of_pos (mass0 o d)]
    apply le_trans (div_le_self (abs_nonneg _) (mass1 o d))
    apply le_trans hz
    rw [h1,h2, mass_mul,mass_mul]
    have ht : 1 ≤ I:= mass1 ..; have hp:1 ≤ J:=mass1 ..
    change massB e d*(I*v+J*w)  ≤  massB e d*I*J*(v+w)
    rw [show massB e d*I*J*(v+w)=massB e d*(I*J*(v+w)) by ring]
    apply mul_le_mul_of_nonneg_left _ (mass0 e d).le
    have hv:0 ≤ I*v:=mul_nonneg (by unfold I; positivity) (abs_nonneg _)
    have hx0:0 ≤ J*w:=mul_nonneg (by unfold J; positivity) (abs_nonneg _)
    nlinarith

end Bid

end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill

namespace Doop

lemma down_clip (x y:ℝ) : |(max x 1)⁻¹-(max y 1)⁻¹| ≤ |x-y| := by
   let a:= max x 1; let b:=max y 1
   have ha:1  ≤  a:=le_max_right ..
   have hb:1 ≤  b:=le_max_right ..
   have he:a⁻¹-b⁻¹=(b-a)/(a*b):=by field_simp
   have hv : |b-a| ≤ |x-y|:=by
      unfold b a; grind
   change |a⁻¹-b⁻¹| ≤ _
   rw [he,abs_div,abs_of_nonneg (show 0≤a*b by nlinarith)]
   exact le_trans (div_le_self (abs_nonneg _) (by nlinarith)) hv
lemma legit (p:Doop)(i j):p.ration.Fit (fast i j) i j:=by
   refine ⟨fun a b=>?_,fun {d} he {x y z t} hx hy hz ht=>?_⟩
   · cases p <;> simp [ration,gate,val,sub_eq_add_neg]
   let I:=massB i d; let J:=massB j d; let K:=massB (fast i j) d
   have h1:1 ≤ I:=mass1 ..; have h2:1 ≤ J:=mass1 ..
   have hu:2 ≤ massB 2 d:=le_of_lt (by simpa using swellB (c:=2) he)
   have hi : 2*I  ≤  K :=by unfold K fast; rw [mass_mul,mass_mul]; change 2*I ≤ I*J*_; nlinarith [mul_le_mul_of_nonneg_left hu (show 0≤I*J by nlinarith)]
   have hj : 2*J  ≤  K :=by unfold K fast; rw [mass_mul,mass_mul]; change 2*J ≤ I*J*_; nlinarith [mul_le_mul_of_nonneg_left hu (show 0≤I*J by nlinarith)]
   let a:=|x-z|; let b:=|y-t|
   have ha:0 ≤ a:=abs_nonneg _; have hb:0 ≤ b:=abs_nonneg _
   have hg:a+b ≤ K*(a+b):=by nlinarith
   cases p
   · change |x+y-(z+t)| ≤ K*(a+b); rw [show _-_=x-z+(y-t) by ring]; exact (abs_add_le ..).trans hg
   · change |x-y-(z-t)| ≤ K*(a+b); rw [show _-_=x-z-(y-t) by ring]; exact (abs_sub _ _).trans hg
   · change |x*y-z*t| ≤ K*(a+b)
     have he1:|x-z| *|y| ≤ a*K:=mul_le_mul_of_nonneg_left (hy.trans hj) ha
     have he2:|y-t| *|z| ≤ b*K:=mul_le_mul_of_nonneg_left (hz.trans hi) hb
     rw [show x*y-z*t=(x-z)*y+(y-t)*z by ring]
     apply le_trans (abs_add_le ..)
     rw [abs_mul,abs_mul]; nlinarith
   · apply le_trans _ hg; simp only [val,ration]; dsimp only [a,b]; grind
   · apply le_trans _ hg; simp only [val,ration]; dsimp only [a,b]; grind
   · exact (down_clip x z).trans ((le_add_of_nonneg_right hb).trans hg)

lemma geom (p:Doop) (i j d:ℕ) (h:0<d) {x y:ℝ}
   (hx: |x| ≤ massB i d)(hy:|y| ≤ massB j d):
   |p.val x y| ≤ massB (fast i j) d:=by
   let I:=massB i d; let J:=massB j d
   let K:=massB 2 d
   have hs:2 ≤ K:=le_of_lt (by simpa [K] using swellB (c:=2) h)
   have hi:1 ≤ I:=mass1 ..; have hj:1 ≤ J:=mass1 ..
   unfold fast; rw [mass_mul, mass_mul]
   change |p.val x y| ≤ I*J*K
   change |x| ≤ I at hx; change |y| ≤ J at hy
   have hu := mul_le_mul_of_nonneg_left hs (show 0≤I*J by nlinarith)
   have hh: |x|+|y| ≤ I*J*K:=by nlinarith
   cases p
   · exact (abs_add_le ..).trans hh
   · exact (abs_sub ..).trans hh
   · change |x*y| ≤ _; rw [abs_mul]
     nlinarith [mul_le_mul hx hy (abs_nonneg _) (show 0 ≤ I by linarith)]
   · refine le_trans ?_ hh; simp [val,min_def]; split <;> have :=abs_nonneg y <;> have := abs_nonneg x <;> linarith
   · refine le_trans ?_ hh; simp [val,max_def]; split <;> have :=abs_nonneg y <;> have := abs_nonneg x <;> linarith
   · change |(max x 1)⁻¹| ≤ _
     have hc:1  ≤  max x 1:=le_max_right ..
     rw [abs_inv,abs_of_nonneg (by linarith)]
     exact le_trans (inv_le_one_of_one_le₀ hc) (by nlinarith)

end Doop

namespace Brick

lemma each0 (p:Knob)(f:Cub CoinQuery Coin)(i:ℕ)(s:Port)(H)(ha:Align s p)
   (hl:Live s p H){v}(hv:(f.f s.l.x (s.info,s.src)).v=v)
   (he:|v| ≤ massB i s.d):
   s.Feeds (solo p f i) (powder 100) H (tapeR p f i s) (v/massB i s.d):=by
   apply lifting ha.1 (by omega)
   · intro t ht
     refine .edit rfl (s.stale ha.1 t _ (by omega)) (s.alone ha.1 t 100 ?_ ?_)
     · omega
     have h1:=lb_mono (rangeQ (tapeR p f i s t))
     rw [show lb 31=5 by rfl] at h1; omega
   refine ⟨by rw [abs_div,abs_of_pos (mass0 ..)]; exact (div_le_one (mass0 ..)).2 he,
              fun t ht=>?_⟩
   let u:=tapeR p f i s t
   have hg:=Coin.floorok (center p f i s.l.x (postcard s.info t,0,s.src))
   have hz : 2^t  ≤  p.store.f s.l.x s.info:= le_trans (Nat.pow_le_pow_right Nat.zero_lt_two ht) hl
   let g:= center p f i s.l.x (postcard s.info t,0,s.src)
   change (u:ℝ) ≤ g.v ∧ g.v ≤ (u:ℝ)+1 at hg
   have hp:g.v=(2:ℝ)^t*(v/massB i s.d):=by
       unfold g center; simp only [postcard,Wire.eq,Coin.mul0,Coin.ofv,Coin.inv0,hv,scalen ha,
                div_eq_mul_inv]; push_cast
       rw [min_eq_right (by exact_mod_cast hz)]
   rw [hp] at hg
   rw [abs_le]; unfold u at hg; constructor <;>linarith

end Brick
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill Analysis Finset

namespace Lyric

lemma cost_hi {p:Lyric}{c:ℕ}(hc:1 ≤ c):1 ≤ p.cost c:= by
   have hp (i:ℕ): 1 ≤ powder i:=by unfold powder; omega
   cases p with
   | solo=> exact hp _
   | use=> exact hc
   | duet=> exact hp _
   | heap b=> cases b <;> exact hp _

lemma Lethe.bnd {p c T s f V}(h:Lethe p c T s f V):
    |V|  ≤  massB f.weight s.d:= by
   induction h with
   | byear he=> exact amplitude he
   | played _ _ hb=> exact hb
   | doo _ _ _ he _ _=> exact he
   | @little s q f V b h he hg ih=>
     let X:=massB f.weight s.d
     have hp:0 ≤ X:= (mass0 ..).le
     have hi (i:ℕ)(e:i∈q.S s):|V i| ≤ X:=ih i e
     cases b
     · rw [ite_eq_right (by simp),abs_of_nonneg (rank_nn ..)]; exact rank_le hp
                              (fun i e=>le_trans (le_abs_self _) (hi _ e))
     · simp only [weight,ite_true, if_true]
       refine le_trans (abs_sum_le_sum_abs ..) ?_
       apply le_trans (b:=∑ i ∈ q.S s,X) (sum_le_sum hi)
       simp only [Branch.S, sum_const,card_range,nsmul_eq_mul]
       have hr:(q.n.f s.l.x s.info:ℝ)< massB q.e s.d:=by unfold massB; exact_mod_cast he
       rw [mass_mul]
       unfold X at *; nlinarith

end Lyric
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill Analysis Finset
namespace Bid
variable(p:Bid)
lemma fixedjoint {s:Port}{k i j o e c H f g V X w b} (h: Align s k) (he:p.Fit e i j) (hc:1 ≤  c)
   (h1:s.Feeds f c (H+(e+i+j+6)*s.d) w (V/massB i s.d))(h2:s.Feeds g c (H+(e+i+j+6)*s.d) b (X/massB j s.d))
   (hv:|p.truef V X| ≤ massB o s.d) :
   let q:=p.uPair k i j o e f g
   s.Feeds q.cooked (powder (Oven.price (joinCost e i j c))) H (q.out s (fun t _=> if t then w else b)) (p.truef V X /massB o s.d):= by
   have ha:=amplitude (p:=s) (v:=V) (f:=f) (i:=i) (T:=H+(e+i+j+6)*s.d) (c:=c) ⟨w,h1⟩; have hb:=amplitude (p:=s) (v:=X) (f:=g) (i:=j) (T:=H+(e+i+j+6)*s.d) (c:=c) ⟨b,h2⟩
   let d:=s.d; have hd:1 ≤ s.d:=h.1.1
   let q:=p.uPair k i j o e f g
   let f0:Rill.EV:=fun t _=> if t then V/massB i d else X/massB j d
   let g0:Rill.DW:=fun t _=> if t then w else b
   let C:=joinCost e i j c
   have hC:C≥100∧ c ≤ C:=by unfold C joinCost; omega
   have hM : q.P.margin.f s.l.x s.info=(e+i+j+6)*s.d:=by simp [q,uPair,h.2.1]
   have he0:q.P.Thaw s C H g0 f0:=by
      refine ⟨hC.1,h.1,?_,?_,?_⟩
      · rw [hM]; unfold C joinCost; exact Nat.mul_le_mul_right s.d (by omega)
      · intro b; change 1<2^(C*s.d); have hz:=growing (C*s.d); nlinarith
      intro b i hi; cases b
      · have hu: q.P.scans false=g:=by simp [q,uPair]
        rw [hu, Oven.ext,hM]; exact fewer h2 hc hC.2 le_rfl
      · have hu:q.P.scans true=f:=by simp [q,uPair]
        rw [hu,Oven.ext,hM]; exact fewer h1 hc hC.2 le_rfl
   have hl : q.Lip s (massB (e+i+j) s.d) (p.truef V X/massB o s.d) f0:=by
      refine ⟨by rw [abs_div,abs_of_pos (mass0 ..)]; exact (div_le_one (mass0 ..)).2 hv,
           mass1 ..,?_,fun x y hs hz=>?_⟩
      · rw [hM]; let n:=e+i+j
        change massB n s.d*4*3 ≤ massB (n+6) s.d
        rw [mass_mul n 6]; have hh : 12  ≤ massB 6 s.d:=by
           unfold massB
           calc
              (12:ℝ)  ≤  2^(6:ℕ):=by norm_num
              _ ≤ _:=pow_le_pow_right₀ (by norm_num) (by omega)
        have hp:=mass0 n s.d; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hp.le
      · have hx:q.tally s f0 true=V/massB i s.d:=by simp [q,Meld.tally,Oven.labels,uPair,f0,d]
        have ht:q.tally s f0 false=X/massB j s.d:=by simp [q,Meld.tally,Oven.labels,uPair,f0,d]
        rw [hx] at hs; rw [ht] at hz; rw [hx,ht]
        simp only [q,uPair,remote,Coin.mul0,Coin.inv0,he.goodC,scalen h,← div_eq_mul_inv]
        exact behold _ hd _ _ _ _ he ha hb hs hz
   exact q.stream s he0 hl
end Bid
namespace Branch
variable (p:Branch)

lemma leased {s:Port}{V H c i f w}(h:p.Faith s i V c H f w)(hc:1 ≤ c)(ho:s.OK):
    s.Feeds (p.bowl f).poll (powder (Survey.priceB (c+p.e+100))) H
       (fun t=> (rankN (p.S s) (fun j=>(w j t).toNat) (p.key s):ℤ)) ((rank (p.S s) V (p.key s))/massB i s.d):=by
   classical
   let u:=p.bowl f
   let W:= fun (j:ℕ)=> V j/massB i s.d
   have hz : u.Clue s (c+p.e+100) H W w:= by
      refine ⟨by omega,ho,?_ ,fun j hj=>fewer (h.tick j (mem_range.2 hj)) hc (by omega) le_rfl⟩
      apply h.cheaply.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two ?_)
      gcongr; omega
   let v:=massB i s.d
   have hs:rank (p.S s) W (p.key s)=rank (p.S s) V (p.key s)/v:=by
      have hm:W=(fun j=>v⁻¹*V j):=funext fun _=> by unfold v W; ring
      rw [hm,scaled_rank (by unfold v; positivity)]; ring
   rw [← hs]; exact hz.tasked
lemma poems {s:Port}{V H c i f k tapes}
   (h:p.Faith s i V c (H+p.reserve*s.d) f tapes)(hc:1 ≤ c)(ho:Align s k) :
   let u:=p.collect f k i
   s.Feeds u.cooked (powder (Oven.price (p.foldC c))) H (u.out s (fun _ j=>tapes j)) ((∑ j∈p.S s, V j)/massB (i+p.e) s.d):=by
   classical
   let u:=p.collect f k i
   let C:=p.foldC c
   let o:=i+p.e
   let D:=massB i s.d
   let B:=massB o s.d
   have hA:0<D:=mass0 i s.d
   have hB:0<B:=mass0 o s.d
   let W:Rill.EV:= fun b j=> V j/D
   have hk:C≥p.reserve∧C≥100∧ c ≤  C:=by unfold C reserve foldC; omega
   have hN(q:Bool) : u.P.labels s q  ≤  p.n.f s.l.x s.info := by cases q <;> simp [Oven.labels,u,collect]
   let w:DW:=fun _ j=>tapes j
   have hw(b:Bool)(j) (ht:j<u.P.labels s b): (u.P.rel s b j).Feeds (u.P.scans b) c (H+p.reserve*s.d) (w b j) (W b j):=
            h.tick j (mem_range.2 (ht.trans_le (hN b)))
   have he0:u.P.margin.f s.l.x s.info=p.reserve*s.d:= by
         simp [u,collect,reserve,ho.2.1]
   have he:u.P.Thaw s C H w W:=by
      refine ⟨hk.2.1,ho.1,by rw [he0]; exact Nat.mul_le_mul_right _ hk.1,?_,?_⟩
      · intro b; apply lt_of_le_of_lt (hN b)
        apply h.cheaply.trans_le
        exact Nat.pow_le_pow_right Nat.zero_lt_two (Nat.mul_le_mul_right _ (by unfold C foldC; omega))
      intro b i h; unfold Oven.ext; rw [he0]; exact fewer (hw b i h) hc hk.2.2 le_rfl
   let m:=p.n.f s.l.x s.info
   let v:=∑ j∈p.S s, V j
   have hi(Den):0 < massB Den s.d:= mass0 ..
   have hb:B=D*massB p.e s.d:= mass_mul ..
   have hr:m < massB p.e s.d:= by unfold massB; exact_mod_cast h.cheaply
   have hl : u.Lip s 1 (v/B) W:=by
     refine ⟨?_,le_rfl,?_,fun x y hx hy=>?_⟩
     · rw [abs_div,abs_of_pos hB,div_le_one hB]
       apply le_trans (abs_sum_le_sum_abs .. )
       have hz:∑ j∈p.S s, |V j| ≤  ∑ _∈p.S s,D:=by
            exact sum_le_sum fun j hz=>amplitude (p:=p.port s j) (i:=i) (f:=f) (c:=c)
                         (T:=H+p.reserve*s.d) ⟨tapes j,h.tick j hz⟩
       apply hz.trans; simp [S,m] at *
       rw [hb]; nlinarith
     · rw [he0]; simp [u,collect,Oven.labels,m] at *
       unfold reserve; rw [add_mul,pow_add]; unfold massB at hr
       have hv: (16:ℝ)  ≤  (2:ℝ)^(6*s.d):=calc
          _  ≤  (2:ℝ)^(6:ℕ):=by norm_num
          _  ≤  _:=pow_le_pow_right₀ (by norm_num) (by have := ho.1.1; omega)
       have hp := mass1 p.e s.d; unfold massB at hp
       nlinarith
     have hx0:u.tally s W true=v/D:=by
       simp only [v,D,W,u,collect,Meld.tally,S,Oven.labels,ite_true, if_true,sum_div]
     rw [hx0]
     simp only [u,collect,Coin.mul0,Coin.inv0,scalen ho,← div_eq_mul_inv,one_mul]
     change |x.v*D/B - v/B|  ≤  |x.v-v/D| +_
     apply le_trans _ (le_add_of_nonneg_right (abs_nonneg _))
     have hx1:x.v*D/B-v/B=(x.v-v/D)* (D/B):= by field_simp
     rw [hx1,abs_mul,abs_of_nonneg (by positivity : 0 ≤  D/B)]
     apply mul_le_of_le_one_right (abs_nonneg _)
     apply (div_le_one hB).2
     have hz0:=mass1 p.e s.d; nlinarith
   exact u.stream s he hl
end Branch
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Relay
open Counter
namespace Cog
variable (q:Cub ℕ ℕ)

lemma renameR {l c b d n p a u} (h:Lot.Mane l c b d n p a u){x:ℕ} (e:q.f l.x x=n):
   Lot.Mane l c b d x (ren q p) a u:= by
    induction h
    · rename_i he hf hg
      apply Lot.Mane.edit _ hf hg
      simp only [stampT,repx,e]; exact he
    · rename_i eh ek hl hi hm hp
      refine .toss ?_ ?_ hl hi hm hp
      · simp only [stampT,repx,e]; exact eh
      simp only [outerQ,e]; exact ek
    · exact .seq (by assumption) (by assumption)
    · apply Lot.Mane.yes _ (by assumption)
      simp only [stampT,repx,e]; assumption
    · apply Lot.Mane.no _ (by assumption)
      simp only [stampT,repx,e]; assumption
    · apply Lot.Mane.more _ (by assumption) (by assumption)
      simp only [stampT,repx,e]; assumption
    · apply Lot.Mane.stop _ (by assumption)
      simp only [stampT,repx,e]; assumption

end Cog
namespace Lot
lemma Mane.rise {l c q w t p d a b}(h:Mane l c ⟨w,t⟩ d q p a b){H}(he:t≤H):
    Mane l c ⟨w,H⟩ d q p a b:=by
   have h1(i j k:ℕ):span c k t i j → span c k H i j:= fun e=>
      le_trans e (Nat.add_le_add_right (Nat.mul_le_mul_left c he) _)
   have hh(a)(e:l.state c ⟨w,t⟩ a):l.state c ⟨w,H⟩ a:=⟨e.1,h1 _ _ _ e.2⟩
   have hg(a q:ℕ)(e:l.jump c ⟨w,t⟩ d a q):l.jump c ⟨w,H⟩ d a q:=⟨e.1,h1 _ _ _ e.2⟩
   induction h
   · exact .edit (by assumption) (hh _ ‹_›) (hh _ ‹_›)
   · rename_i he hf hk hl he0 ho
     exact .toss he hf (hh _ hk) (hh _ hl) (hg _ _ he0) ho
   · exact .seq (by assumption) (by assumption)
   · exact .yes (by assumption) (by assumption)
   · exact .no (by assumption) (by assumption)
   · exact .more (by assumption) (by assumption) (by assumption)
   · exact .stop (by assumption) (hh _ ‹_›)

end Lot
end ExactDerandomization.Relay

end

section

/-! Scratch-control algebra. -/
namespace ExactDerandomization.Fret
open Relay Counter Rill

lemma punctspan {p:Port}{c v t}(hc:Punct p c v) (ht:1 ≤ c) :
   span c p.d t t (lb v+1):=by
   unfold Punct span at *
   nlinarith [Nat.mul_le_mul_right p.d (show c ≤ c*c by nlinarith)]
lemma plight {p:Port}{c v t}(hc:Punct p c v) (hp:p.OK)(ht:1 ≤ c):
    p.l.state c ⟨p.w,t⟩ (p.s v):= by
   refine ⟨hp.2.2,movespan ?_ hp.2.1⟩
   have h:=punctspan hc ht (t:=t); unfold span at *; dsimp; omega
lemma punct0 {p:Port}(h:p.OK) {c}(ht:2 ≤ c): Punct p c 0:= by
   unfold Punct; rw [lb_zero]; have he:=h.1; nlinarith
namespace Cargo

lemma expands {p:Port}{c q t x y}(h: p.comp 0 c q x y):
   p.comp t c (Cog.ren ⟨_,stripK⟩ q) x y :=
    (Cog.renameR ⟨_,stripK⟩ h (by simp [strip,postcard])).rise (Nat.zero_le _)

end Cargo
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill Analysis Finset

/-! Uniform simultaneous assurance across all permitted catalytic windings. -/

namespace Seats
variable (s:Seats)
lemma has_home {s} (h:hasOK s):s.head.OK:=h _ s.hm
lemma rocks {s k} (h:stable s k):s.hasOK := fun x hx=>(h x hx).1

lemma maxv {s c T i f V}(h: band s c T i f V): |V| ≤ massB i s.d:= by
    obtain ⟨w,h⟩:=h; exact amplitude (p:=s.head) (c:=c) (T:=T) (i:=i) (f:=f) ⟨w,h _ s.hm⟩
lemma flex {s c T i f V}(h:band s c T i f V) {D H}(he:1 ≤ c)(hk:c≤D)(hh:H≤T):band s D H i f V:=by
    obtain ⟨w,h⟩:=h; exact ⟨w,fun x hx=> fewer (h x hx) he hk hh⟩
lemma located {s p i c H f V} (h: full s p V i c H f):∃ w,∀ x,s.pass0 x→ p.Faith (s.seat x) i V c H f w:=by
    classical
    have he(j):∃ w,∀ x,s.pass0 x → ∀ e:j∈s.freq p,
          ((s.bench p j).seat x).Feeds f c H w (V j/massB i s.d):=by
       by_cases hi:j∈s.freq p
       · obtain ⟨w,h1⟩:=h.2 j hi; exact ⟨w,fun x hx _=> h1 x hx⟩
       exact ⟨fun _=>0,fun _ _ hz=> (hi hz).elim⟩
    choose w hw using he
    exact ⟨w,fun x hx=>⟨h.1,fun j e=>hw j x hx e⟩⟩
lemma leasedD {s p i c H f V} (h:full s p V i c H f) (hc:1 ≤ c)(he:hasOK s):
     s.band (powder (Survey.priceB (c+p.e+100))) H i (p.bowl f).poll (rank (s.freq p) V (p.key s.head)):= by
    obtain ⟨w,h⟩:=located h
    exact ⟨fun t=> rankN (s.freq p) (fun j=>(w j t).toNat) (p.key s.head), fun x hx=>
             p.leased (h x hx) hc (he x hx)⟩
lemma rhymeD {s:Seats}{p i c H f V k} (h:s.full p V i c (H+p.reserve*s.d) f) (hc:1 ≤ c)(he:stable s k):
     s.band (powder (Oven.price (p.foldC c))) H (i+p.e) ((p.collect f k i).cooked) (∑ j∈s.freq p,V j):=by
    obtain ⟨w,h⟩:=located h
    exact ⟨(p.collect f k i).out s.head (fun _ j=>w j),fun x hx=> p.poems (h x hx) hc (he x hx)⟩
lemma duetD (p:Bid){s:Seats}{k i j o e c H f g V X} (h:stable s k)(he:p.Fit e i j)(hc:1≤ c)
    (h1:s.band c (H+(e+i+j+6)*s.d) i f V)(h2:s.band c (H+(e+i+j+6)*s.d) j g X)
    (hv:|p.truef V X| ≤ massB o s.d):
    s.band (powder (Oven.price (Bid.joinCost e i j c))) H o (p.uPair k i j o e f g).cooked (p.truef V X):=by
    obtain ⟨w,h1⟩:=h1; obtain ⟨b,h2⟩:=h2
    exact ⟨(p.uPair k i j o e f g).out s.head (fun t _=> if t then w else b),
            fun x hx=> p.fixedjoint (h x hx) he hc (h1 x hx) (h2 x hx) hv⟩

end Seats

namespace Lyric
open Seats

lemma sing {p c T s f V}(h:Chor p c T s f V)(hc:1 ≤ c) {H:ℕ} (he:H+f.tail*s.d≤T):
     s.band (f.cost c) H f.weight (choir p f) V := by
   induction h generalizing H with
   | @byear s i q v h=> apply flex h hc le_rfl; exact (Nat.le_add_right ..).trans he
   | @played s i f v h hl hz hb=>
     refine ⟨Brick.tapeR p f i s.head,fun x hx=>?_⟩
     have ht:Brick.tapeR p f i (s.seat x)=Brick.tapeR p f i s.head:=by
         funext j; unfold Brick.tapeR Brick.center
         simp only [postcard,dec_round]
         change Coin.floor0 (Coin.mult _ (Coin.mult (f.f s.l.x (s.info,x)) _)) =
                      Coin.floor0 (Coin.mult _ (Coin.mult (f.f s.l.x (s.info,s.head.src)) _))
         rw [hz x hx,hz _ s.hm]
     rw [← ht]
     have hp:H≤T :=(Nat.le_add_right ..).trans he
     exact Brick.each0 p f i (s.seat x) H (h x hx) ((Nat.pow_le_pow_right Nat.zero_lt_two hp).trans hl)
                      (congrArg Coin.v (hz x hx)) hb
   | @doo s i j A B u o h h1 h2 h3 ia ib=>
     let z:=pulse i.weight j.weight
     let v:= H+z*s.d
     have hp:v+max (tail i) (tail j)*s.d ≤ T:=by
          change H+(z+max i.tail j.tail)*s.d ≤ T at he
          unfold v; rwa [add_mul,← add_assoc] at he
     have hi : v+(tail i)*s.d ≤ T := by
         apply le_trans _ hp
         gcongr; exact le_max_left ..
     have hj : v+(tail j)*s.d ≤ T:=by
         apply le_trans _ hp
         gcongr; exact le_max_right ..
     apply duetD u.ration h (u.legit ..) ((cost_hi (p:=i) hc).trans (le_max_left ..)) _ _ h3
     · exact flex (ia hi) (cost_hi hc) (le_max_left ..) le_rfl
     exact flex (ib hj) (cost_hi hc) (le_max_right ..) le_rfl
   | @little s q f V b h hz hf ih=>
     have hp:s.full q V f.weight (f.cost c) (H+(if b then q.reserve else 0)*s.d) (choir p f):= by
         refine ⟨hz,fun j hj=>ih j hj ?_⟩
         unfold tail at he; rwa [add_mul,← add_assoc] at he
     cases b
     · simp only [choir,cost,weight,Bool.false_eq_true,ite_false, if_false]
       simp only [Bool.false_eq_true,ite_false, if_false,zero_mul,add_zero] at hp
       exact leasedD hp (cost_hi hc) (rocks h)
     simp only [choir,cost,weight,ite_true, if_true]
     exact rhymeD hp (cost_hi hc) h

lemma Chor.nominal {p c T s f V}(h:Chor p c T s f V):Lethe p c T s.head f V:=by
    induction h with
    | @byear s r f V h=>
      obtain ⟨w,h⟩:=h; exact .byear ⟨w,h _ s.hm⟩
    | @played s i f v h e hz hb=>
      have hu:f.f s.l.x (s.info,s.head.src)=v:=hz _ s.hm
      subst v; exact .played (stable_home h) e hb
    | doo h _ _ hi ih ik=> exact .doo (stable_home h) ih ik hi
    | little h he _ hi=> exact .little (stable_home h) he hi
lemma Chor.minuet {p c T s i j A B}(h:Chor p c T s i A)(e:Chor p c T s j B) (hs:stable s p)(op:Doop):
    Chor p c T s (bi op i j) (op.val A B):=
   .doo hs h e (op.geom _ _ s.d (stable_home hs).1.1 h.nominal.bnd e.nominal.bnd)

end Lyric
end ExactDerandomization.Fret

end

section

namespace ExactDerandomization.Fret
open Relay Counter Rill Analysis Finset

namespace Seats
lemma higher {s c t q x y i} (h:hear s t c q x y)(hp:1 ≤ c)(he:c ≤ i):hear s t i q x y:=
   fun x hx=>(h x hx).mono he hp
lemma pointed0 {s c v k} (hp:hasOK s) (he:2 ≤ c)(ht:Punct s.head c v)(hz:Punct s.head c k):
   s.hear 0 c (etch (α:=ℕ) (fun _ _=>k) (Kn.fix _)) v k:=fun x hx=>
   etches _ _ (i:=v) rfl (plight ht (hp x hx) (by omega)) (plight hz (hp x hx) (by omega))
lemma blankD {s c}(h:hasOK s)(he:2 ≤ c):s.rite c nothingX 0:=
   pointed0 h he (punct0 (has_home h) he) (punct0 (has_home h) he)

lemma steer {s c z q f g b} (h:rite s c q z)
    (ha:z=0→s.rite c f b)(hb:z≠0→s.rite c g b):
    s.rite c (Cargo.choose q f g) b:=by
   intro x hx
   have hu:=Cargo.expands (p:=s.seat x) (h x hx) (t:=0)
   by_cases he:z=0
   · have hz:=ha he x hx
     exact .seq hu (.yes (show decide (z=0)=true by simp [he])
             (.seq (etches _ _ (i:=z) rfl hu.spots.2 hz.spots.1) hz))
   have hz:=hb he x hx
   exact .seq hu (.no (show decide (z=0)=false by simp [he])
            (.seq (etches _ _ (i:=z) rfl hu.spots.2 hz.spots.1) hz))
lemma importD (P:Cub ℕ ℕ){s:Seats}{t c q x y v}(e:P.f s.l.x s.info=v)
    (h:hear (panelx s v) t c q x y):s.hear t c (transformed P q) x y:=by
   intro z hz
   refine Cog.renameR _ (h z hz) ?_
   change Cargo.switch P s.l.x _=postcard v t
   simp [Cargo.switch,postcard,e]
lemma transportD (P:Cub ℕ ℕ){s:Seats}{T i f c x v}(e:P.f s.l.x s.info=v)
   (h:band (panelx s v) c T i f x):s.band c T i (transformed P f) x:=by
   obtain ⟨w,h⟩:=h
   have hh(t:ℕ)(ht:t ≤ T):hear (panelx s v) t c f 0 (enc (dsign w t)):=
       fun z hz=>(h z hz).2.digits t ht
   exact ⟨w,fun z hz=> ⟨(h z hz).1,⟨fun t ht=>importD P e (hh t ht) z hz⟩⟩⟩

end Seats

open Seats

namespace Seek
variable (s:Seek)
lemma binpos (i z) : 0<bin i z:=lt_trans Nat.zero_lt_one (cord_fine _ _).2.2
end Seek
end ExactDerandomization.Fret

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_CompressionPrograms
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.SiteX.Studio.stalk _root_.OAI.ExactDerandomization.Sub.decname
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Programs implementing sparse endpoint pools and row compression.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Reed
open Counter Relay Rill Fret Buf Analysis Hie At Finset Seats
open Poolx
lemma spread {s:Seats}{p} (h:s.stable p)(i j):(film s i j).stable (campk p):=by
    intro x hx; have he:=h x hx
    refine ⟨he.1,?_,?_⟩
    · change p.height.f _ (dec (enc ((s.info,i,j):Stool)):Stool).1=_
      rw [dec_round]; exact he.2.1
    change p.bank.f _ (dec (enc ((s.info,i,j):Stool)):Stool).1=_
    rw [dec_round]; exact he.2.2
lemma spanFilm {s:Seats}{p H}(h:Live s.head p H)(i j): Live (film s i j).head (campk p) H:=by
    change (2:ℕ)^H  ≤  p.store.f _ (dec (enc ((s.info,i,j):Stool)):Stool).1
    rw [dec_round]; exact h

end ExactDerandomization.Reed

end

section

namespace ExactDerandomization.Reed
open Counter Relay Rill Fret Buf Analysis Hie At Finset Seats Poolx Board
open Fret.Lyric

namespace Lu
noncomputable section
namespace Standard
variable {s p T}(h:Standard s p T)
include h
lemma shins(c i n:ℕ) (he:(n:ℝ) ≤ massB i s.d) : Chor p c T s (son n i) (n:ℝ):=by
    have hp : (Coin.ofZ n).v=(n:ℝ):=by simp
    rw [← hp]; apply Chor.played h.st h.he (fun x _=> rfl)
    rw [hp,abs_of_nonneg (by positivity)]; exact he
lemma rove (c n):Chor p c T s (kohn n) (n:ℝ):=h.shins c n n (swellB (stable_home h.st).1.1).le
lemma sil {c}: Chor p c T s zeroE 0:=by
    convert h.shins c 0 0 (by simp [massB]) using 1 <;> first | (with_reducible_and_instances rfl) | (norm_num)
variable {c f g x y}
lemma up0 (he:Chor p c T s f x) (hg:Chor p c T s g y):Chor p c T s (Lu.sup f g) (max x y):=
     he.minuet hg h.st .greater
lemma lo0 (he:Chor p c T s f x) (hg:Chor p c T s g y):Chor p c T s (Lu.inf f g) (min x y):=
     he.minuet hg h.st .lesser
lemma additions (he:Chor p c T s f x) (hg:Chor p c T s g y): Chor p c T s (psum f g) (x+y):=
     he.minuet hg h.st .plus
lemma dubs (he:Chor p c T s f x) (hg:Chor p c T s g y): Chor p c T s (diff f g) (x-y):=
     he.minuet hg h.st .minus
lemma mult0 (he:Chor p c T s f x) (hg:Chor p c T s g y): Chor p c T s (times f g) (x*y):=
     he.minuet hg h.st .prod
lemma ring0 (he:Chor p c T s f x)(w)(hb:|x|  ≤  massB w s.d):Chor p c T s (reset f w) x:=by
    have ht:Doop.val .plus x 0=x:=add_zero _
    have hu:|Doop.val .plus x 0|  ≤  massB w s.d:=by rw [ht]; exact hb
    convert Chor.doo h.st he h.sil hu using 1 <;> first | (with_reducible_and_instances rfl) | (exact ht.symm)
end Standard
end
end Lu

end ExactDerandomization.Reed

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorInterfaces
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Typed estimator requests, traversal interfaces, and terminal configurations.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Chime
open Counter Relay Rill Glass Fret Mint Swirl Finset

open Scheme

namespace Dome
variable (p:Dome)
lemma future {u}(h:p.won u 0):p.won u (p.high u):=(p.till ..).2 ⟨le_rfl,h⟩

open Rod

lemma Shape.bookB {p} (h:Shape p)(u v t): p.l.book (bell u v t)=⟨p.W u,t⟩:=by rw [h.strut,p.s.born]

end Dome
end ExactDerandomization.Chime

end

section

namespace ExactDerandomization.Chime
open Counter Relay Rill Glass Fret Mint Swirl Finset Scheme Glass.Rod
open Seats
namespace Dome
variable (p:Dome)

namespace Suite
variable {p:Dome}{u}(h:p.Suite u)
include h
/-- Issue after inserting a command in the main program. -/
lemma hired (f:ℕ)(t:ℕ)(hl:bell u f t ≤ p.F.limit){i b c}
    (he:1  ≤  c)(hh:c ≤ p.slope)
    (hg:Lot.Mane p.l c ⟨p.W u,t⟩ (p.D u) (bell u f t) p.l.P (0,i) b):
    p.talk (bell u f t) i b:= by
   refine (hg.mono hh he).issue ?_ hl h.shape.rateC
   rw [h.shape.bookB]

lemma descend {v:ℕ}(hk:p.W v+p.D u  ≤  p.W u): p.won v 0 ∧
                 p.high u+p.slope*p.D u ≤ p.high v:= by
   have h0:=p.future h.paid
   have hp:=Nat.mul_le_mul_left p.slope hk
   have hr:p.loadC v (p.high u+p.slope*p.D u) ≤  p.H:= by unfold won loadC at *; nlinarith
   obtain ⟨hz,hh⟩:= (p.till ..).1 hr; exact ⟨hh,hz⟩

lemma pull_shot {v:ℕ} (hk:p.W v+p.D u ≤ p.W u)(i t q)
     {c z:ℕ}(hz:Punct (p.chord u i q).head c z)(hm:1 ≤ c)(x:ℕ):p.l.jump c ⟨p.W u,t⟩ (p.D u) z (bell v x t):=by
   unfold Lot.jump; rw [h.shape.bookB v]
   dsimp only; refine ⟨hk,movespan (punctspan hz hm (p:=(p.chord u i q).head)) ?_⟩
   change p.D u ≤ _; omega

end Suite

/- virtual underlying p.chord, map info to hole for the external shot. -/
namespace Bullet
lemma past (p:Dome){u v q y:ℕ}{f:Cub ℕ ℕ}{c i:ℕ}
     (he : p.Suite u)(hm:2 ≤ c)(hz:i∈p.P)
     (hh:p.W v+p.D u ≤ p.W u)(hr:f.f p.x q=hole v y)
     (t b j:ℕ)(h1:j∈p.P)(ht:Punct (p.chord u i q).head c b)
     {a a':Pane}(ha:p.r.proper a)(ha':p.r.proper a')
     (hv:p.talk (bell v y t) (glove a i) (b,glove a' j)):
    Lot.Mane p.l c ⟨p.W u,t⟩ (p.D u) (postcard q t) (snap f)
            (0,glove a i) (b,glove a' j):=by
   let sr (a:Pane)(j:ℕ):=(p.chord u j q).seat (glove a j)
   have hph (j) (e:j∈p.P)(a)(ha:p.r.proper a):(sr a j).OK:=he.pit e q (glove a j) ⟨a,ha,rfl⟩
   apply Lot.Mane.toss (q':=bell v y t) (a':=(b,glove a' j)) _ rfl _ _ _ hv
   · change lookup f p.x _=_; simp only [lookup,postcard,dec_round,hr,bell]
   · exact plight (punct0 (hph i hz a ha) hm) (hph _ hz _ ha) (le_trans (by omega) hm)
   · exact plight (p:=sr a' j) ht (hph j h1 _ ha') (by omega)
   apply he.pull_shot hh i t q _ (by omega)
   exact punct0 (has_home (he.pit hz q)) hm

lemma copy (p:Dome){u v q y:ℕ}{f:Cub ℕ ℕ}{c i:ℕ}
     (he : p.Suite u)(hm:2 ≤ c)(hz:i∈p.P)
     (hh:p.W v+p.D u ≤ p.W u)(hr:f.f p.x q=hole v y)
     {t b:ℕ}(ht:Punct (p.chord u i q).head c b)(hv:p.swears (bell v y t) i b):
    hear (p.chord u i q) t c (snap f) 0 b:=by
   rintro x ⟨a,ha,rfl⟩
   exact past p he hm hz hh hr t b i hz ht ha ha (hv a ha)

lemma clef (p:Dome){u v q y:ℕ}{f:Cub ℕ ℕ}{c i:ℕ}
     (he:p.Suite u)(hm:roomS ≤ c)(hz:i∈p.P)
     (hh:p.W v+p.D u ≤ p.W u)(hr:f.f p.x q=hole v y)
     {H E S}(ht:S ≤ H){X:ℝ}(hv:p.Voice v i y H (E*p.D u) X):
   band (p.chord u i q) c S E (snap f) X:= by
   obtain ⟨w,hA,hv⟩:=hv
   refine ⟨w,fun x hx=>⟨⟨hA.1,fun t hg=> hA.2 t (hg.trans ht)⟩,⟨fun t hg=>?_⟩⟩⟩
   have he1:=safe_d hA (hg.trans ht)
   have hl : Punct (p.chord u i q).head c (enc (dsign w t)):=by
      unfold Punct; have hh : lb (enc (dsign w t)) ≤  lb capD:=lb_mono (slate_le _ he1)
      have hi:=he.well.1; change _+_ ≤  c*p.D u
      unfold roomS at hm; nlinarith
   exact copy p he (by unfold roomS at hm; omega) hz hh hr hl (hv t (hg.trans ht)) x hx

end Bullet
end Dome
end ExactDerandomization.Chime

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ConfigurationGraph
attribute [-instance] _root_.OAI.ExactDerandomization.Analysis.Env.pathFin _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Uniform numerical encodings and finite configuration graphs of randomized machines.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! Configuration reduction: numerical encoding.
Positions on work tapes represented relatively, by two binary stacks. Absolute
head positions are not observed by the machine; space bounds on the original
run give polynomial bounds on these relative encodings.
-/
namespace ExactDerandomization.Base

lemma Zip.unique {A A' : Zip} {b b' : Bool} {d : Direction}
    (h : front A.2=front A'.2)
    (e : A.act b d=A'.act b' d) : A=A' := by
  have H : ∀ (z w : ℕ), front z=front w → z/2=w/2 → z=w := by
    intro z w h h'
    rw [← push_front z,h,h',push_front]
  cases d <;> simp only [Zip.act,Prod.mk.injEq] at e
  ·
    apply Prod.ext
    · exact H _ _ (by simpa using congrArg front e.2) e.1
    · apply H _ _ h
      simpa using congrArg (fun a : ℕ => a/2/2) e.2
  · exact Prod.ext e.1 (H _ _ h (by simpa using congrArg (fun a : ℕ=>a/2) e.2))
  · exact Prod.ext (by simpa using congrArg (fun a : ℕ=>a/2) e.1) (H _ _ h e.2)

end ExactDerandomization.Base

end

section

namespace ExactDerandomization.Base

namespace R
variable {q w h : ℕ} (M : Machine q w h)

variable {M}

variable (M)

lemma minput_range (x : Word) (i : ℕ) (d : Direction) :
    i ≤ minput x i d + 1 ∧ minput x i d ≤ i+1 := by
  cases d <;> dsimp [minput] <;> grind

lemma step_inj (x : Word) (A A' : R w h) (b b' : Bool)
    (hk : A.step M x b=A'.step M x b') (hh : A.hint q b=A'.hint q b')
    (h : A.st<q+1) (h' : A'.st<q+1) : A=A' := by
  simp only [hint,Prod.mk.injEq] at hh
  obtain ⟨rfl,hst,hin,hq⟩ := hh
  have he : A.inp=A'.inp := by
    funext i
    have hv := congrFun (congrArg R.inp hk) i
    have hm := congrArg Fin.val (congrFun hin i)
    simp only [step] at hv
    have hs := minput_range x (A.inp i) ((A.action M x b).inputMove i)
    have ht := minput_range x (A'.inp i) ((A'.action M x b).inputMove i)
    dsimp only at hm
    omega
  have ha : A.action M x b=A'.action M x b := by rw [action,action,out,out,hst,he,hq]
  refine R.ext ?_ ?_ he ?_
  · have H := congrArg R.tm hk; simp [step] at H; exact H
  · simpa [R.state,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt h'] using congrArg Fin.val hst
  · funext i
    have hv := congrFun (congrArg tapes hk) i
    simp only [step,ha] at hv
    exact Zip.unique (congrFun hq i) hv

end R
end ExactDerandomization.Base

end

section

namespace ExactDerandomization.Base

lemma wrap_lo {m a z} (h : a < m) : wrap m a z % m = a := by
  rw [wrap, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
lemma wrap_hi {m a z} (h : a < m) : wrap m a z / m = z := by
  rw [wrap,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h, Nat.zero_add]

lemma enc_dec (m d z : ℕ) : enc m (upper m d z) (dec m d z) = z := by
  induction d generalizing z with
  | zero => rfl
  | succ d ih =>
    simp only [enc, upper,dec,Fin.cons_zero,Fin.cons_succ,ih,wrap, Nat.mod_add_div]

lemma dec_enc (m z : ℕ) {d : ℕ} (v : Vec d) (h : ∀ i, v i < m) :
    dec m d (enc m z v) = v ∧ upper m d (enc m z v) = z := by
  induction d with
  | zero => exact ⟨funext (fun i => Fin.elim0 i),rfl⟩
  | succ d ih =>
    obtain ⟨e,e'⟩ := ih (fun i=>v i.succ) (fun i=>h _)
    simp [enc,dec,upper,wrap_lo (h 0),wrap_hi (h 0),e,e']
    funext i; refine Fin.cases ?_ ?_ i <;> simp

lemma upper_le {a b} (m d) (h : a≤b) : upper m d a ≤ upper m d b := by
  induction d generalizing a b with
  | zero => exact h
  | succ d ih => exact ih (Nat.div_le_div_right h)

lemma wrap_bound {m a z k} (h : a < m) (e : z<k) : wrap m a z < m*k := by
  unfold wrap
  nlinarith

lemma enc_bound {m z k d} (e : z<k) (v : Vec d) (h : ∀ i, v i < m) :
    enc m z v < m^d * k := by
  induction d with
  | zero => simpa [enc] using e
  | succ d ih =>
    calc enc m z v < m*(m^d*k) := wrap_bound (h _) (ih _ (fun i=>h _))
         _ = _ := by ring

namespace R
variable {w h : ℕ}

lemma id_recov (m w h n) :
    (recov w h m n).id m = n := by
  unfold id recov wrap
  simp only [Nat.mod_add_div, enc_dec]

lemma recov_id {A : R w h} {m} (he : A.Small m) : recov w h m (A.id m)=A := by
  obtain ⟨_,hs,hi,ht⟩ := he
  have hl (z : ℕ) := dec_enc m z (fun i=> (A.tapes i).1) (fun i=> (ht i).1)
  have hr (z : ℕ) := dec_enc m z (fun i=> (A.tapes i).2) (fun i=> (ht i).2)
  have hin (z : ℕ) := dec_enc m z A.inp hi
  simp only [id, recov,(hr _).2,(hl _).2,(hin _).2,(hr _).1,(hl _).1,
    (hin _).1,wrap_hi hs,wrap_lo hs]

lemma id_lt {A : R w h} {m} (he : A.Small m) :
    A.id m < total w h m :=
  enc_bound (enc_bound (enc_bound (wrap_bound he.2.1 he.1)
    _ he.2.2.1) _ fun i=>(he.2.2.2 i).1) _ fun i=>(he.2.2.2 i).2

lemma recov_mono (m w h) (a b) (he : a≤b) :
    (recov w h m a).tm ≤ (recov w h m b).tm :=
  Nat.div_le_div_right (upper_le _ _ (upper_le _ _ (upper_le _ _ he)))

end R
end ExactDerandomization.Base

end

section

namespace ExactDerandomization.Base

namespace Source
variable {q w h : ℕ} (P : Source q w h)

lemma steps_to {x n b y} (h : P.next x n b = some y) :
    P.legal x (P.row x n) ∧ (P.row x n).tm<P.clock x ∧ P.legal x (P.row x y) ∧
      (P.row x n).step P.mach x b=P.row x y := by
  dsimp only [next] at h; split at h
  · rename_i he
    obtain rfl := Option.some.inj h
    unfold row at he
    simp only [row,ident, R.recov_id he.2.2.1]; exact ⟨he.1,he.2.1,he.2.2,trivial⟩
  · simp at h

lemma mem {x n} (h : P.legal x (P.row x n)) : n ∈ P.dom x := by
  have e := R.id_lt h.1
  simp only [row,R.id_recov] at e; exact Finset.mem_range.mpr e

lemma forward {x n b y} (e : P.next x n b = some y) : n < y := by
  by_contra! hy
  have hm := R.recov_mono (P.mrad x) w h y n hy
  have hk := congrArg R.tm (P.steps_to e).2.2.2
  simp only [row,R.step] at hk; omega

lemma S_nonneg (x n j) : 0≤ P.S x n j := by unfold S; positivity
lemma S_le (x n j) : P.S x n j ≤ 1 := by unfold S edge; split <;> split <;> norm_num

lemma S_pos {x n j} :
    0<P.S x n j ↔ P.next x n false=some j ∨ P.next x n true=some j := by
  unfold S edge; split <;> split <;> simp_all

open Finset
lemma avg_S (x n) (f) :
    P.avg x n f = ∑ j ∈ P.dom x, P.S x n j * f j := by
  let term (b : Bool) j : ℚ := if P.next x n b= some j then f j/2 else 0
  have he (b : Bool) : payoff f (P.next x n b)/2=∑ j∈P.dom x,term b j := by
    cases h : P.next x n b with
    | none => simp [term,payoff,h]
    | some j => simp [term,payoff,h,P.mem (P.steps_to h).2.2.1]
  have hk (j) : P.S x n j * f j= term false j + term true j := by
    unfold S edge term; split <;> split <;> norm_num <;> ring
  simp [avg,add_div,he,hk,sum_add_distrib]

lemma S_sub (x n) : ∑ j ∈ P.dom x, P.S x n j ≤ 1 := by
  have h := P.avg_S x n (fun _=>1)
  simp at h
  rw [← h]; unfold avg
  cases P.next x n false <;> cases P.next x n true <;> norm_num [payoff]

lemma dead {x n} (e : P.fin x n=true) (b) : P.next x n b = none := by
  simp only [fin,decide_eq_true_eq] at e
  simp [next,e.2.1]

lemma out_degree (x n) :
   ((P.dom x).filter (fun j=>0<P.S x n j)).card ≤ 2 := by
  let f (b : Bool) := (P.next x n b).getD 0
  have he : (P.dom x).filter (fun j=>0<P.S x n j) ⊆ Finset.univ.image f := by
    intro j h
    obtain a|a := (S_pos P).1 (Finset.mem_filter.1 h).2
    · exact Finset.mem_image.2 ⟨false, Finset.mem_univ _,by simp [f,a]⟩
    · exact Finset.mem_image.2 ⟨true, Finset.mem_univ _,by simp [f,a]⟩
  exact le_trans (Finset.card_le_card he) (by
    simpa only [Finset.card_univ,Fintype.card_bool] using Finset.card_image_le (s:=Finset.univ) (f:=f))

lemma in_degree (x y) :
   ((P.dom x).filter (fun n=>0<P.S x n y)).card ≤ Fintype.card (R.Hint q w h) := by
  classical
  let v := (P.dom x).filter (fun n=>0<P.S x n y)
  change v.card ≤ _
  let b n : Bool := if P.next x n true=some y then true else false
  have hs (n) (hn : n∈v) : P.next x n (b n)=some y := by
    have hv := P.S_pos.1 (Finset.mem_filter.1 hn).2
    dsimp only [b]; split <;> grind
  let code (n : ↥v) := (P.row x n.val).hint q (b n.val)
  have hi : Function.Injective code := by
    intro n m he
    have hn := P.steps_to (hs n n.prop)
    have hm := P.steps_to (hs m m.prop)
    have e := R.step_inj P.mach x _ _ _ _ (hn.2.2.2.trans hm.2.2.2.symm) he hn.1.2 hm.1.2
    apply Subtype.ext
    simpa only [row, ident,R.id_recov] using congrArg (P.ident x) e
  simpa using Fintype.card_le_of_injective _ hi

lemma bounded (x k n) : 0≤P.potential x k n ∧ P.potential x k n ≤ 1 := by
  induction k generalizing n with
  | zero => unfold potential reward; split <;> norm_num
  | succ k ih =>
    cases h : P.fin x n with
    | true => simp [potential,reward,h,avg,P.dead h,payoff]
    | false =>
      have H (b) : 0 ≤ payoff (P.potential x k) (P.next x n b) ∧
            payoff (P.potential x k) (P.next x n b) ≤ 1 := by
        cases P.next x n b <;> simp [payoff, ih]
      have ht := H true
      have hf := H false
      simp [potential,reward,h,avg]
      constructor <;> linarith

lemma stable (x n k) (h : P.clock x ≤ (P.row x n).tm+k) :
    P.potential x k n=P.potential x (k+1) n := by
  induction k generalizing n with
  | zero =>
    have he (b) : P.next x n b=none := by
      simp only [Nat.add_zero] at h; simp [next,not_lt.2 h]
    simp [potential,avg,he,payoff]
  | succ k ih =>
    have he (b) : payoff (P.potential x k) (P.next x n b) =
                    payoff (P.potential x (k+1)) (P.next x n b) := by
      cases hb : P.next x n b with
      | none => rfl
      | some j =>
        apply ih
        have H := congrArg R.tm (P.steps_to hb).2.2.2
        simp only [R.step] at H
        omega
    change P.reward x n+ _=P.reward x n+_
    unfold avg; rw [he,he]

lemma pr_eq (x n) : P.pr x n=P.reward x n + P.avg x n (P.pr x) := by
  exact stable P x n (P.clock x) (by omega)

end Source
end ExactDerandomization.Base

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Fourth-root norms and integrated error estimates for the compressed estimator.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! Dyadic estimates, with nonnegative integer exponents only. -/
namespace ExactDerandomization.Est
noncomputable section
open Analysis At Hie Buf Finset

lemma box0 (i) : 0<box i := by unfold box; positivity
lemma box_one (i) : 1≤box i := by unfold box; exact one_le_pow₀ (by norm_num)
lemma boxP (i j : ℕ) : box (i+j)=box i*box j := pow_add ..
lemma dryP (i j : ℕ) : dry (i+j)=dry i*dry j := by simp only [dry,boxP,mul_inv]
lemma boxM (i j) : box (i*j)=(box i)^j := pow_mul ..
lemma unify (i) : box i * dry i=1 := by unfold dry; rw [mul_inv_cancel₀ (box0 i).ne']
lemma reunite (i) : dry i*box i=1 := by rw [mul_comm,unify]
lemma box_mono : Monotone box := by
   intro a b e; unfold box; gcongr; linarith

lemma exp_big (n : ℕ) : n+1≤2^n := by
   induction n with
   | zero=>simp
   | succ n ih=> rw [pow_succ]; omega
lemma gapD_pos (L i) : 1≤gapD L i :=  show 0<gapD L i from pow_pos (by omega) _
lemma gapD_succ {L i} (hi : i+1<L) : gapD L i=gapD L (i+1)*2 := by
   unfold gapD
   rw [show L-1-i=L-1-(i+1)+1 by omega,pow_succ]

end
end ExactDerandomization.Est

end

section

/-! Averaging on the rate conditions, without any frozen bits.
In this calculation w=0. The outer variant uses deterministic exact
endpoint equality. -/
set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Finset

variable {n : ℕ} [Fact n.Prime]
lemma rr (i) : rate i = dry i^4 := rfl

end
end ExactDerandomization.Est

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Finset

variable {n : ℕ} [Fact n.Prime]

lemma shrink {a b} (h:a≤b) : rate b/rate a=dry (b-a)^4 := by
   have he : rate b=dry (b-a)^4*rate a := by
      calc rate b=dry (b-a+a)^4 := by rw [Nat.sub_add_cancel h,rr]
           _ = _ := by rw [dryP,rr,mul_pow]
   rw [he,mul_div_cancel_right₀ _ (rate_pos _).ne']
lemma swell {a b} (h:a≤b) : rate a/rate b=box (b-a)^4 := by
   rw [← inv_div (rate b),shrink h,dry,inv_pow]
   simp
lemma odds {a b n} (hp: 2^b≤n) (h:a≤b) :
    pct n a / pct n b ≤ (2*box (b-a))^4 := by
   have he:= (pct_bounds hp).1
   have ha:= (pct_bounds (k:=a) (le_trans (Nat.pow_le_pow_right (by omega) h) hp)).2
   calc _ ≤ (16*rate a)/rate b := by
             gcongr
             · have hh:= rate_pos a
               positivity
             · exact rate_pos _
        _ = _:= by rw [mul_div_assoc,swell h]; ring

lemma coarse_pay {a k} (h:k≤a) :
    loaded n a k=box (a-k)^4 := by
   unfold loaded nar; rw [max_eq_left h,swell h,div_self (pct_pos (NeZero.pos _) _).ne',mul_one]
lemma cost_pos (n : ℕ) [Fact n.Prime] (a k) : 0<loaded n a k :=
   mul_pos (div_pos (rate_pos _) (rate_pos _))
           (div_pos (pct_pos (NeZero.pos _) _) (pct_pos (NeZero.pos _) _))

lemma burden {k a} (hp: 2^(nar a k)≤n) :
    loaded n a k ≤ 16 * box (4*distn a k) := by
   let l:=nar a k
   rcases le_total k a with h|h
   · rw [coarse_pay h,distn, Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.mul_comm,boxM]
     have := box_one (a-k)
     nlinarith [show 0≤box (a-k)^4 by positivity]
   unfold loaded
   rw [show nar a k=k from max_eq_right h,shrink h]
   have hh : 2^k≤n:= by rwa [nar,max_eq_right h] at hp
   refine le_trans (mul_le_mul_of_nonneg_left (odds hh h) (by positivity)) ?_
   have hu:=box_one (4*distn a k)
   rw [← mul_pow,show dry (k-a)*(2*box (k-a))=2 from ?_]
   · linarith
   rw [mul_left_comm,reunite,mul_one]

end
end ExactDerandomization.Est

end

section

namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

namespace Stair

variable (s : Stair)

lemma cheap {m k i} (he:m< s.reach k i) :
    s.gap i ≤ s.slack m ∧ s.cut k ≤ s.slack m ∧ m+1< s.M := by
  have hh : 1 ≤ s.gap i:= gapD_pos ..
  unfold reach at he
  unfold slack; omega

lemma full {k i m} (h : m∈s.layers k i) (hh:i< s.L) :
    s.gap i≤ s.slack m ∧ s.slack m< 2*s.gap i := by
   obtain ⟨ha,hb⟩:=mem_Ico.1 h
   obtain ⟨hk,hl,ht⟩:=s.cheap hb
   refine ⟨hk,?_⟩
   cases i with
   | zero =>
     unfold gap gapD L
     have he : s.M< 2^(s.M.log2+1):= Nat.lt_log2_self
     rw [show s.M.log2+1-1-0=s.M.log2 by omega]; rw [pow_succ] at he
     unfold slack; omega
   | succ i=>
     change s.reach k i≤ m at ha
     have hx : s.gap i=s.gap (i+1)*2 := gapD_succ hh
     unfold reach at ha hb
     unfold slack; omega

end Stair
end
end ExactDerandomization.Est

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorOperations
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Error bounds for products, rank queries, and transported estimator values.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Est
noncomputable section
open Analysis Hie At Buf Finset

variable {n : ℕ} [Fact n.Prime]

lemma spins {k : ℕ} (h : 2^k≤n) : in01 (peeler n k) :=
   ⟨(div_pos (rate_pos _) (pct_pos (NeZero.pos _) _)).le,
     (div_le_one (pct_pos (NeZero.pos _) _)).mpr (pct_bounds h).1⟩

end
end ExactDerandomization.Est

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_HierarchicalEstimator
attribute [-simp] _root_.OAI.ExactDerandomization.Helix.Foil.recovery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
The hierarchical estimator and its well-founded error induction.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

/-! Analytical estimator over the hierarchy. -/
namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset

variable {n : ℕ} [Fact n.Prime]

namespace Scene
variable (v : Scene n)
lemma aligned (i) : (v.stage i).p=v.P := Prize.par ..
lemma fits (h:v.SetUp) {i} (hi:i≤v.roof) : 2^i ≤ n :=
    le_trans (Nat.pow_le_pow_right (by omega) hi) h.fuel

end Scene

end
end ExactDerandomization.Net

end

section

/-! The estimates as mathematical values by well-founded additive recursion.
There is no salt; the restoring implementation uses deterministic catalytic
endpoint equality. -/
namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset

variable {n : ℕ} [Fact n.Prime]

lemma vault {s : Scene n} (j i) (h : i<j) : rolls s j i=forecast s i := by
   induction j with
   | zero=>omega
   | succ j ih=>
     rw [rolls]; dsimp only; split
     · next he=>subst j; rfl
     · exact ih (by omega)

end
end ExactDerandomization.Net

end

section

namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset

variable {n : ℕ} [Fact n.Prime]
namespace Quest
variable (q:Quest) (s:Scene n)
lemma trayBudget {M k l m} (hz:q.ready s M) (he:k∈q.tray s l M)
    (hh:m≤ M-(q.stair s M).cut k) :
   nar q.a k+m ≤ s.roof := by
   obtain ⟨ha,hb⟩:=mem_filter.mp he; replace ha:=mem_range.1 ha
   obtain ⟨_,_,_,_,_,_⟩:=hz
   dsimp only [stair,key,Stair.cut,distn] at hh
   unfold nar; omega

end Quest

end
end ExactDerandomization.Net

end

section

namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset Tuned
variable {n : ℕ} [Fact n.Prime]

namespace Quest
variable {s : Scene n} {q : Quest} {b:Batch}

lemma Befit.count (h:Befit s q b) {M} (he:q.ready s M) : b.count≤ s.P.T := by
   obtain ⟨_,_,_,_,_,hs⟩:=he
   obtain ⟨-,he|⟨he,-⟩⟩|⟨-,_,e1,-⟩ :=h
   · rw [he] at hs; exact hs.2.le
   · rw [he] at hs; exact hs.2.le
   · exact le_of_eq e1
lemma Befit.pos (h:Befit s q b) (ht:b.trim=true) : 0<b.count := by
   rcases h with h|h
   · simp [ht] at h
   rw [h.2.2.1]; exact s.P.tOK.1

lemma eddy {M k m u} (he:q.ready s M) (hr:k∈q.tray s q.i M)
   (hp:m≤ M-(q.stair s M).cut k) (hv:q.i≤u) (ha:u≤q.u) :
    (q.binReq u k).ready s m := by
   have hw:= q.trayBudget s he hr hp
   obtain ⟨hi,hu,hk,hz,ht,hs⟩:=he
   have hm : m≤M:= by omega
   exact ⟨hi,hv,le_max_right ..,by dsimp only [binReq]; omega,hw,(mem_filter.1 hr).2⟩

lemma BendOK {a m M} (e:Befit s q b) (hp : q.ready s M) (hh:0<b.count)
   (hi:q.i≤a) (hm:a+m≤ s.roof) (hl : m≤M) :
   (q.bend b a).ready s m := by
   have ht:b.count-1< s.P.T:=by have :=e.count hp; omega
   obtain ⟨ha,hb,hc,hd,hs,hj⟩:=hp
   exact ⟨ha,hb,hi,by unfold bend; dsimp only; omega,hm,rfl,ht⟩

end Quest
end
end ExactDerandomization.Net

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Net
noncomputable section
open Est Hie At Analysis Buf Finset Tuned
variable {n : ℕ} [Fact n.Prime] {s:Scene n} {M:ℕ} {r:Roll n} {T:Tonic s.P}

namespace Scene
variable (s:Scene n)
lemma mature (i) : s.stage (i+1)=(s.stage i).next n := rfl

end Scene
end
end ExactDerandomization.Net

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ProbabilityDecision
attribute [-instance] _root_.OAI.ExactDerandomization.Grain.Rock.primed _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Conditioning at the initial configuration and deterministic separation of acceptance probabilities.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Stage
noncomputable section
open Hie Est At Analysis Buf Net Finset

namespace Raw
variable {q w h : ℕ} (P : Base.Source q w h) (x : Word) (u : Wares)

lemma honestly : (H P x u).Correct := by
   let Q:=H P x u
   change Q.Correct; refine ⟨?_,fun i=>?_,fun i=>?_,?_⟩
   · constructor
     · intro i j; change 0≤(P.S x i j:ℝ); exact_mod_cast (P.S_nonneg x i j)
     · intro i j; change (P.S x i j:ℝ) ≤1*rate 0; rw [rate0,one_mul]; exact_mod_cast P.S_le x i j
     · intro i; change ∑ j∈P.dom x,(P.S x i j:ℝ)≤ 1
       exact_mod_cast P.S_sub x i
     intro i j hi
     change 0< (P.S x i j:ℝ) at hi
     have he:=(P.S_pos (x:=x) (n:=i) (j:=j)).1 (by exact_mod_cast hi)
     have ht b (e : P.next x i b=some j): i∈P.dom x ∧ j∈P.dom x∧i<j :=
       ⟨P.mem (P.steps_to e).1,P.mem (P.steps_to e).2.2.1,P.forward e⟩
     rcases he with h|h <;> exact ht _ h
   · change 0≤(P.reward x i:ℝ); unfold Base.Source.reward; split <;> norm_num
   · have hp:=P.bounded x (P.clock x) i
     change (0:ℝ)≤ (P.pr x i:ℝ) ∧ (P.pr x i:ℝ)≤1
     unfold Base.Source.pr; exact_mod_cast hp
   ext i
   have ht:=P.pr_eq x i
   rw [P.avg_S] at ht
   change (P.pr x i:ℝ)= (P.reward x i:ℝ)+∑ j∈P.dom x,(P.S x i j:ℝ)*(P.pr x j:ℝ)
   exact_mod_cast ht

end Raw

variable {q w h n : ℕ} [Fact n.Prime]

namespace Matter
variable (m : Matter q w h n)
lemma cseq {p:m.w0.Proof} (he:m.ready p) {k : ℕ} (h:k≤ m.B) :
      (m.s.stage k).S ⊆ range (m.w0.levels m.B) := by
   have hk (j : ℕ) : (m.s.stage j).S ⊆ range (2^m.B*m.w0.p.M^j) := by
      induction j with
      | zero=>
        change range (m.P.size m.x) ⊆ range _
        simpa using range_mono he.2.1
      | succ j ih=>
        intro x hx
        rw [m.s.mature,Stg.next] at hx
        obtain ⟨y,hv,i,hu,rfl⟩:=repr_copy hx
        have hl:=mem_range.1 (ih hv)
        let M:=m.w0.p.M
        have hM:(m.s.stage j).p.M=M:=by rw [m.s.aligned]; rfl
        apply mem_range.2
        rw [hM]; rw [hM] at hu
        unfold radix; rw [pow_succ]
        change i+M*y<2^m.B*(M^j*M)
        nlinarith
   apply (hk k).trans (range_mono ?_)
   let M:=m.w0.p.M
   have he:M≤2^M:= le_trans (by omega) (exp_big M)
   change 2^m.B*M^k ≤ 2^((1+M)*m.B)
   rw [add_mul,pow_add,pow_mul,pow_mul]
   gcongr <;> first | omega | positivity | exact Nat.one_le_pow M 2 (by omega)
lemma lineup {p:m.w0.Proof} (he:m.ready p) : m.s.SetUp := by
   refine ⟨Raw.honestly ..,rfl,he.2.2.2.1,he.2.2.2.2,
        fun i hi=> le_trans (card_le_card (m.cseq he hi)) (by simp [s]),fun i hi=>?_,p.wind⟩
   apply (m.cseq he hi).trans (range_mono ?_)
   apply le_trans _ he.2.2.2.2
   change 2^m.w0.density m.B ≤ 2^(m.w0.top m.B+m.B+m.w0.density m.B+1)
   exact Nat.pow_le_pow_right (by omega) (by omega)

end Matter
end
end ExactDerandomization.Stage

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_FiniteFieldPrograms
attribute [-instance] _root_.OAI.ExactDerandomization.Mint.Mill.loanD
attribute [-simp] _root_.OAI.ExactDerandomization.Chime.Harp.keyp _root_.OAI.ExactDerandomization.Chime.Harp.path0 _root_.OAI.ExactDerandomization.Chime.Scheme.markB _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.Reed.Board.numbers _root_.OAI.ExactDerandomization.Sub.decname
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Uniform prime-field enumeration and finite arithmetic for deterministic probability decisions.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Grain
open Relay Counter Rill Analysis Square Affine Env Wrap Finset

variable {n:ℕ} [Fact n.Prime]

namespace Print
set_option synthInstance.maxSize 4096
noncomputable section

omit [Fact (Nat.Prime n)] in
lemma rn (x:Page)(h:brief x n): ncard (den n x)=x:= by
   obtain ⟨⟨ht,hf⟩,hq,hz⟩:=h
   simp [ncard,den,vmap,ZMod.val_natCast,Nat.mod_eq_of_lt,ht,hf,hq,hz]
lemma built (x:Stamp)(h:on x n):∃ s:Channel n,badge s=x:=by
   obtain ⟨ha,hb,hk⟩:=h
   have hp : den n x.1 ≠0:= by
      intro he; apply hb; rw [← rn x.1 ha,he]; simp [ncard,vmap,Prod.ext_iff]
   exact ⟨(⟨den n x.1,hp⟩,den n x.2),by simp [badge,rn x.1 ha,rn x.2 hk]⟩
lemma fill (x:Issue)(h:revealed x n): ∃ s:Env n 0,issued s=x:=by
   rcases x with ⟨a,b,c⟩
   obtain ⟨u,rfl⟩:= built a h.1
   obtain ⟨v,rfl⟩:= built b h.2.1
   obtain ⟨w,rfl⟩:= built c h.2.2
   exact ⟨(u,v,w,(0:Salt 0)),rfl⟩

end
open Kn

end Print
end ExactDerandomization.Grain

end

section

namespace ExactDerandomization.Grain
open Relay Counter Rill Analysis Square Affine Env Wrap Finset
namespace Print
noncomputable section

variable {n:ℕ} [Fact n.Prime]
lemma valms (i:ℕ ) (x y:ZMod n): (x+(i:ZMod n)*y).val=ms n i x.val y.val:=by
    have he:(x+(i:ZMod n)*y)= ↑(x.val+i*y.val):=by simp
    rw [he,ZMod.val_natCast]; rfl
lemma nadd (i:ℕ ) (x y:V n): ncard (x+(i:ZMod n)•y)=mix n i (ncard x) (ncard y) :=
    Prod.ext (Prod.ext (valms ..) (valms ..)) (Prod.ext (valms ..) (valms ..))

lemma shoots (a:Channel n) (k i):
    shoot n k i (badge a)=true ↔ hit k (i:ZMod n) a := by
   unfold shoot badge hit vEval; dsimp only; rw [← nadd,decide_eq_true_eq]; simp [ncard,brief,barr,vmap,restr,each,and_assoc]

lemma stretchy (a:Channel n ) (s t:ℕ) (h:(s:ZMod n)≠0) :
   stretch n s t (badge a)=badge (affineChannel (↑s:ZMod n) ↑t h a) := by
   let w:= a.1.val
   unfold stretch badge
   change (_,_)= (ncard ((s:ZMod n)•w), ncard (a.2+(t:ZMod n)•w))
   have he: ncard (0:V n)=0:=by simp [ncard,vmap,Prod.ext_iff]
   apply Prod.ext _ (nadd t a.2 w).symm
   rw [← zero_add ((s:ZMod n) • w)]
   rw [nadd,he]

end
end Print
end ExactDerandomization.Grain

end

section

namespace ExactDerandomization.Grain
open Relay Counter Rill Analysis Square Affine Env Wrap Finset
namespace Print
noncomputable section

variable {n m:ℕ} [Fact n.Prime] [NeZero m]
omit [NeZero m] in
lemma readout (v:V m) : zd (ncard v)=raiseV v:= rfl
lemma redCast (v:Z4):red m v=ncard (reduceV m v):=by
    have h(i:ℤ):(i%(m:ℤ)).toNat=(i:ZMod m).val:=by
       rw [← ZMod.val_intCast]; omega
    simp only [red,ncard,vmap,reduceV,h]
omit [NeZero m] in
lemma reducePol_any (b g) (t: Z4) : reduceV m (pol b g t)=pol b g (reduceV m t) := by
   cases b
   · unfold pol; split
     all_goals
       unfold reduceV lower vmap
       cases he:g.2 with
       | inl u=>
          cases u with
          | inl b=> rcases b with ⟨a,b⟩; cases a <;> simp
          | inr b=>cases b <;> simp
       | inr u=> rcases u with ⟨a,b⟩; cases a <;> cases b <;> simp
   · exact reducePol g t

lemma prints_any (v:V m ) (b g):red m (pol b g (zd (ncard v)))=ncard (act b g v):=by
    rw [readout,redCast,reducePol_any,reraise,act_formula]
lemma recast (g ) (s:Channel n):
    bare n g (badge s)=badge (gens n g s):=by
   let a:=s.1.val; let b:=s.2
   exact Prod.ext (prints_any a false g) (prints_any b true g)
lemma zoom (g k w ) (s:Channel n):
    walkstep n g k w (badge s)=badge (Variant k g w s):=by
    let a:=s.1.val; let b:=s.2
    have he:change1 n g (ncard b) k w=ncard (act true g b+reduceV n (addin (side n k) w)):=by
        rw [change1,redCast,reduce_add,readout,reducePol,reraise,act_formula]
    exact Prod.ext (prints_any a false g) he

lemma fetching (k i:ℕ ) (g ) (s:Channel n):
    fetch n k i g (badge s)=guessP k g (closeP k (↑i:ZMod n) s):= by
     let v:=vEval s (↑i:ZMod n)
     have he:mix n i (badge s).2 (badge s).1=ncard v:=(nadd ..).symm
     rw [fetch,he]
     have ht: reducep (ncard v) (side n k)=ncard (vshort k v):= by
        simp only [reducep,ncard,vshort,vmap,ZMod.val_natCast]
     rw [ht,readout]; rfl

end
end Print
end ExactDerandomization.Grain

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Grain
open Relay Counter Rill Analysis Square Affine Env Wrap Finset
namespace Print
noncomputable section

variable {n:ℕ} [Fact n.Prime]
lemma rose (v:Token)(k j)(s:Env n 0):arch v n k j (issued s)=
                   issued (rol k j (d:=0) (w:=0) le_rfl v.1 v.2 s):=by
    rcases v with ⟨⟨b,i|i|i|i⟩,v⟩ <;> cases b <;>
     rcases s with ⟨s,t,u,w⟩ <;> simp [issued,arch,rol,rollG,unionG,zoom,recast]

lemma landlord (v:Token)(k j x y:ℕ)(s:Env n 0):
    v.2=winner k j (↑x:ZMod n) (↑y:ZMod n) v.1 s ↔
          checkS v n k j x (issued s)=true ∧ checkD v n k j y (issued s)=true :=by
   rcases s with ⟨s,t,u,w⟩; rcases v with ⟨⟨b,i|i|i|i⟩,v⟩ <;>
     cases b <;> simp [issued,winner,checkS,checkD,fetching,eq_comm]

lemma width (r:ℕ)(_:0< r)(n:ℕ)(f:ℕ→ℝ):
   ∑ i∈range (r*n),f i = ∑ i∈range r, ∑ j∈range n,f (i+j*r):=by
   induction n with
   | zero=> simp
   | succ n ih=>
     conv_rhs => arg 2; ext; rw [sum_range_succ]
     rw [mul_add,mul_one, sum_add_distrib,← ih]
     have ht := sum_range_add f (r*n) r
     rw [ht]; simp [Nat.add_comm,mul_comm]

lemma emblem (v:Token→ℝ):
    ∑ i ∈ range rad, v (mark i)= ∑ i:Token,v i:=by
   rw [← Fin.sum_univ_eq_sum_range (fun i => v (mark i))]
   exact Fintype.sum_equiv number _ _ (fun i=>by
       have hp: mark (i:Fin rad).val=number i := congrArg number (Fin.ext (Nat.mod_eq_of_lt i.isLt))
       simp only [hp])

lemma touring (l:ℕ)(f:Paths Atom l → Paths Roller l → ℝ):
    ∑ i ∈ range (rad^l), f (queue l i).1 (queue l i).2 =∑ p,∑ g,f p g:=by
    induction l with
    | zero=> simp [queue]
    | succ l ih=>
      rw [pow_succ',width rad rad_pos]
      let v (s:Token):= ∑ a,∑ b, f (s.1,a) (s.2,b)
      have he (i) (hi:i < rad): ∑ j∈range (rad^l),f (queue _ (i+j*rad)).1 (queue _ (i+j*rad)).2=v (mark i):=by
          convert ih (fun a b=> f ((mark i).1,a) ((mark i).2,b)) using 1
          all_goals try with_reducible_and_instances rfl
          apply sum_congr rfl; intro j hj
          simp only [queue,Nat.add_mul_div_right _ _ rad_pos,Nat.div_eq_of_lt hi,zero_add,
                  mark,Nat.add_mul_mod_self_right]
      have hx:= sum_congr rfl (fun i (e:i∈range rad)=>he i (mem_range.1 e))
      rw [hx,emblem]
      rw [Fintype.sum_prod_type]; rw [pathFold Atom l]
      apply sum_congr rfl; intro a _
      simp_rw [pathFold Roller l]
      unfold v; rw [sum_comm]
end
end Print
end ExactDerandomization.Grain

end

section

set_option synthInstance.maxSize 4096
namespace ExactDerandomization.Grain
open Relay Counter Rill Analysis Square Affine Env Wrap Finset
namespace Print
noncomputable section

variable {n:ℕ}[Fact n.Prime]
lemma limits {v c k j x m H} (h:v ≤ c) (s:Env n 0 ) (b r:Bool) :
   enc ((v,b,issued s):MapState)≤ capz (((n,k,j),x),(c,r,m),H) :=
   bead_mono h (bead_mono (show enc b≤1 by cases b <;> decide) (boxbound s).le)

lemma wellQ (k j x y:ℕ){l:ℕ}(a:Paths Atom l ) (b:Paths Roller l ) (s:Env n 0):
   live k j (↑x:ZMod n) (↑y:ZMod n) (d:=0 ) (w:=0) le_rfl a b s=true ↔
       scoreQ true k j x a b s=true ∧ scoreQ false k j y a b s=true:=by
   induction l generalizing s with
   | zero=> simp [live,scoreQ]
   | succ l ih=>
     cases a with | mk t a=>
      cases b with | mk v b=>
       unfold live scoreQ
       let u:Token :=(t,v)
       have hx:= landlord u k j x y s
       dsimp only [u] at hx
       simp only [Bool.and_eq_true,ite_true, if_true,Bool.false_eq_true,ite_false, if_false]
       split
       · next hz=> have hp:=hx.1 hz; simp [hp,ih]
       next hz=> simp; grind

theorem flowed (b:Bool ) (k j i l c:ℕ ) (x:Word ) (s:Env n 0 ) (v:Bool) :
   spin b x (((n,k,j),i),(c,v,issued s),l) =
        let P:=queue l c
        (c/rad^l, v && scoreQ b k j i P.1 P.2 s,
                         issued (go k j (d:=0 ) (w:=0) le_rfl P.1 P.2 s)) :=by
    let q:Guide:=((n,k,j),i)
    let p:Lap:=(q,(c,v,issued s),l)
    let M:=capz p
    let f (z:ℕ):= min M (enc (goon b x (q,dec z)))
    have he(l':ℕ ) (c':ℕ ) (hv:c' ≤ c ) (v':Bool ) (s':Env n 0):
      forNat (fun _=> f) (enc ((c',v',issued s'):MapState)) l' =
        let P:=queue l' c'
        enc ((c'/rad^l',v'&&scoreQ b k j i P.1 P.2 s',
              issued (go k j (d:=0 ) (w:=0) le_rfl P.1 P.2 s')):MapState):=by
        induction l' generalizing c' v' s' with
        | zero=> simp [forNat,go,scoreQ]
        | succ l' ih=>
          let c0:=c'/rad
          have ht:c0 ≤ c:=le_trans (Nat.div_le_self ..) hv
          let u:=mark c'
          let s0:=rol k j (d:=0 ) (w:=0) le_rfl u.1 u.2 s'
          let b0:=v' && (tossR b u x (q.1,q.2,issued s')).1
          have hh:f (enc ((c',v',issued s'):MapState))=enc ((c0,b0,issued s0):MapState):=by
               dsimp only [f]
               rw [dec_round]; unfold goon
               change min M (enc ((c0,b0,arch u n k j (issued s')):MapState))=_
               rw [rose]; exact min_eq_right (limits ht s0 b0 v)
          rw [forNat_cons,hh,ih c0 ht]
          simp only [c0,b0,q,s0,u, queue, tossR,scoreQ,go,Equiv.trans_apply,Nat.div_div_eq_div_mul,
                          pow_succ',Bool.and_assoc]
    unfold spin
    change dec (forNat _ (min M _) _)=_
    rw [min_eq_right (limits ..),he l c le_rfl]
    · dsimp only; simp only [Wire.eq]
    exact le_rfl

lemma unpacked (k j l a ) (s:Env n 0):
   stepout n k j l a (issued s)=issued
                 (go k j (d:=0 ) (w:=0) le_rfl (queue l a).1 (queue l a).2 s):=by
   rw [stepout,flowed]
lemma exactHit (k j x y l a:ℕ ) (s:Env n 0):
   live k j (↑x:ZMod n) (↑y:ZMod n) (d:=0 ) (w:=0) le_rfl (queue l a).1 (queue l a).2 s=true ↔
     touched true n k j x l a (issued s)=true ∧ touched false n k j y l a (issued s)=true := by
   simp only [touched,flowed, Bool.true_and]; exact wellQ k j x y ..
end
end Print
end ExactDerandomization.Grain

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorInstructions
attribute [-simp] _root_.OAI.ExactDerandomization.SiteX.Line.rolfe _root_.OAI.ExactDerandomization.SiteX.Line.rolff _root_.OAI.ExactDerandomization.Terrain.Stone.roleR
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Instruction encodings and resource parameters for the estimator.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Helix
open Counter Relay Rill Fret Chime Finset

/- Types used by the spine of the system. -/
variable {α} [Wire α]

namespace Age
lemma gap_step {n i:ℕ} (h:i+1<L n):gap n i=2*gap n (i+1):=by
   unfold gap; rw [show L n-1-i=L n-1-(i+1)+1 by omega,pow_succ]; omega
lemma oldpay {n i a b:ℕ} (he:i+1<L n)(ha:Brole a)(hb:Brole b):
    weight n b i+slackT n a (i+1) ≤ weight n a (i+1):=by
    have he1:= (weights n b i).2; have he2:= (weights n a (i+1)).2
    unfold slackT at *; rw [ite_eq_left ha] at *; rw [ite_eq_left hb,gap_step he] at he1
    unfold Brole at *
    have hp:64-a+1 ≤  (64-b)*2:=by omega
    nlinarith [Nat.mul_le_mul_right (gap n (i+1)) hp]
lemma renewal {n i a b m j:ℕ}(he:m+slackT n a i ≤ n):
    weight m b j+slackT n a i  ≤  weight n a i:=by
    have h1:=(weights n a i).2
    have h2:=(weights m b j).2
    have h3:=Nat.mul_le_mul_right (slackT n a i) (show 64-a ≤ 64 by omega)
    omega
end Age
end ExactDerandomization.Helix

end

section

namespace ExactDerandomization.Helix
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage

namespace Foil
lemma rightV (q:Peek):faceV (bitV q):=by cases h:q.ask <;> simp [faceV,bitV,h]
end Foil
end ExactDerandomization.Helix

end

section

namespace ExactDerandomization.Helix
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage
open Foil Age
noncomputable section
variable {q w h:ℕ}(r:Rock q w h)
namespace Moon

lemma craned (x:Word) (a:ℕ) (he:Print.publish (r.n x) a=true):
   a ≤  hill0 r x:=by
   change decide _=_ at he; obtain ⟨hg,hx⟩:=of_decide_eq_true he
   obtain ⟨s,hA⟩:= Print.fill (dec a) hg
   have h0:=Print.boxbound s; rw [hA,hx] at h0
   exact h0.le.trans (by unfold hill0 WaresCap; omega)

lemma scouttop {v:Crt} (x) (hp:permit r.w (r.B x) (r.n x) v):
   enc v  ≤  topo r x:=by
   obtain ⟨a,⟨m,l⟩,⟨⟨i,u,k,t⟩,b,j,h1⟩,p⟩:=v
   let N:=hill0 r x
   have he:m ≤ M r x:= hp.2.1
   have hG:l<Period m a:= hp.2.2.1
   have hl:l ≤ m:= by
       unfold Period at hG
       split at hG
       · have hx:= Relay.lb_le_inc m; change l<Relay.lb m at hG; omega
       omega
   have hz:p ≤ N:= craned r x p hp.1
   let q:Scout:=((i,u,k,t),b,j,h1)
   have HH:a ≤ N∧ m  ≤  N :=by
       have hx: a ≤ 17:=by
         obtain ⟨⟨_,hj⟩,_⟩|⟨⟨_,hj⟩,_⟩:=hp.2.2.2
         all_goals dsimp only at hj
         · unfold Bob at hj
           change _ ∨ a=12∧ _ ∨ a=14 ∨a=15 ∨a=16∧_ at hj
           grind
         grind
       unfold N hill0; omega
   have hk : i ≤ N ∧ u ≤ N ∧ k ≤ N ∧ t ≤ N∧ b ≤ N∧ j ≤ N:=by
      let L:=roof r x
      rcases hp.2.2.2 with ⟨hs,ht⟩|⟨hs,ht⟩
      · obtain ⟨h1,h2,h3,h4,h5,h6⟩:=ht
        obtain ⟨ha,hb⟩:=hs.1
        change b<5 at ha; change b≠0∨j=0 at hb
        change i ≤ u at h2; change k ≤ t at h3; change u+m ≤ roof r x at h4; change t+m ≤ roof r x at h5
        change (aspect (b,j)).sane r.w.p i k at h6
        unfold N hill0
        interval_cases b <;> simp_all [aspect,Kind.sane] <;> omega
      obtain ⟨hg,hv,hU,ht⟩:=ht
      obtain ⟨ha,hb,hc,hd⟩:=hs.1
      change i ≤ u at hv; change u+m ≤ roof r x at hU; change t=0 at hc; change k=0 at hb; unfold N hill0
      change _∨b=6 at ha
      rcases ha with ha|ha
      · change b=5∧j=0 at ha; omega
      subst b; change i=u ∧ j< r.w.p.T at ht; omega
   obtain ⟨hk,hk1,hk2,hk3,hk4,hk5⟩:=hk
   have hsB:enc q ≤  enc (hill N):=by
      refine bead_mono (bead_mono hk (bead_mono hk1 (bead_mono hk2 hk3)))
                    (bead_mono hk4 (bead_mono hk5 (show enc h1  ≤  enc true from ?_)))
      cases h1 <;> decide
   exact bead_mono HH.1 (bead_mono (bead_mono HH.2 (hl.trans HH.2)) (bead_mono hsB hz))

end Moon
end
end ExactDerandomization.Helix

end

section

namespace ExactDerandomization.Helix
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Foil Age Moon Scheme Orbit
noncomputable section
open scoped Classical
namespace Night
variable {q w h:ℕ}(r:Rock q w h)(v:Tags)

lemma topo_hi (x P a) (he:(stageC r v x P).active a):a ≤ topo r x := by
    change decide _=true at he
    obtain h|⟨ht,hq⟩:= of_decide_eq_true he
    · rw [h]; omega
    rw [← hq]; exact scouttop r x ht

lemma cap_time (x P a t) (he:t  ≤  (stageC r v x P).high a):
     t  ≤  T r v x:=he.trans (Nat.sub_le ..)
lemma Orchestra (x P a i) (h:(stageC r v x P).active a)
    (he: lb i ≤  v.e*Age.D a): i  ≤  qlim r v x:=by
   change decide _=true at h
   apply (below i).le.trans
   unfold qlim; apply Nat.pow_le_pow_right (by omega)
   exact he.trans (by rw [mul_comm v.e]; refine Nat.mul_le_mul_right _ ?_
                      exact (licensedD r (of_decide_eq_true h)).2.trans (licensedW r (of_decide_eq_true h)))

lemma town (x a b z:ℕ)(h:a ≤ x) (hf:b ≤ z):hole a b ≤ hole x z:=bead_mono h hf
lemma launch (x P a c t) (he:(stageC r v x P).active a)(hb:c ≤ billQ r v x)(hh:t ≤ (stageC r v x P).high a):
    bell a c t  ≤  (stageC r v x P).F.limit:=by
    apply le_trans (town _ _ _ _ (town _ _ _ _ (topo_hi r v x P a he) hb) (cap_time r v x P a t hh))
    change bell (topo r x) (billQ r v x) (T r v x)  ≤  fRock r v x; exact Nat.le_add_right ..
lemma localC(x P a o i t)(hq:(stageC r v x P).active a)(h:lb i  ≤  v.e*Age.D a)
     (ho:o  ≤  32)(he:t ≤ (stageC r v x P).high a):
    post a o i t  ≤  (stageC r v x P).F.limit:=by
   apply launch _ _ _ _ _ _ _ hq _ he
   unfold billQ; dsimp only
   have hp:= Orchestra r v x P a i hq h
   exact le_trans (town _ _ _ _ ho hp) (by omega)
lemma pairbill (x P i j) (h:(stageC r v x P).dual i j)(b:Bool): (stageC r v x P).pulseQ i j b  ≤
                (stageC r v x P).F.limit:=by
   change decide _=true at h
   have hp: paired r v x (i,j):= of_decide_eq_true h
   let q:=stageC r v x P; change bell _ (idx b (Scheme.inside i) j) _  ≤  _
   obtain hh : licensed r x (cell i) ∧ Scheme.inside i  ≤  tiny r v ∧ j ≤ tiny r v:=by
       have hu:=hp.2; dsimp only at hu
       unfold tiny; split at hu
       · next hx=> exact ⟨Or.inl hx,by omega,by omega⟩
       obtain ⟨he,ht,h0,h1,h2⟩:=hu; exact ⟨he,by omega,by omega⟩
   apply launch r v _ P (cell i) _ 0 (decide_eq_true hh.1) _ (Nat.zero_le _)
   have hv : idx b (Scheme.inside i) j  ≤  idx true (tiny r v) (tiny r v):=
                         bead_mono (show enc b ≤ enc true by cases b <;> decide)
                                       (bead_mono hh.2.1 hh.2.2)
   unfold billQ; dsimp only; omega
end Night
end
end ExactDerandomization.Helix

end

section

namespace ExactDerandomization.Helix
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Foil Age Moon Night
open Glass.Rod
noncomputable section

namespace Torch
variable {q w h:ℕ}(r:Rock q w h)(v:Tags)
lemma housed(x:Word){a:Candle} (h:a.1.1 ≤  16)(ha:a.2.1.1  ≤  roof r x)(hk:a.2.1.2 ≤ roof r x)
   (hu:a.2.2.1.1 ≤ r.w.ell*M r x)(hz:a.2.2.1.2  ≤ 2^(planets r x*v.e))(hh:a.2.2.2  ≤ WaresCap r x):
    enc a ≤ wax r v x:=by
   exact bead_mono (bead_mono h (show enc a.1.2 ≤ enc true from by cases b:a.1.2 <;> decide)) (bead_mono (bead_mono ha hk)
                                                  (bead_mono (bead_mono hu hz) hh))

end Torch
end
end ExactDerandomization.Helix

end

section

namespace ExactDerandomization.Helix.Was
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Foil Age Moon Scheme Orbit Night

noncomputable section
open scoped Classical
variable {q w h:ℕ}(r:Rock q w h)

lemma atm (x i j):air r x i j↔0 < r.P.S x i j:=by
    unfold air Base.Source.S; norm_num
lemma birth (x i j)(h:air r x i j): i ∈ r.P.dom x ∧ j∈r.P.dom x:= by
    have hp(b)(e:r.P.next x i b=some j):i∈r.P.dom x ∧ j∈r.P.dom x:=
              ⟨r.P.mem (r.P.steps_to e).1,r.P.mem (r.P.steps_to e).2.2.1⟩
    rcases r.P.S_pos.1 ((atm r ..).1 h) with he|he <;> exact hp _ he

lemma lower0(x b i j k)(hj:j<k)(hi:moon0 r x b i j):bright r x b i j < bright r x b i k:= by
   apply card_lt_card
   rw [Finset.ssubset_iff_subset_ne]
   refine ⟨by unfold bin0; gcongr,fun hn=>?_⟩
   have hp:j∈bin0 r x b i k:=mem_filter.2 ⟨mem_range.2 hj,hi⟩
   rw [← hn] at hp
   exact lt_irrefl _ (mem_range.1 (mem_filter.1 hp).1)
lemma equal0 (x b i j k)(hj:moon0 r x b i j)(hk:moon0 r x b i k)(he:bright r x b i j=bright r x b i k):
    j=k:=by
   rcases lt_trichotomy j k with h|h|h
   · have ht:=lower0 r x b i j k h hj; omega
   · exact h
   have ht:=lower0 r x b i k j h hk; omega

lemma passage(x i j)(he:air r x i j):bright r x true i j < 2 ∧ bright r x false j i < Kpre r:=by
    obtain ⟨ha,hb⟩:=birth r x i j he
    refine ⟨lt_of_lt_of_le (lower0 r x true i _ _ (mem_range.1 hb) he) ?_,
               lt_of_lt_of_le (lower0 r x false j _ _ (mem_range.1 ha) he) ?_⟩
    · have hh:bin0 r x true i (r.P.size x)=(r.P.dom x).filter (fun j=>0 < r.P.S x i j) := by
           ext j; simp [bin0,moon0,Base.Source.dom,atm]
      unfold bright; rw [hh]; exact r.P.out_degree x i
    have hh:bin0 r x false j (r.P.size x)=(r.P.dom x).filter (fun i=>0 < r.P.S x i j):=by
        ext i; simp [bin0,moon0,Base.Source.dom,atm]
    unfold bright; rw [hh]; exact r.P.in_degree x j

lemma fly_pair {x i z h v a b} (he:Flight r x i z a b)(hz:Flight r x i h a v):b=v∧ z=h:= by
    unfold Flight at he hz
    split at he
    · next hw=> simp only [hw,ite_true, if_true] at hz; grind
    next hn=> split at he
              · rename_i hw; simp only [hn,hw,ite_true, if_true,ite_false, if_false] at hz
                obtain ⟨_,_,hl,hR,hU⟩:=he
                obtain ⟨_,_,hp,hM,hB⟩:=hz
                have hs:=equal0 r x true a b v hl hp (by omega); subst b; exact ⟨rfl,by omega⟩
              next hm=>
                simp only [hn,hm,ite_false, if_false] at hz
                let M:=r.w.p.M; have hk : 0<M:=by have hh:=r.w.p.mOK; unfold M; omega
                dsimp only [radix] at *
                by_cases he0:i-3 < r.w.p.M
                · simp only [ite_eq_left he0] at *; grind
                simp only [ite_eq_right he0] at *
                obtain ⟨_,_,hA,hB,hE⟩:=he; obtain ⟨_,_,hs,hV,hU⟩:=hz
                unfold M at hk
                constructor <;> nlinarith
lemma fly_one {x i z u v b} (he:Flight r x i z u b)(hz:Flight r x i z v b):u=v:=by
    unfold Flight at he hz; let M:=r.w.p.M
    have hk :0<M:=by have hh:=r.w.p.mOK; unfold M;omega
    split at he
    · next hw=> simp only [hw,ite_true, if_true] at hz; grind
    next hn=> split at he
              · rename_i hw; simp only [hn,hw,ite_true, if_true,ite_false, if_false] at hz
                obtain ⟨_,_,hl,hR,hU⟩:=he; obtain ⟨_,_,hp,hM,hB⟩:=hz
                exact equal0 r x false b u v hl hp (by omega)
              next hm=>
                simp only [hn,hm,ite_false, if_false] at hz
                dsimp only [radix] at *
                by_cases he0:i-3 < r.w.p.M
                · simp only [ite_eq_left he0] at *
                  obtain ⟨_,_,_,hB⟩:=he; obtain ⟨_,_,_,hU⟩:=hz
                  unfold M at hk; nlinarith
                simp only [ite_eq_right he0] at *; grind

end
end ExactDerandomization.Helix.Was

end

section

namespace ExactDerandomization.Helix.Was
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Foil Age Moon Scheme Orbit Night Dome
noncomputable section
open scoped Classical
variable {q w h:ℕ}(r:Rock q w h)(v:Tags)

lemma travel(x i z s a b): stopped r x i z s a=some b ↔ map0 r x i z s a b := by
   let f(j):=lastP r x (walkq i z s a) j
   let n:=unitN r x (walkq i z s a)
   have he(j):f j=true↔ map0 r x i z s a j:=by simp [lastP,f]
   have ht(j)(h:n=j+1): f j=true:= (Prime.uniquely h).2
   have hs (h:n=0) : ∀ j < r.n x+1,f j=false:=Prime.unique_small.1 h
   unfold stopped; change (if n=0 then none else some (n-1))=_↔ _
   cases e:n with
   | zero=>
     simp only [ite_true, if_true,reduceCtorEq,false_iff]
     intro h
     have hg : b < r.n x+1:=by cases s <;> unfold map0 at h <;> unfold Flight at h <;> simp at h <;> omega
     have hh := hs e b hg
     simp [(he b).2 h] at hh
   | succ j=>
     have ha := (he j).1 (ht j e)
     simp only [Nat.succ_ne_zero,ite_false, if_false,Nat.add_sub_cancel,Option.some.injEq]
     refine ⟨fun ht=>ht ▸ ha,fun hv=>?_⟩
     cases s
     · exact fly_one r ha hv
     exact (fly_pair r ha hv).1

lemma decideWay (x i z b a w):
   wrapP r x (packB b i z,0,glove w a)=AtM (stopped r x i z b a) w a:=by
    unfold wrapP stopped; simp only [packB,bellV,idx,glove,dec_round,Dome.AtM]
    split<;> rfl

theorem motion (x:Word)(P:Cog)(Lt:6  ≤  v.slope)
    (hp:∀ b i j a m,Lot.Mane (stageC r v x P).l v.slope ⟨1,0⟩ 1 (packB b i j)
                      (basic r) a m →Lot.Mane (stageC r v x P).l v.slope ⟨1,0⟩ 1 (packB b i j) P a m)
    (i:ℕ):
    (stageC r v x P).Streams (atom i) (stopped r x i):=by
   let u:=stageC r v x P
   have he:=dawn r v x P 0 (Or.inl rfl) (by omega)
   have hC (a:ℕ)(h:a∈u.P)(b:Rod.Pane)(hh:u.r.proper b)(t:ℕ)(ht:t ≤ 1):
                         u.l.state v.slope ⟨1,0⟩ (t,glove b a) := by
      refine ⟨he.shape.account _ h b hh,?_⟩
      unfold span; dsimp only; have hm:lb t  ≤ 1:= lb_mono (y:=1) ht
      nlinarith
   have htop (z b a c)(h:stopped r x i z b a=some c):c∈ u.P:=by
      have he:=(travel r ..).1 h
      apply mem_range.2; cases b <;> simp only [map0,Flight,Bool.false_eq_true,ite_false, if_false,ite_true, if_true] at he
      · exact Nat.lt_succ_of_le he.1
      exact Nat.lt_succ_of_le he.2.1
   constructor
   · intro z hz a ha b w hw
     have ht:= decideWay r x i z b a w
     have hm : u.l.state v.slope ⟨1,0⟩ (AtM (stopped r x i z b a) w a) := by
        cases he:stopped r x i z b a
        · exact hC a ha w hw 0 (by omega)
        · next e=> exact hC e (htop z b a _ he) w hw 1 le_rfl
     have he0 : u.pulseQ (atom i) z b=packB b i z:=by
            unfold Dome.pulseQ; simp [u,stageC,Dome.s,Scheme.before,schedule,Orbit.location,
                                                packB,cell,Scheme.inside,atom,hole]
     change u.talk (u.pulseQ (atom i) z b) _ _
     rw [he0]
     have hi: Lot.Mane u.l v.slope ⟨1,0⟩ 1 (packB b i z) P (0,glove w a) _ :=
         hp b i z _ _ (Lot.Mane.edit ht (hC _ ha w hw _ (by omega)) hm)
     have hc := Night.pairbill r v x P (atom i) z hz b
     change u.pulseQ (atom i) z b ≤ u.F.limit at hc; rw [he0] at hc
     exact he.hired _ _ hc (by omega) (by change v.slope ≤ v.slope; exact le_rfl) hi
   · intro z _ a _ b w he
     refine ⟨htop _ _ _ _ he,?_⟩
     rw [travel]; rw [travel] at he; cases b <;> exact he
   intro i0 _ z hz j hj a b he hv
   rw [travel] at he hv; exact (fly_pair r he hv).2
end
end ExactDerandomization.Helix.Was

end

section

namespace ExactDerandomization.Helix.Mold
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Foil Age Moon Night
open Scheme Orbit Rod Torch
noncomputable section

variable {α} [Wire α]

variable {q w h:ℕ}(r:Rock q w h)(v:Tags)

variable (s:Stash) {l:Lot}
lemma seated {c b q d a y}(h:Lot.Mane l c b d q (codeRank r v s (who q)) a y){m:ℕ}(he:who q ≤ m):
    Lot.Mane l c b d q (visitMain r v s m) a y:=by
   induction m with
   | zero=> rw [Nat.eq_zero_of_le_zero he] at h; exact h
   | succ m ih=>
     by_cases hf:who q=m+1
     · rw [hf] at h
       exact .yes (show decide (who q=m+1)=true from decide_eq_true hf) h
     exact .no (show decide (who q=m+1)=false by simp [hf]) (ih (by omega))

lemma sizeR {i:Crt} (x) (ht: licensed r x (unitV i)):i.1 ≤ 17:=by
   rcases ht with h|⟨he,hx⟩
   · exact (Age.cpos i h).elim
   rw [show (dec (unitV i):Crt)=i from Wire.eq _] at he
   obtain ⟨⟨_,hm⟩,_⟩|⟨⟨_,hm⟩,_⟩:=he.2.2.2
   · unfold Bob at hm; grind
   grind

end
end ExactDerandomization.Helix.Mold

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorMachine
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
The finite estimator program and its instruction-level resource contracts.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.SiteX
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
noncomputable section

variable {q w h:ℕ}

namespace Line

variable (u:Line (q:=q) (w:=w) (h:=h))

namespace Chart
variable {u:Line (q:=q) (w:=w) (h:=h)}(h0:u.Chart)
include h0
lemma sc : u.plotM.SetUp:=by obtain ⟨p,h⟩:=h0.ok; exact u.m.lineup h
lemma e0 : u.D.Suite 0:= h0.draft (Or.inl rfl)

omit h0 in
lemma courseV {p:Peek}{s a j:ℕ} (x:Pool u.n):u.D.active (u.vecL p s a j x)↔
    s ≤ u.limitM ∧ j<Age.Period s a∧vecUnit u.w0 a s (bitV p)∧p.ready u.plotM s:=by
   unfold vecL; rw [(cred (u := u))]; unfold permit
   have he:¬rowUnit u.w0 a s (bitV p):= fun hv=> solely hv.1 (rightV p)
   have hp : testV u.w0 s u.B (roof u.r u.x) (bitV p) ↔ p.ready u.plotM s:=by
        unfold testV; rw [recovered]; cases p with | mk i u k => cases k <;> rfl
   simp only [Age.g,Age.styx,Age.env,u.poss,hp,he,false_and,true_and,false_or]

omit h0 in
lemma walls {a q}(he:u.D.active a)(hp:unitK q=a): who q ≤ 17:=by
   unfold who; rw [hp]; split
   · omega
   next ht=>
     obtain ⟨hs,hv⟩:= (((auth (u := u)) a).1 he).resolve_left ht
     apply Mold.sizeR _ u.x
     rw [Mold.unitV,show enc (uphold a)=a from hv]
     exact Or.inr ⟨hs,hv⟩
omit h0 in
lemma assigned {a q b c v i j}(he:u.D.active a)(hp:unitK q=a)
     (hx:Lot.Mane u.D.l c v b q (codeRank u.r u.v u.s (who q)) i j):Lot.Mane u.D.l c v b q u.prog i j:=
        seated u.r u.v u.s hx ((walls (u := u)) he hp)

end Chart
end Line
end
end ExactDerandomization.SiteX

end

section

namespace ExactDerandomization.SiteX
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX
noncomputable section
open scoped Classical
variable {q w h:ℕ}
namespace Line
variable (u:Line (q:=q) (w:=w) (h:=h))
lemma Launch {a}(he:u.D.active a) (i o t:ℕ)(hv:u.smallQ a i)(ho:o ≤ 32)(ht:t ≤ u.D.high a):
      post a o i t ≤  u.D.F.limit:= Night.localC _ _ _ _ _ _ _ _ he hv ho ht
namespace CageQ
variable (p:CageQ)

namespace Front
variable {u:Line (q:=q) (w:=w) (h:=h)}{p:CageQ}(he:Front u p)
include he
lemma awake {i} (hi:u.smallQ p.visN i):u.smallQ p.dataN i:=by
      unfold smallQ ConeX.wideQ at *; change _ ≤ u.eye.e*u.D.D p.visN at hi
      change _ ≤ u.eye.e*u.D.D p.dataN; rwa [he.grain]
lemma back0 {i} (hi:u.smallQ p.dataN i):u.smallQ p.visN i:=by
      unfold smallQ ConeX.wideQ at *; change _ ≤ u.eye.e*u.D.D p.dataN at hi
      change _ ≤ u.eye.e*u.D.D p.visN; rwa [← he.grain]

lemma point0(h0:u.Chart) (i:ℕ)(hp:u.smallQ p.visN i): u.eye.BaseX u.torch.p p.visN i:=by
    have hx:= h0.rent he.path
    have ht:u.eye.ear u.torch.p p.visN i=post p.dataN p.tagop i 0:=he.ear0 i
    refine ⟨he.baseC,⟨he.path,hx.well.1,hx.well.2,topo_hi _ _ _ _ _ he.path⟩,hp,?_,?_ ,?_ ,?_,he.tip⟩
    · exact highflex u.r u.x p.visN (of_decide_eq_true he.path)
    · rw [ht]; exact he.aloud i hp
    · rw [ht,bellT]
    unfold ConeX.less; rw [ht,bellU]; exact he.price

end Front

end CageQ

namespace Chart
variable {u:Line (q:=q) (w:=w) (h:=h)}(h0:u.Chart)
include h0
lemma bootsBasic (i:ℕ):u.D.Streams (Was.atom i) (Was.stopped u.r u.x i):=by
   apply Was.motion _ _ _ _ h0.above6
   intro b i j a m hp
   have hl:unitK (Was.packB b i j)=0:=bellU ..
   refine (Line.Chart.assigned (u := u)) h0.e0.stage hl ?_
   unfold who; rw [ite_eq_left hl]
   exact hp

omit h0 in
lemma voteRoot {i j} (hi:i  ≤  u.v.bonus)(hj:j  ≤  u.v.bonus):u.D.dual (Was.atom i) j:=by
     apply decide_eq_true
     unfold paired
     simp only [cell,Scheme.inside,Was.atom,hole,dec_round,ite_true, if_true]; exact ⟨True.intro,hi,hj⟩
lemma basic0 {i j x y:ℕ}(hm:Was.Flight u.r u.x i j x y)(hi:i ≤  u.v.bonus)(hj:j ≤ u.v.bonus):
     u.D.curve (Was.atom i) j true x=some y:=by
   have ht: u.n=u.D.peak:=rfl
   rw [(h0.bootsBasic i).lines ((voteRoot (u := u)) hi hj) (show x∈ u.D.P from mem_range.2
                                                            (Nat.lt_succ_of_le hm.1))]
   exact (Was.travel u.r ..).2 hm

end Chart
end Line
end
end ExactDerandomization.SiteX

end

section

namespace ExactDerandomization.SiteX
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf
noncomputable section

/- Scalar prices determined before unfolding predecessor calls. -/
namespace MintV
lemma fluc (p:MintV){d:ℕ}(h:p.fine)(hp:1  ≤  d):16  ≤  p.roofX d:=by
    have he: 4 ≤ p.sealR*d:=by have:=h.1; nlinarith
    calc
      (16:ℝ)  ≤  2^(4:ℕ):=by norm_num
      _  ≤  _ := pow_le_pow_right₀ (by norm_num) he
end MintV
open MintV
variable {q w h:ℕ}

namespace Line
variable (u:Line (q:=q) (w:=w) (h:=h))

namespace Fabric
variable {u:Line (q:=q) (w:=w) (h:=h)}
variable (v:Fabric u)
namespace Good
variable {v:Fabric u}(e:u.Chart)(hu:v.Good)
include e hu
lemma encs {i:ℕ}(hx:i∈ v.world.S):i< u.n:= mem_range.1 (e.sc.ids _ hu.2.1 hx)
lemma n0 {i:ℕ}(hx:i∈ v.S0):i∈u.D.P:= mem_range.2 ((encs e hu (mem_filter.1 hx).1).trans (by change u.n < u.n+1; omega))
lemma n1 {i:ℕ}(hx:i∈ v.S1):i∈u.D.P:= mem_range.2 ((encs e hu (mem_filter.1 hx).1).trans (by change u.n < u.n+1; omega))
end Good

end Fabric
end Line
end
end ExactDerandomization.SiteX

end

section

namespace ExactDerandomization.SiteX.Line
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At MintV CageQ
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}

namespace Producer
variable (p:Producer)

namespace Quote
variable {p:Producer}{c M o k}(h0:Quote p u c M o k)
include h0
lemma orbit {i x:ℕ}(hi:i < c.m)(hr:x∈u.D.P):
     u.eye.Flora u.torch.p c.visN i x (p.coversF x i) := by
    have ht:= (h0.trace x hr).road i (h0.coil.awake (h0.coil.size0 _ hi))
    unfold coversF; by_cases hz:p.awake x i
    · rw [ite_eq_left hz]; rwa [ite_eq_right hz] at ht
    rw [ite_eq_right hz]; rwa [ite_eq_left (show p.tag x i=0 from by simpa only [Producer.awake,ne_eq,not_not] using hz)] at ht
lemma lacks {x i}(he:x∈u.D.P)(hi:p.awake x i):i < c.m:=lt_of_not_ge fun e=>hi ((h0.trace _ he).maxm i e)
end Quote
namespace Certified
variable {p:Producer}{c M S N o k}(h0:p.Certified u c M S N o k)
include h0
lemma supply (x y:ℕ)(he:x∈u.D.P):
   ∑ i∈ range c.m,(if p.locate x i=y then p.scoreF M x i else 0)=M x y:=by
    by_cases hp:M x y=0
    · rw [hp]
      apply sum_eq_zero; intro i hi; unfold scoreF
      unfold Producer.awake; grind
    obtain ⟨i,h,hx⟩:= h0.light.defend x y hp
    rw [sum_eq_single i]
    · unfold scoreF; rw [ite_eq_left hx,ite_eq_left h,hx]
    · intro j hj hz
      by_cases hg:p.locate x j=y
      · rw [ite_eq_left hg]; apply ite_eq_right; intro hh
        exact hz (h0.light.fair x j i hh h (hg.trans hx.symm))
      rw [ite_eq_right hg]
    intro hi; exact False.elim (hi (mem_range.2 (h0.suit.lacks he h)))
end Certified
end Producer

end
end ExactDerandomization.SiteX.Line

end

section

namespace ExactDerandomization.SiteX
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Plaza _root_.OAI.ExactDerandomization.Sub
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At MintV Line Line.Fabric
noncomputable section

namespace Line
namespace Fabric
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
open Label
variable (v:Fabric u)

lemma ageEnd (a)(ha:¬ Brole a):u.D.D (v.c a 0)=1:=by
    unfold c rowL; change Age.D _=_
    rw [Line.rolff,slackT,ite_eq_right ha]

end Fabric
end Line
end
end ExactDerandomization.SiteX

end

section

namespace ExactDerandomization.SiteX
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass Plaza _root_.OAI.ExactDerandomization.Sub
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At MintV Line Line.Fabric Producer
open Fret.Seats Reed
noncomputable section

namespace Studio

lemma arr {i x y q c d l b M n t} (h:l.Mane c b d (postcard (stacc q i) t) (M n) x y) {j:ℕ}(ht:n ≤ j):
     Lot.Mane l c b d (post q n i t) (arrange M j) x y:=by
    have hf: Lot.Mane l c b d (post q n i t) (erode (M n)) x y:=by
        apply Cog.renameR _ h; simp [collapse,post]
    induction j with
    | zero=>have he:n=0:=by omega
            subst n; exact hf
    | succ j ih=>
      by_cases he:n=j+1
      · subst n
        exact .yes (show decide (opt _=j+1)=true by rw [optionX]; simp) hf
      exact .no (show decide (opt _=j+1)=false by rw [optionX]; simp [he]) (ih (by omega))

variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
lemma stationed {p:Cog}{a:ℕ} (_:u.Chart)(he:u.D.active a)(hr:a≠0)
    (hh:∃ _:(uphold a).1≠0, ∀ i,(i=2∨i=4∨i=10∨i=11∨i=15)→(uphold a).1≠i)
    (hx:u.s.scripted (uphold a).1=p):Parcel u a p:=by
   intro v b c0 x y ht hq
   apply (Line.Chart.assigned (u := u)) he ht
   unfold who; rw [ht,ite_eq_right hr]
   obtain ⟨hI,hY⟩:=hh
   unfold codeRank; rw [ite_eq_right hI,ite_eq_right (fun e=>hY _ e rfl),hx]
   exact hq

lemma echoTicket {a x i j c o m:ℕ}{f:ℕ → Cog}(h: u.D.Suite a)
   (hr:o ≤ m)(hs:o ≤ 32)(ht:u.smallQ a i)(hh:2 ≤ c)(he:c ≤ u.v.slope)(hv:rite (stk u a x i) c (f o) j)
   (hz:Parcel u a (arrange f m)):
    u.D.swears (post a o i 0) x j:= by
   intro b hb
   apply h.hired _ 0 (u.Launch h.stage i o 0 ht hs (Nat.zero_le _)) (by omega:1 ≤  c)
             (show c  ≤  u.D.slope from he)
   apply hz _ _ c _ _ (bellU ..)
   exact arr (hv (Dome.glove b x) ⟨_,hb,rfl⟩) hr

lemma scoreTicket {a x i j c o m H:ℕ}{f:ℕ → Cog}(h: u.D.Suite a)(hr:o ≤ m)(hs:o ≤ 32)(ht:u.smallQ a i)
   (hh:2 ≤ c)(he:c ≤ u.v.slope)(hx:H ≤ u.D.high a)
   {V:ℝ}(hp: band (stk u a x i) c H j (f o) V)(hz:Parcel u a (arrange f m)):
    u.D.Voice a x (hole o i) H (j*u.D.D a) V:=by
   obtain ⟨w,hp⟩:=hp
   refine ⟨w,(hp _ (hm (stk u a x i))).1,?_⟩
   intro t hk b he'
   apply h.hired _ t (u.Launch h.stage i o t ht hs (hk.trans hx)) (by omega:1 ≤  c)
             (show c  ≤  u.D.slope from he)
   apply hz _ _ c _ _ (bellU ..)
   exact arr ((hp _ ⟨b,he',rfl⟩).2.digits t hk) hr

lemma positioned {a x}(h:u.D.Suite a)(he:x∈u.D.P)(i j):
   stable (Reed.film (dockA u a x) i j) (Reed.campk (Mold.knob u.r u.v)):=by
   apply spread
   apply Mold.knows u.r u.v u.x u.prog a x (by classical exact of_decide_eq_true h.stage) he
       (show 2  ≤  u.v.slope from h.shape.price)

lemma soonerC {a b H c}(he:u.D.Suite b)(hp:u.D.W a+u.D.D b  ≤ u.D.W b)
    (hh:c ≤  u.v.slope)(hz:H ≤ u.D.high b): H+c*u.D.D b  ≤  u.D.high a:=by
    apply le_trans _ (he.descend hp).2
    exact Nat.add_le_add hz (Nat.mul_le_mul_right _ hh)
end Studio

end
end ExactDerandomization.SiteX

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_IterationSchedule
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Finite iteration schedules and the decomposition of estimator increments.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Rain
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At SiteX SiteX.MintV
noncomputable section

/- Enumerate the increments by a pool in which each piece of a telescope,
variant of the walk, and multiplicand port have one reserved index. -/
namespace Fog
lemma from0 (s:Stair)b r m v i:
    (number0 s b r m v i).ray s.key.a=r := by
     refine Prod.ext ?_ rfl
     unfold ray k number0 cell0; dsimp only; split <;> simp_all ; omega

lemma just (s:Stair)(p:Ray)(m:ℕ):s.layers p.1 m =
     Est.Stair.layers ⟨s.M,0,⟨s.key.a,0,0⟩,s.lam⟩ p.1 m := by
     cases m <;> rfl
lemma hews {s:Stair} {w:Wares}(hp:s.lam=w.ell) (b:Bool) {p:Ray}{forest:Finset Ray}(he:p∈forest)
      {i m:ℕ}(hm:m∈s.layers p.1 i)(a:Bool) {j:ℕ}(hj:j<Print.rad^(s.lam*s.slack m)):
   (number0 s b p m a j).habitat w s.key.a s.M i forest ∧ (number0 s b p m a j).slackM s.M=m:=by
   let q:= number0 s b p m a j
   have h:s.gap i ≤ s.slack m ∧ s.cut p.1 ≤ s.slack m ∧m+1 < s.M := s.cheap (mem_Ico.1 hm).2
   have hd:q.slackM s.M=m:=by unfold q number0 slackM Stair.slack; have hh:= h.2.2; dsimp [sig,cell0]; omega
   refine ⟨?_,hd⟩
   let a0:=s.key.a
   let n:Stair:=⟨s.M,0,⟨a0,0,0⟩,w.ell⟩
   have hZ := just s p i
   rw [hp] at hZ hj
   have hh:q.ray a0=p:=from0 ..
   have hf:q.k a0=p.1:=congrArg Prod.fst hh
   change q.ray a0∈forest ∧ q.slackM s.M∈n.layers (q.k a0) i∧ n.slack (q.slackM s.M)=q.sig∧
         q.cell0.1=(if a0≤ q.k a0 then _ else _)∧ q.event<_
   refine ⟨hh.symm ▸ he,?_,?_,?_,hj⟩
   · rw [hf,hd]; exact hZ ▸ hm
   · rw [hd]; rfl
   change q.cell0.1=(if a0 ≤ q.k a0 then (true,q.k a0-a0) else (false,a0-q.k a0)); rw [hf]; rfl

lemma totally {s:Stair}{w:Wares}(_:s.lam=w.ell){i:ℕ}{forest:Finset Ray}
   {q:Fog}(h:q.habitat w s.key.a s.M i forest):
   let p:=q.ray s.key.a
   p∈forest ∧ q.slackM s.M∈s.layers p.1 i ∧
          number0 s q.first0 p (q.slackM s.M) q.2.1 q.event=q :=by
    dsimp only; refine ⟨h.1,?_,?_⟩
    · rw [just s (q.ray s.key.a) i]; exact h.2.1
    obtain ⟨hj,hk,hC⟩:=h.2.2
    dsimp only [number0]; change q.cell0.1=(if s.key.a ≤ q.k s.key.a then (true,q.k s.key.a-s.key.a) else (false,s.key.a-q.k s.key.a)) at hk; rw [← hk,show s.slack _=q.sig from hj]

lemma far0 {s:Stair} {w:Wares}(hp:s.lam=w.ell){i:ℕ}(hi:i < s.L){forest:Finset Ray}{q:Fog}
      (h:q.habitat w s.key.a s.M i forest):
    q.cell0.1.2 ≤  2*s.gap i ∧ s.gap i ≤ q.sig∧ q.sig< 2*s.gap i:=by
   let r:=q.ray s.key.a; let m:=q.slackM s.M
   have hm:m∈s.layers r.1 i:= (totally hp h).2.1
   have hr :s.slack m=q.sig:=h.2.2.1
   have h0:=s.full hm hi
   have he :distn s.key.a r.1+1 ≤ s.slack m:= (s.cheap (mem_Ico.1 hm).2).2.1
   have hu:q.cell0.1.2  ≤  distn s.key.a r.1:= by
      rw [show q.cell0.1=(if s.key.a ≤ r.1 then (true,r.1-s.key.a)else(false,s.key.a-r.1)) from h.2.2.2.1]
      unfold distn; split <;> dsimp only <;> omega
   omega
end Fog
namespace Seed
lemma old_inj {b c i j}: Seed.old b i=Seed.old c j ↔ b=c∧i=j:=by
    cases b <;> cases c <;> simp [Seed.old]
lemma along_inj {q f i j a b}: along q i j=along f a b ↔ q=f∧i=a∧j=b:=by simp [along]; tauto
lemma old_not (p i j q v):old p i ≠ along q j v:=by cases p <;> simp [old,along]
end Seed

namespace Pass
variable (v:Wares)
lemma small {p d i j:ℕ}(h:p ≤ i*d)(he:i ≤ j):p ≤ j*d:=le_trans h (Nat.mul_le_mul_right d he)
lemma pair {α β} [Wire α] [Wire β] {p:α}{q:β}{c d:ℕ}(h:1 ≤ d)(hc:2 ≤ c)
    (hp:sized p c d)(hq:sized q c d):sized (p,q) (4*c) d:=by
   have he:lb (enc (p,q)) ≤ 2*lb (enc p)+lb (enc q)+2:=measure_pair ..
   unfold sized at *; nlinarith
lemma little (p d:ℕ)(h:1 ≤ d):sized p (p+1) d:=by
    change lb p ≤ _; have := lb_le_inc p; nlinarith
lemma left {α} [Wire α] (p:α)(k d:ℕ)(h:sized p k d) (c:ℕ)(hp:k ≤ c):sized p c d:=small h hp
lemma boo (p:Bool)(k d:ℕ)(he:1 ≤  k)(hp:1 ≤ d):sized p k d:=by
    unfold sized
    have h: lb (enc p)=1:=by cases p<;> rfl
    rw [h]; nlinarith
lemma lengthC {s:Stair} {i:ℕ}(hp:s.lam=v.ell)(hi:i < s.L){forest:Finset Ray}
   (h:∀ q∈forest,q.2 ≤ v.p.M^2+2*v.p.M+2){q:Fog}(hq:q.habitat v s.key.a s.M i forest) {p r:ℕ}
   (he:p ≤ v.p.K)(ht:r ≤ v.p.K):sized (Seed.along q p r) (reserve v) (s.gap i):=by
   let c:=passport v; let d:=s.gap i
   have hc:c≥50:=by unfold c passport; omega
   have hd:d ≥ 1:=gapD_pos ..
   have hz:q.cell0.2.1 ≤ v.p.M^2+2*v.p.M+2:=h (q.ray s.key.a) hq.1
   obtain ⟨hm,hL,hs⟩:= Fog.far0 hp hi hq
   have hK : lb (enc q.event)  ≤  c*d:=by
       have hr:q.event< Print.rad^ (v.ell*q.sig):=hq.2.2.2.2
       have hh:Print.rad ≤ 2^lb Print.rad:= (below _).le
       have hv:q.event<2^(c*d):= hr.trans_le (le_trans (Nat.pow_le_pow_left hh _) (by
           rw [←pow_mul]; apply Nat.pow_le_pow_right (by omega)
           let L:= lb Print.rad
           have he: 2*v.ell*L ≤  c:=by unfold L; unfold c passport; omega
           change q.sig < 2*d at hs
           change L*(v.ell*_) ≤ _
           nlinarith [Nat.mul_le_mul_left (L*v.ell) hs.le,Nat.mul_le_mul_right d he]))
       exact modest hv (by nlinarith)
   have hC(x:ℕ)(hi:x+1 ≤ c):sized x c d:= left x _ d (little x d hd) c hi
   have hl(x:ℕ)(hi:x ≤ 2*d):sized x c d:=by change lb x  ≤  _; have := lb_le_inc x; nlinarith
   have hA:sized q.cell0.1 (4*c) d:=pair hd (by omega) (boo _ _ _ (by omega) hd) (hl _ hm)
   have hB:sized q.cell0.2 (4*c) d:=pair hd (by omega)
                 (hC q.cell0.2.1 (by unfold c passport; omega)) (hl q.sig hs.le)
   have hv:sized q.cell0 (4*(4*c)) d:= pair hd (by omega) hA hB
   have hw:sized q.1 (4*(4*(4*c))) d:=pair hd (by omega) (boo _ _ _ (by omega) hd) hv
   have hq1:sized q (4*(4*(4*(4*c)))) d:=pair hd (by omega) hw (pair hd (by omega)
          (boo _ _ _ (by omega) hd) (left _ c d hK _ (by omega)))
   have hi:sized (2,p,r) (4*(4*c)) d:= by
       refine pair hd (by omega) (left (2:ℕ) c d (hC 2 (by omega)) (4*c) (by omega)) (pair hd (by omega) (hC _ ?_) (hC _ ?_))
       all_goals unfold c passport; omega
   exact left (Seed.along q p r) _ d (pair hd (by omega) (left _ _ d hi _ (by omega)) hq1)
                       _ (by unfold reserve; change _  ≤  _ * c; omega)
end Pass
end
end ExactDerandomization.Rain

end

section

namespace ExactDerandomization.Rain
open Counter Relay Rill Fret Chime Finset Grain Net Hie Est Analysis Stage Glass
open Helix Helix.Foil Helix.Age Helix.Moon Helix.Night Helix.Mold Helix.Orbit Scheme
open Dome Cone ConeX Buf At SiteX SiteX.MintV Fog Env
noncomputable section
open scoped Classical

variable {n:ℕ} [Fact n.Prime]
/- Iteration radii by slack chart. -/
namespace Census
variable (s:Stair)
lemma pat (p:Finset Ray)(i:ℕ)(x:Arc): x∈tracks s p i ↔
    x.1∈p∧ x.2.1∈s.layers x.1.1 i∧ x.2.2.2< Print.rad^h s x.2.1:=by
   unfold tracks calendar
   rcases x with ⟨a,b,c,d⟩; cases c <;> simp [and_assoc,and_left_comm,and_comm]
lemma grange {w:Wares}(ht:s.lam=w.ell)(b:Bool){x:Arc}{p i}(h:x∈tracks s p i):
   (drops s b x).habitat w s.key.a s.M i p∧ (drops s b x).ray s.key.a=x.1 ∧
                                    (drops s b x).slackM s.M=x.2.1:=by
    obtain ⟨hl,hA,hQ⟩:= (pat s p i x).mp h
    obtain ⟨hz,hf⟩:=hews ht b hl hA x.2.2.1 hQ
    exact ⟨hz,from0 ..,hf⟩

lemma disjoint0 {w:Wares}(ht:s.lam=w.ell) (b p i):Set.InjOn (drops s b) ↑(tracks s p i):= by
    intro x hx y hy he
    have h1:=grange s ht b hx; have h2:=grange s ht b hy
    have ha:x.1=y.1:= h1.2.1.symm.trans ((congrArg (fun x=> ray x s.key.a) he).trans h2.2.1)
    have hb:x.2.1=y.2.1:= h1.2.2.symm.trans ((congrArg (fun x=> slackM x s.M) he).trans h2.2.2)
    have hc:x.2.2=y.2.2:=congrArg (fun q:Fog=>q.2) he
    exact Prod.ext ha (Prod.ext hb hc)
lemma total (p:Finset Ray) (i:ℕ) (f:Arc→ℝ):
    ∑ x∈tracks s p i,f x=
      ∑ x∈p,∑ m∈s.layers x.1 i,∑ j∈range (Print.rad^(h s m)),∑ b:Bool,f (x,m,b,j):=by
   unfold tracks
   rw [sum_biUnion]
   · apply sum_congr rfl; intro x hx
     rw [sum_product]; simp only [sum_singleton]
     rw [sum_biUnion]
     · apply sum_congr rfl; intro m hm; rw [sum_product]
       simp only [sum_singleton]; unfold calendar; rw [sum_product,sum_comm]
     intro i hi j hj ht; apply Finset.disjoint_left.2
     intro a ha hc; simp only [mem_product,mem_singleton] at ha hc; grind
   intro i hi j hj ht; apply Finset.disjoint_left.2
   intro a ha hc; simp only [mem_product,mem_singleton] at ha hc; grind

theorem humid (f:Flame n)(d:Axis)(i:ℕ)(u:Pool n)(x y:ℕ) :
    f.portion s d i u x y=(∑ j∈tracks s f.rays i,wind s f d u x y j)+
                                           if i=0 then f.base x y else 0 :=by
   rw [total]
   unfold Flame.portion
   apply congrArg (fun (p:ℝ)=>p+_)
   apply sum_congr rfl; intro j hj; unfold Est.Line.waveR
   apply sum_congr rfl; intro m hm
   unfold Est.Line.pick Axis.fw Env.sampling
   rw [← Print.touring]
   apply sum_congr rfl; intro p hp
   simp only [Fintype.sum_bool]
   unfold wind
   let v:= Print.queue (h s m) p
   dsimp only
   unfold Est.Line.shake h
   split
   · next hx=> simp only [ite_true, if_true,Bool.false_eq_true,ite_false, if_false] <;> ring
   next hc=>ring
end Census

end
end ExactDerandomization.Rain

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_EstimatorParameters
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Choice of simultaneous resource and error parameters for the estimator.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Terrain
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon
open SiteX SiteX.Line
open Rain

noncomputable section
open scoped Classical
variable {q w h:ℕ} {r:Rock q w h}

namespace Bank
/- Monetary knobs separated from the syntactic program.
Overspending c for canonical tapes scheduled LAST. Width e is
small label sizing, independent of c. -/

namespace Green
variable {p:MintV} (h0:Green r p)
include h0
lemma tested : p.fine:=by
   unfold MintV.fine; have hh:=h0.honest; omega
lemma ray_size{d i:ℕ}(he:1 ≤ d)(hp:i<p.rangeN d):lb i ≤ p.vol*d:=
   modest hp (Nat.mul_pos (by have :=h0.rooms;omega) he)
end Green

end Bank
open Bank
namespace Stone
variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
variable (v:Fabric u)

lemma zeroR(a i): 1+u.D.D (v.c a i)  ≤  u.D.W (v.c a i):= by
    have he:=(W v a i); have hp:=(D v a i); have hh:=weights v.m a i; have hq:=pace v.m a i
    omega

namespace Rector
variable {v:Fabric u}{p:MintV}(h0:Rector v p)
include h0
lemma wide0 (a i:ℕ):u.smallQ (v.c a i) 0:=by
   change lb 0  ≤  u.eye.e * u.D.D (v.c a i)
   rw [lb_zero]; have hx : 1 ≤ u.D.D (v.c a i):=by rw [D]; exact (pace ..).1
   have hf : 1 ≤ u.eye.e:=by have h:=h0.book.cost0; change _ ≤ u.eye.e at h; unfold Bank.hx hu hi at h; omega
   nlinarith
lemma endUnits (a:ℕ) (hj:a=14∨a=15∨(a=12 ∧ delta0 (bitR v.t))∨(a=16∧redV (bitR v.t))):
        u.D.Suite (v.c a 0):=by
   apply Fabric.Good.booked h0.chart h0.good
   · rw [Age.Period,ite_eq_right (by unfold Brole; omega)]; omega
   exact ⟨rightR _,Or.inr (by grind)⟩

variable (hc:v.activeR)
lemma frontI (hc:v.activeR) (i)(he:i < Age.L v.m): (v.α p i).Front u := by
   apply h0.provision (by decide) (by decide) (h0.midUnits hc 1 i (Or.inl ⟨by decide,by decide,he⟩))
                                      (h0.midUnits hc 2 i (Or.inl ⟨by decide,by decide,he⟩))
   intro j hj; rw [D]; exact h0.book.saving.ray_size (gap_pos _ i) hj
end Rector
end Stone
end
end ExactDerandomization.Terrain

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_QueryCombinators
attribute [-instance] _root_.OAI.ExactDerandomization.Base.Source.decLegal _root_.OAI.ExactDerandomization.Grain.Rock.primed
attribute [-simp] _root_.OAI.ExactDerandomization.Helix.Age.DI _root_.OAI.ExactDerandomization.Helix.Age.WI _root_.OAI.ExactDerandomization.Terrain.Stone.D
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Finite query combinators and transparent Bernoulli operations.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Arena
open Counter Relay Rill Glass Fret Mint Swirl Finset Chime Scheme Glass.Rod
open Fret.Seats Chime.Dome

/-! Small combinators on Dome requests. All queries renormalized to
a local "info" origin. External typing covers any wind. -/

namespace Pier
noncomputable section

variable (p:Dome)
variable {u q x y c z t:ℕ}
lemma seal0 (he:p.Suite u)(hi:2  ≤  c):StampX q 0 p u c:= by
   have hs:=he.well.1; unfold StampX Fret.Punct; rw [lb_zero]; change 1+1 ≤ c*p.D u
   nlinarith
lemma seal1 (he:p.Suite u)(hi:2 ≤ c) :StampX q 1 p u c:= by
   have hs:=he.well.1; unfold StampX Fret.Punct; rw [lb_one]; change 1+1  ≤  c*p.D u
   nlinarith
lemma seal_bit (he:p.Suite u)(hi:2 ≤ c) (b:Bool):StampX q (enc b) p u c:=by
   cases b
   · exact seal0 p he hi
   exact seal1 p he hi
lemma seal_mark {H:ℕ}{w:Tape}{V:ℝ}(he:p.Suite u)(hi:Dome.Bullet.roomS ≤ c)
   (hv:Checked w V H){t:ℕ}(hh:t ≤ H): StampX q (enc (dsign w t)) p u c:=by
   have hr:= lb_mono (slate_le _ (safe_d hv hh))
   unfold StampX Fret.Punct; change _+1  ≤ c*p.D u
   unfold Dome.Bullet.roomS at hi; have he1:=he.well.1; nlinarith

section
variable {p:Dome} {u i x y t q z c:ℕ}{f:Kiwi}
  (hu:p.Suite u)(hc:2 ≤ c)(he:Liaison p x u t i)
include hu hc he

lemma stroll {j n:ℕ}(hr:StampX q n p u c) (b:Bool)(a:Pane)(hp:p.r.proper a)
     (hs:f.f p.x q=(t,i)) (hz:p.curve t i b x=some y):
    ((p.chord u x q).seat (glove a x)).comp j c (walk p.s f b false) (n,glove a x) (n,glove a y):= by
   let P:=fun x=>(p.chord u x q).seat (glove a x)
   have hl(x:ℕ)(h:x∈p.P):(P x).OK:=hu.pit h q _ ⟨a,hp,rfl⟩
   have hy:=he.ready.swaps i he.holds x he.xem b y hz
   refine Lot.Mane.toss (q':=p.pulseQ t i b) (a':=(1,glove a y)) ?_ rfl
          (plight (p:=P x) hr (hl _ he.xem) (by omega)) (plight (p:=P y) hr (hl _ hy.1) (by omega)) ?_ ?_
   · change onyx f p.s b p.x (postcard q j,n)=_
     unfold onyx; simp only [Scheme.token,postcard,dec_round,hs]
   · have hx:=hu.pull_shot he.pays x 0 q hr (by omega: 1 ≤ c) ((p.s.loc b).f p.x (t,i))
     refine ⟨hx.1,le_trans hx.2 ?_⟩; change c*0+c*c*(p.W u-(p.l.book _).w) ≤ c*j+c*c*(p.W u-(p.l.book (p.pulseQ t i b)).w)
     rw [mul_zero,zero_add]; exact Nat.le_add_left _ _
   have hz' := he.ready.runs i he.holds x he.xem b a hp; rw [hz] at hz'; exact hz'

omit hu hc in
lemma street (hz:p.curve t i true x=some y):Liaison p y u t i :=
    ⟨he.pays,(he.ready.swaps i he.holds x he.xem true y hz).1, he.holds,he.ready⟩
end

variable {p:Dome}{u i x y t q z c:ℕ}{f:Kiwi}
  (hu:p.Suite u)(hc:2 ≤ c)(he:Liaison p x u t i)
include hu hc he
lemma cups (hs:f.f p.x q=(t,i))(hz:p.curve t i true x=some y) (g:Cog)
     {H v:ℕ}(hv: StampX q v p u c)(hr:(p.chord u y q).hear H c g 0 v):
    (p.chord u x q).hear H c (escort p.s f g) 0 v:= by
   rintro _ ⟨f,hf,rfl⟩
   exact .seq (stroll hu hc he (seal0 p hu hc) true f hf hs hz) (.seq
              (hr _ ⟨f,hf,rfl⟩) (stroll hu hc (street he hz)
                  hv false f hf hs (he.ready.swaps i he.holds x he.xem true y hz).2))

lemma bowls (hi: Bullet.roomS ≤ c)
     (hs:f.f p.x q=(t,i))(hz:p.curve t i true x=some y) (g:Cog)
     {H v:ℕ}{V:ℝ}(hr:(p.chord u y q).band c H v g V):
    (p.chord u x q).band c H v (escort p.s f g) V:=by
    obtain ⟨w,h⟩:=hr
    have hb:Checked w (V/massB v (p.D u)) H:= (h _ ⟨clearG,p.cleared,rfl⟩).1
    have hp (t:ℕ)(ht:t ≤ H): hear (p.chord u y q) t c g 0 (enc (dsign w t)):= fun x hx=>
                                                 (h _ hx).2.digits t ht
    exact ⟨w,fun a ha=> ⟨hb,⟨fun t ht=> cups hu hc he hs hz g (seal_mark _ hu hi hb ht)
                                                      (hp t ht) _ ha⟩⟩⟩
end
end Pier

/- local switch after a small tag. cost raised simultaneously. -/
namespace Iris
variable {p:Seats}{k m c:ℕ}{v:ℕ → Cog}{C:Cog}

lemma remise (q:Port){c k a t m:ℕ}{v:ℕ → Cog}(h:k ≤ m)
    (hi:q.l.state c ⟨q.w,t⟩ (k,q.src))(he:q.comp t c (v k) (q.s 0) (q.s a)):
    q.comp t c (through v m) (q.s k) (q.s a):=by
    have hf:q.comp t c (.seq Cargo.knock (v k)) (q.s k) (q.s a):=
            .seq (etches _ _ (i:=k) rfl hi he.spots.1) he
    induction m with
    | zero=>have hv:k=0:=by omega
            subst k; exact hf
    | succ i ih=> by_cases hh:k=i+1
                  · subst k; exact .yes (show decide (i+1=i+1)=true by simp) hf
                  exact .no (show decide (k=i+1)=false by simp [hh]) (ih (by omega))

lemma rosary {t y:ℕ}(h:k ≤ m)(hp:p.rite c C k)(he:p.hear t c (v k) 0 y):
        p.hear t c (dial C v m) 0 y:=by
    intro x hx; have hz:=Cargo.expands (p:=p.seat x) (t:=t) (hp x hx)
    exact .seq hz (remise (p.seat x) h hz.spots.2 (he x hx))
lemma parcel {H v0:ℕ}{V:ℝ}(h:k ≤ m)(hp:p.rite c C k)(he:p.band c H v0 (v k) V):
        p.band c H v0 (dial C v m) V:=by
   obtain ⟨w,hq⟩:=he
   have he(t:ℕ)(hr:t ≤ H): p.hear t c (v k) 0 (enc (dsign w t)):= fun x hx=> (hq x hx).2.digits t hr
   exact ⟨w,fun _ hx=> ⟨(hq _ hx).1,⟨fun t ht=> rosary h hp (he t ht) _ hx⟩⟩⟩
end Iris

end ExactDerandomization.Arena

end

section

namespace ExactDerandomization.Arena
open Counter Relay Rill Glass Fret Mint Swirl Finset Chime Scheme Glass.Rod
open Fret.Seats Chime.Dome Pier
noncomputable section
open scoped Classical

namespace Flash

variable (p:Dome) {u c q x:ℕ}
lemma found (hu:p.Suite u)(hx:x∈p.P)(hc:2 ≤ c)
   {g:Cub (ℕ×ℕ) ℕ}{m:ℕ}(hg:g.f p.x (q,x)=m)(hp:StampX q m p u c):
   (p.chord u x q).rite c (search g) m:=by
    rintro _ ⟨a,ha,rfl⟩
    let S:= (p.chord u x q).seat (glove a x)
    have hf:S.OK:=hu.pit hx _ _ ⟨a,ha,rfl⟩
    refine Lot.Mane.edit ?_ (plight (p:=S) (seal0 p (q:=q) hu hc) hf (by omega)) (plight (p:=S) hp hf (by omega))
    change (g.f _ ((Scheme.token _).1,(dec _:Foot).1),_)=_
    simp only [token,postcard,glove,dec_round]; exact congrArg (fun i=> (i,enc (x,a))) hg
lemma pureQ (hu:p.Suite u)(hx:x∈p.P)(hc:2 ≤ c)
   (m:ℕ)(hp:StampX q m p u c) : (p.chord u x q).rite c (plumb m) m:= by
    exact pointed0 (hu.pit hx q) hc (seal0 p (q:=q) hu hc) hp
lemma picks (hu:p.Suite u)(hx:x∈p.P)(hc:2 ≤ c)(a n:ℕ){g:Cog}
    (hg:(p.chord u x q).rite c g a)(hp:StampX q n p u c) :
    (p.chord u x q).rite c (chose g n) (win a n):=by
    apply Seats.steer hg
    · intro h; unfold win; rw [ite_eq_left h]; exact Seats.blankD (hu.pit hx q) hc
    intro h; unfold win; rw [ite_eq_right h]; exact pureQ p hu hx hc _ hp

lemma wanted (hu:p.Suite u)(hx:x∈p.P)(hc:2 ≤ c)(a n:ℕ){g w:Cog}
    (hg:(p.chord u x q).rite c g a)(hw:a≠0→(p.chord u x q).rite c w n) :
    (p.chord u x q).rite c (demand g w) (win a n):=by
    apply Seats.steer hg
    · intro h; unfold win; rw [ite_eq_left h]; exact Seats.blankD (hu.pit hx q) hc
    intro h; unfold win; rw [ite_eq_right h]; exact hw h
lemma win_stamped (hu:p.Suite u)(hc:2 ≤ c)(a n:ℕ)(he:StampX q n p u c):
     StampX q (win a n) p u c:= by unfold win; split; exact seal0 p hu hc; exact he
lemma brilliant(p b:Bool) : win (enc p) (enc b)=enc (p&&b):=by cases p <;> cases b <;> rfl

/-- one visit interpreted as a boolean at the endpoint, payload already rebased. -/
lemma maskB {h:Harp}{v:Harp.Wick}{b i x q:ℕ}{f:Option (ℕ×ℕ)}{C:Cub ℕ (ℕ×ℕ×NoteM)}
    (hu:v.d.Suite u)(hx:x∈v.d.P)(hc:2 ≤ c)(hh:v.d.W b+v.d.D u ≤ v.d.W u)
    (hz:v.Veil h b){m:NoteM}(hr:C.f v.d.x q=(b,i,m))(he:v.Ok m)
    (hf:v.r.Flora h.p b i x f)(a:Bool)
    (ha:match f with
        | none=>a=false
        | some (_,y) => ∀ p,v.d.r.proper p→ h.lit v.d.x m y p=(a,p)):
   (v.d.chord u x q).rite c (Dome.Bullet.snap (garnish C)) (enc a) :=by
   have hg:(garnish C).f v.d.x q=hole b (enc (i,m)):=by
            change enc ((C.f _ _).1,enc (C.f _ _).2)=_
            rw [hr]; rfl
   apply Bullet.copy v.d hu hc hx hh hg (t:=0) (seal_bit _ hu hc (q:=q) a)
   intro p hp
   have ht:= hz _ _ he _ _ hf p hp
   change v.d.talk _ _ _
   cases f with
   | none=> have hs:a=false:=ha
            subst a; exact ht
   | some g=> obtain ⟨t,y⟩:=g
              dsimp only [Harp.Wick.state] at ha ht
              rw [ha p hp] at ht; exact ht

end Flash

namespace Gate
variable (g:Gate)
open Flash

variable (p:Dome)
namespace Crest
variable {p:Dome}{g:Gate}{u q c x y i z:ℕ}
lemma asleep (h:g.Crest p u q c x 0):
     (p.chord u x q).rite c (g.garden p.s) 0:=by
    apply Iris.rosary (t:=0) h.upper0 h.safe
    exact blankD (h.east.pit h.fine q) h.tall
lemma morning (h:g.Crest p u q c x i)(he:i≠0){t:ℕ}(hc:g.hue.f p.x q=t)
    (ht:Liaison p x u t (i-1))(hz:p.curve t (i-1) true x=some y)
    (hp:(p.chord u y q).rite c g.loyal z):
    (p.chord u x q).rite c (g.garden p.s) (win z i):=by
   apply Iris.rosary h.upper0 h.safe
   rw [ite_eq_right he]
   apply cups h.east h.tall ht ?_ hz _ (win_stamped p h.east h.tall z i h.nice)
          (picks p h.east (street ht hz).xem h.tall z i hp h.nice)
   exact congrArg (fun m=> (m,i-1)) hc
end Crest
end Gate
end
end ExactDerandomization.Arena

end

section

namespace ExactDerandomization.Arena
open Counter Relay Rill Glass Fret Mint Swirl Finset Chime Scheme Glass.Rod
open Fret.Seats Chime.Dome Pier Fret.Lyric Reed.Lu
noncomputable section
open scoped Classical

namespace Amber

variable {p:Dome} {a q x y T H n:ℕ} {c d m:ℕ} {k:Knob}
lemma occlude (he:Standard (p.chord a x q) k H)(g:Tear)(r:ℕ)
   {v:ℝ}(hh:(g.f p.x (q,x)).v=v)(hb:|v|  ≤  massB r (p.D a)):
   Chor k c H (p.chord a x q) (moonF g r) v:=by
   subst v
   apply Chor.played he.st he.he ?_ hb
   rintro _ ⟨a,ha,rfl⟩
   change g.f _ (_,(dec (glove _ _):Foot).1)=_
   rw [glove,dec_round]; rfl
lemma scalingF (he:Align (p.chord a x q).head k)(r:ℕ):
   ((awry k r).f p.x (q,x)).v=massB r (p.D a):= scalen he ..

lemma normalizeF (u:p.Suite a)(r:Sight)(hc:Bullet.roomS ≤ c)(hi:x∈p.P)
   {b n t j:ℕ}(hf:r.f p.x q = hole b n)(he:p.W b+p.D a ≤ p.W a)
   {v:ℝ}(hg:p.Voice b x n t j v)(hh:H ≤ t):
   band (p.chord a x q) c H 0 (Bullet.snap r) (v/(2:ℝ)^j):=by
   refine Bullet.clef p u hc hi he hf hh ?_
   obtain ⟨w,h,hv⟩:=hg; refine ⟨w,?_,hv⟩; simpa only [Nat.zero_mul,pow_zero,div_one] using h

lemma cast {f:Cog}{g:Tear}{j r:ℕ}(he:Standard (p.chord a x q) k H)
    {v:ℝ}(hh:band (p.chord a x q) c H 0 f (v/(2:ℝ)^j))
    (hb:(g.f p.x (q,x)).v=(2:ℝ)^j)(hr:(2:ℝ)^j ≤ massB r (p.D a)):
    Chor k c H (p.chord a x q) (shade f r g) v:=by
    have hf:=occlude (c:=c) he g r hb (by rwa [abs_of_pos (by positivity)])
    convert he.mult0 (Chor.byear hh) hf using 1 <;> first | (with_reducible_and_instances rfl) | (field_simp)
lemma onQ {s:Seats} (r:Knob)(f:Lyric)(v:ℕ)(ht: Standard s r T)
   {x:ℝ}(hp:Chor r c T s f x)(hc:1  ≤  c) (he:H+(tail (reset f v))*s.d  ≤  T)
   (hs:(cost (reset f v) c) ≤ d) (hr:|x|  ≤  massB v s.d) :
   s.band d H v (roost r f v) x:= Seats.flex (sing (ht.ring0 hp _ hr) hc he)
                                       (cost_hi (p:=reset f v) hc) hs le_rfl

lemma steam {s:Seats} (r:Knob)(v:ℕ)(ht:Standard s r H)
   (hs:powder 100 ≤ c): s.band c H v (snow r v) 0:= by
   have hp:Chor r 2 H s (son 0 v) 0:=by simpa only [Nat.cast_zero] using ht.shins 2 v 0 (by simp)
   exact flex (sing hp (by omega) (by simp [son,tail])) (cost_hi (p:=son 0 v) (c:=2) (by omega)) hs le_rfl
end Amber
end
end ExactDerandomization.Arena

end

section

namespace ExactDerandomization.Arena
open Hie Analysis Counter Relay Rill Glass Fret Mint Swirl Finset Chime Scheme Glass.Rod
open Fret.Seats Chime.Dome Pier Fret.Lyric Reed.Lu
noncomputable section
open scoped Classical
namespace Song

variable (a:Cub ℕ Bool) {P:Seats}
lemma park {t c:ℕ} {f g:Cog}{r s:Site}{v:Port}
    (hp:a.f v.l.x v.info=true)(he:v.comp t c f r s):v.comp t c (pleas a f g) r s:=
    Lot.Mane.yes (by change a.f _ ((token (postcard _ _)).1)=_; rw [token,postcard,dec_round]; exact hp) he
lemma parks {t c:ℕ} {f g:Cog}{r s:Site}{v:Port}
    (hp:a.f v.l.x v.info=false)(he:v.comp t c g r s):v.comp t c (pleas a f g) r s:=
    Lot.Mane.no (by change a.f _ ((token (postcard _ _)).1)=_; rw [token,postcard,dec_round]; exact hp) he
lemma pinTrue {i T c:ℕ}{v:ℝ}{f g} (hp:a.f P.l.x P.info=true)(ht:P.band c T i f v):
    P.band c T i (pleas a f g) v:=by
    obtain ⟨w,h⟩:=ht
    exact ⟨w,fun x hx=> ⟨(h _ hx).1,⟨fun t ht=>park a hp ((h _ hx).2.digits t ht)⟩⟩⟩
lemma pinFalse {i T c:ℕ}{v:ℝ}{f g} (hp:a.f P.l.x P.info=false)(ht:P.band c T i g v):
    P.band c T i (pleas a f g) v:=by
    obtain ⟨w,h⟩:=ht
    exact ⟨w,fun x hx=> ⟨(h _ hx).1,⟨fun t ht=>parks a hp ((h _ hx).2.digits t ht)⟩⟩⟩

namespace Paint
variable {k s T c f} {x:ℝ} (h:Standard s k T) (he:Chor k c T s f x)
include h he
lemma divideF (i:ℕ)(hi:1 ≤ i): Chor k c T s (divN f i) (x/(i:ℝ)):=by
    have hz := (h.rove c i).minuet h.sil h.st Doop.flip
    apply Eq.mp _ (h.mult0 he hz)
    rw [show Doop.val .flip _ 0 = (i:ℝ)⁻¹ from ?_,div_eq_mul_inv]
    change (max (i:ℝ) 1)⁻¹=(i:ℝ)⁻¹; rw [max_eq_left]; exact_mod_cast hi
lemma between0 : Chor k c T s (sQ f) (smooth x):=by
    exact h.lo0 (by simpa only [Nat.cast_one]  using h.rove c 1) (h.up0 h.sil he)
lemma quadrat:Chor k c T s (quat f) (x^4):=by
    convert h.mult0 (h.mult0 he he) (h.mult0 he he) using 1 <;> first | rfl | ring
lemma tapS : Chor k c T s (takeF f) (smooth (2*x)^4):=by
    apply quadrat h; apply between0 h
    exact h.mult0 (h.rove c 2) he
lemma went : Chor k c T s (faded f) (fade x):=by
    have hs:Chor k c T s ein 1:= by simpa only [Nat.cast_one]  using h.rove c 1
    apply divideF h _ 2 (by omega)
    exact h.additions (tapS h he) (h.dubs hs (tapS h (h.dubs hs he)))
lemma boosted : Chor k c T s (boostR f) (boost x):=by
    have hs := went h (h.dubs (h.mult0 (h.rove c 4) he) (h.rove c 1))
    convert hs using 1 <;> first | rfl | unfold boost rising; ring_nf
end Paint
end Song

end
end ExactDerandomization.Arena

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_RowEvaluation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Evaluation of row scores, ranks, and compressed numerical values.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Cambria
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon
open SiteX SiteX.Line Terrain Terrain.Bank Glass Glass.Rod Helix.Was
open Arena Fret.Seats Pier Arena.Flash
noncomputable section
open scoped Classical

variable {q w h:ℕ}

namespace Hood
variable (r:Rock q w h)

lemma ankle {x:Word}{t i m:ℕ}:spill r x t i m  ≤  m:=by
    induction m with
    | zero=>rfl
    | succ m ih=> unfold spill; split;omega;rfl
variable {α}[Wire α]{i t:PT α ℕ}

lemma codePos {x:Word}{t i j y:ℕ}:
   codeE r x (Was.atom t) i j=y+1↔Flight r x t j i y:=by
    have hg:= travel r x t j true i y
    unfold stopped at hg
    have hf: Scheme.inside (Was.atom t)=t:=by simp [Scheme.inside,Was.atom,hole]
    unfold codeE
    rw [hf, ← show (if unitN r x _=0 then none else some (unitN r x _-1))=some _↔Flight r x t j i y from hg]
    split <;> grind
lemma lastE {x:Word}{t i j m:ℕ}(hm:j < m):
   spill r x (Was.atom t) i m=j+1↔ ∃ y,Flight r x t j i y:=by
    induction m with
    | zero=>omega
    | succ m ih=>
      unfold spill
      cases he:codeE r x (Was.atom t) i m with
      | zero=>
        by_cases hi:j=m
        · simp only [ite_true, if_true]; have hp:=ankle r (x:=x) (m:=m) (t:=Was.atom t) (i:=i)
          refine iff_of_false (by omega) ?_
          rintro ⟨y,h⟩; have hc:=(codePos r).2 h; rw [hi,he] at hc; omega
        simpa only [ite_true, if_true] using ih (by omega)
      | succ y=>
        rw [ite_eq_right (by omega: y+1 ≠ 0)]
        have ha:=(codePos r).1 he
        refine ⟨fun e=>⟨y,(show j=m by omega) ▸ ha⟩,?_⟩
        rintro ⟨y',ht⟩
        have hp:=fly_pair r ha ht; omega
lemma dawn {x:Word}{t i m:ℕ}: spill r x (Was.atom t) i m=0↔∀ j < m,∀ y,¬ Flight r x t j i y:=by
   refine ⟨fun h j hj y he=>?_,fun h=>?_⟩
   · have ht:= (lastE r hj).2 ⟨y,he⟩; omega
   have hz:= ankle r (x:=x) (m:=m) (t:=Was.atom t) (i:=i)
   by_contra hc
   generalize he: spill r x (Was.atom t) i m=k at *
   cases k with
   | zero=> contradiction
   | succ k=> obtain ⟨y,hp⟩:= (lastE r (by omega)).1 he; exact h k (by omega) _ hp
end Hood

namespace Keel
open Surf

variable (r:Rock q w h)

section
variable {u:Line (q:=q) (w:=w) (h:=h)}
variable (g:PondQ){t x s c:ℕ}
variable (he:u.D.Suite t)(hp:2 ≤ c)(hx:x∈u.D.P)
variable {q:Surf}(hf:g.f u.x s=q)
include he hp hx hf
lemma answer :
    (u.D.chord t x s).rite c (early u.r g) (enc (q.frontC u.n x)) := by
   refine found u.D he hx hp ?_ (seal_bit u.D he hp (q:=s) _)
   change enc ((g.f _ _).frontC u.n x)=_
   rw [show g.f u.D.x _=q from hf]
lemma tome {b:ℕ}(hk:q.A.2=0)
     (hr: StampX s (Hood.spill u.r u.x q.A.1 x b) u.D t c):
   (u.D.chord t x s).rite c (broom u.r g b) (Hood.spill u.r u.x q.A.1 x b):=by
    intro n hn
    apply Lot.Mane.yes _ ((found u.D he hx hp ?_ hr) _ hn)
    · change decide ((g.f u.x ((Scheme.token (postcard s 0)).1)).A.2=0)=true
      simp [token,postcard,hf,hk]
    change Hood.spill u.r u.x (g.f u.x s).A.1 x b=_
    rw [hf]
lemma summons {b m y z:ℕ}(hh:u.D.W b+u.D.D t ≤ u.D.W t) (hk:q.A.2=hole b m)
     (hv:u.D.swears (bell b m 0) x z)(hs:StampX s z u.D t c)(hr:StampX s (cream z) u.D t c)(hc:q.A.2 ≠ 0):
   (u.D.chord t x s).rite c (broom u.r g y) (cream z):=by
    intro n hn
    have hf' : (quarry g).f u.D.x s=hole b m:=
                          (congrArg (fun a:Surf=>a.A.2) hf).trans hk
    have hu:= Bullet.copy u.D he hp hx hh hf' hs hv n hn
    have hm := he.pit hx s _ hn
    refine Lot.Mane.no ?_ (.seq hu (etches _ _ (i:=z) rfl hu.spots.2 (plight hr hm (by omega))))
    change decide ((g.f u.x ((Scheme.token (postcard s 0)).1)).A.2=0)=false
    simp [token,postcard,hf,hc]
end
end Keel

end
end ExactDerandomization.Cambria

end

section

namespace ExactDerandomization.Cambria
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Terrain Terrain.Bank Glass Glass.Rod
open Arena Fret.Seats Pier Arena.Flash
noncomputable section
open scoped Classical
variable {q w h:ℕ}

namespace Mica
open Surf
variable (r:Rock q w h)
section
variable {u:Line (q:=q) (w:=w) (h:=h)}
variable (g:PondQ)
variable (s:Surf)

lemma exitJ (s:Surf)(n i j:ℕ):exitE s n (some (i,j))=s.finalC n j:=rfl

variable {g s a x c i}
lemma glow0 (b:Bool)(f:Pane){m:ℕ}(h:s.windC m∈ u.D.P):
      u.torch.lit u.D.x (cube b s) m f=(census s b u.n (some (0,m)),f):=by
    have he:s.windC m  ≤  u.n:=Nat.le_of_lt_succ (mem_range.1 h)
    have hr: ray0 (u.torch.port u.D.x) (cube b s).1 m=s.windC m:=min_eq_right he
    unfold Harp.lit; rw [hr]; cases b
    · change Helix.Torch.lamp u.r u.x ((_,_),f)=_
      simp [lamp,ray,cube,census,Surf.heatC,measureL]
    · change Helix.Torch.lamp u.r u.x ((_,_),f)=_
      simp [Helix.Torch.lamp,Helix.Torch.ray,cube,census,Surf.green,trail]
lemma theEnd (hr:u.D.Suite a)(hx:x∈u.D.P)(hf:g.f u.x i=s)(hv:2 ≤ c){f:Stars}
     (hz:Partner u s a x f):
  (u.D.chord a x i).rite c (moth u.r g) (enc (exitE s u.n f)):=by
   cases hz with
   | soil h hg=>
     intro n hn
     refine Lot.Mane.yes ?_ ((found u.D hr hx hv ?_
                          (seal_bit u.D hr hv (q:=i) (exitE s u.n (some (0,x))))) n hn)
     · change decide ((g.f u.x ((token (postcard i 0)).1)).U.1=0)=true
       simp only [token,postcard,dec_round,hf,h]; rfl
     change enc ((g.f u.x i).finalC u.n x)=_
     rw [hf]; rfl
   | @leaf f hm he hq hp hd ht hl=>
     have hh (b:Bool):(u.D.chord a x i).rite c (clue g b) (enc (census s b u.n f)):=by
        let c0:=s.U
        have hk:(giz b g).f u.x i=(c0.1,c0.2,cube b s):=
             congrArg (fun x:Surf=> (x.U.1,x.U.2,cube b x)) hf
        apply Arena.Flash.maskB hr hx hv hp he hk (hq b) ht
        cases f
        · rfl
        next p=> rcases p with ⟨j,y⟩
                 intro p h
                 exact glow0 b p (hl (show some (j,y)=some (j,y) from rfl)).attr
     have hu: (u.D.chord a x i).rite c (invite g) (enc (exitE s u.n f)):=by
        rw [exitE,← Arena.Flash.brilliant]
        apply wanted u.D hr hx hv _ _ (hh true); exact fun _=>hh false
     intro n hn
     refine Lot.Mane.no ?_ (hu n hn)
     change decide ((g.f u.x ((token (postcard i 0)).1)).U.1=0)=false
     simp only [token,postcard,dec_round,hf]; simp [hm]
end
end Mica
end
end ExactDerandomization.Cambria

end

section

namespace ExactDerandomization.Cambria
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Terrain Terrain.Bank Glass Glass.Rod
open Arena Fret.Seats Pier Arena.Flash Surf Mica
noncomputable section
open scoped Classical
variable {q w h:ℕ}

namespace BadgeX
lemma iris_le (t:Surf)(n x g m): iris (collect t n x g m) ≤ portM g:=by
    unfold collect
    split; grind [iris,portM]
    cases g <;> simp [iris,portM]
lemma spark {t:Surf}{n x w z g m}(h:collect t n x g m=some (w,z)):
     t.frontC n x=true ∧ ∃ a i b j,g=some (a,i) ∧m i=some (b,j) ∧
                                                w=a+1∧ z=t.windC j∧ t.finalC n j=true:=by
    unfold collect at h
    split at h <;> try contradiction
    rename_i hc
    refine ⟨hc,?_⟩
    cases g <;> try contradiction
    next v=> rcases v with ⟨a,i⟩
             cases he:m i with
             | none=> simp only [he,reduceCtorEq] at h
             | some q=> rcases q with ⟨b,j⟩
                        simp only [he] at h
                        split at h
                        · next hv=> simp only [Option.some.injEq,Prod.mk.injEq] at h; exact ⟨_,_,_,_,rfl,he,h.1.symm,h.2.symm,hv⟩
                        contradiction

variable {u: SiteX.Line (q:=q) (w:=w) (h:=h)}

namespace Crew
variable (p:Crew u)

namespace Arrived
variable {p:Crew u}(hp:p.Arrived)
include hp
lemma throng : p.host0.Crest u.D p.src p.info p.c p.x
                                 (if p.lampQ then portM p.entrance else 0):=by
   let i:=portM p.entrance
   have hb:(if p.lampQ then i else 0) ≤ p.bound:=by
      split
      · next hv=> exact (hp.next hv).1
      omega
   have hs:= hp.stable
   have hg:= hs.chart.rent hs.pro.pos; have hk:=hs.capcost
   refine ⟨?_,hb,hg,hs.ix,by omega,hs.capw _ hb⟩
   have hf: win (enc p.lampQ) i=(if p.lampQ then i else 0):=by cases he:p.lampQ<;>rfl
   rw [← hf]
   apply Flash.wanted u.D hg hs.ix (by omega) (enc p.lampQ) i
           (Keel.answer _ hg (by omega) hs.ix hs.fiat)
   intro h
   exact (hp.next (by cases ht:p.lampQ; rw [ht] at h; exact False.elim (h rfl); rfl)).2

lemma wreath :
   iris p.outR ≤ p.bound ∧ p.stationP.rite p.c (p.host0.garden u.D.s) (iris p.outR):=by
    have hh:=hp.throng
    by_cases hz:p.lampQ=true
    · rw [ite_eq_left hz] at hh
      refine ⟨le_trans (iris_le ..) (hp.next hz).1,?_⟩
      cases h:p.entrance with
      | none=>
        rw [h] at hh
        change p.stationP.rite p.c _ (iris (collect _ _ _ _ _))
        rw [collect.eq_def,ite_eq_left hz,h]; exact hh.asleep
      | some s=>
        obtain ⟨k,i⟩:=s
        rw [h] at hh
        obtain ⟨he,hz0,h1⟩:=hp.tours k i hz h
        have hx:=(he.ready.swaps k he.holds p.x he.xem true i hz0).1
        have hr :portM (some (k,i))-1=k:=by simp [portM]
        have hg: win (enc (exitE p.t u.n (p.exit0 i))) (portM (some (k,i)))=iris p.outR:=by
             unfold outR collect
             rw [ite_eq_left hz,h]
             dsimp only
             cases ht:p.exit0 i with
             | none => rfl
             | some r=>
                obtain ⟨w,v⟩:=r
                rw [exitJ p.t]
                cases hn:p.t.finalC u.n v <;> simp only [hn,Bool.false_eq_true,ite_true, if_true,ite_false, if_false] <;> rfl
        have hs:= hp.stable; have hb:=hs.capcost
        rw [← hg]
        apply hh.morning (by simp [portM]) (t:=p.t.A.1) _ (hr ▸ he) (hr ▸hz0)
             (Mica.theEnd (hs.chart.rent hs.pro.pos) hx hs.fiat (by omega) h1)
        exact congrArg (fun a:Surf=>a.A.1) hs.fiat
    rw [ite_eq_right hz] at hh
    unfold outR collect; rw [ite_eq_right hz]; exact ⟨Nat.zero_le _,hh.asleep⟩

lemma paths {i:ℕ} (he:u.smallQ p.src i)
    (hv:u.D.swears (post p.src p.cage.tagop i 0) p.x (iris p.outR))
    (hr:offer u.s.pave u.x (stem p.cage.visN i (iris p.outR))=p.t.priceC (iris p.outR)):
   u.eye.Flora u.torch.p p.cage.visN i p.x p.outR :=by
    let N:=p.cage.visN; let z:=u.eye; let q:=u.torch.p
    have hb:=hp.stable; have hs:= hb.pro
    have hx:=hs.point0 hb.chart i (hs.back0 he)
    have hh: u.D.echo (u.eye.ear u.torch.p N i) p.x=iris p.outR:=by
             rw [show u.eye.ear u.torch.p N i = _ from hs.ear0 i]; exact u.D.identity hv
    cases hg:p.outR with
    | none=> apply Flora.abs; rw [hg] at hh; exact ⟨hx,hb.ix,hh⟩
    | some r=>
      obtain ⟨k,j⟩:=r
      obtain ⟨hm,a,w,b,y,hg0,hf0,rfl,rfl,ht⟩:= spark hg
      apply Flora.wet
      obtain ⟨ha,hi,hF⟩:= hp.tours _ _ hm hg0
      rw [hf0] at hF
      have H: a+1 ≤ p.bound:=by have h:=(hp.next hm).1; rw [hg0] at h; exact h
      let K:=a+1; let c:=p.t
      have hU : z.h0 q N i K=c.A.1 ∧ z.ip q N i K=a ∧ z.f0 q N i K=c.sunset.1 ∧
           z.b1 q N i K=decide (c.U.1 ≠0) ∧ z.s1 q N i K=c.U.1 ∧ z.i1 q N i K=c.U.2 ∧
                                                q.shift.f z.D.x (stem N i K)=c.sunset.2:=by
        let E:=offer u.s.pave u.x (stem N i K)
        have he:E=c.priceC K:=by rw [hg] at hr; exact hr
        change E.1.1=_∧E.1.2=a∧E.2.2.1=_∧E.2.1.1=_∧E.2.1.2.1=_∧E.2.1.2.2=_∧E.2.2.2=_
        simp [he,K,priceC]
      obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=hU
      have hh0 (hl:LiftQ u c p.src y):z.Point q N i K p.x w y (c.windC y):=by
         have hs':u.D.D N=u.D.D p.src:=hs.grain.symm
         have hS:=hs.price
         have HD:i=i:=rfl
         have hpost(v)(hr:u.D.W (cell v)+u.D.D p.src ≤ u.D.W p.src):u.D.W (cell v)+z.n N ≤ u.D.W N:=
              le_trans (by rw [show z.n N=u.D.D p.src from hs']; exact hr)
                 ((Nat.le_add_right (u.D.W p.src) _).trans hS)
         have he:N=N:=rfl
         refine ⟨hx,Nat.succ_ne_zero _,?_,hb.caps _ H,?_,?_,?_,hb.ix,
             (ha.ready.swaps a ha.holds _ ha.xem _ _ hi).1,hl.launch,hl.attr,?_,?_,?_⟩
         · rw [hg] at hh; exact hh
         · rw [h2]; exact hb.caps _ (by omega)
         · rw [h1,h2]; exact ⟨ha.holds,hpost _ ha.pays⟩
         · rw [h3]; exact ⟨hl.dual,hpost _ hl.bond⟩
         · rw [h1,h2]; exact hi
         · rw [h3]; exact hl.aims
         rw [h7]; exact min_eq_right (show c.windC y ≤ u.n from Nat.le_of_lt_succ (mem_range.1 hl.attr))
      cases hF with
      | soil hz hL=> exact Pond.leaf (hh0 hL) (by rw [h4,show c.U.1=0 from hz]; rfl)
      | leaf hC he hq ho hd hh hr=>
         cases hh with
         | wet ht=>
             refine Pond.born (hh0 (hr rfl)) ?_ ?_ ?_ (h':=b) ?_
             · rw [h4]; simp [show c.U.1≠0 from hC]
             · rw [h5, show z.n N = u.D.D p.src from hs.grain.symm]
               exact ho.trans ((Nat.le_add_right _ _).trans hs.price)
             · rw [h5, show z.n N = u.D.D p.src from hs.grain.symm]; exact hd
             · rw [h5,h6]; exact ht
end Arrived
end Crew
end BadgeX

end
end ExactDerandomization.Cambria

end

section

namespace ExactDerandomization.Cambria
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Terrain Terrain.Bank Glass Glass.Rod
open Arena Fret.Seats Pier Arena.Flash Surf Mica BadgeX
noncomputable section
open scoped Classical
variable {q w h:ℕ}

namespace Era

variable {u:Line (q:=q) (w:=w) (h:=h)}
lemma billed (r:Rock q w h): 4≤ tariff r∧Bullet.roomS  ≤ tariff r∧powder 100  ≤  tariff r:=by
    unfold tariff; omega
lemma educated (p:Crew u) {v:MintV}(hB:Bank.Turf v u.r u.v)
   (h:p.cage.Front u)(he:u.Chart)(hb:p.bound=budget u.r)(hc:tariff u.r ≤ p.c)
   (hu:p.x∈u.D.P)(hg:p.g.f u.x p.info=p.t):p.Good:=by
      have hM:= (he.rent h.pos).well.1
      refine ⟨h,he,(billed _).1.trans hc,hu,hg,fun i hv=>?_,fun i hv=>?_⟩
      · have hz:= lb_le_inc i
        have hs:i+2 ≤  p.c:=by rw [hb] at hv; unfold tariff at hc; omega
        unfold StampX Punct; change lb i+1 ≤ p.c*u.D.D p.cage.dataN
        nlinarith
      have hs: i+1 ≤ Bank.hx v u.r:=by rw [hb] at hv; unfold Bank.hx Bank.hu hi; unfold budget at hv; omega
      have hl:= lb_le_inc i
      have ht: i+1 ≤ u.eye.e:=hs.trans hB.cost0
      rw [h.grain] at hM; change lb i ≤ u.eye.e*u.D.D p.cage.visN; nlinarith
lemma orn {g:Surf}{v x:ℕ}(h:u.Chart)(hk:u.D.W 0+u.D.D v ≤ u.D.W v)(hx:x∈u.D.P)
     (hp:g.sunset=(Was.atom 0,1,0)): LiftQ u g v x :=by
   have hs:g.windC x=x:=by simp [windC,hp]
   have he:x ≤ u.n:=Nat.le_of_lt_succ (mem_range.1 hx)
   refine ⟨hx,hs.symm ▸ hx,?_,?_,?_⟩
   · rw [hp]; exact (Line.Chart.voteRoot (u := u)) (Nat.zero_le _) (Nat.zero_le _)
   · rw [hp]; exact (show u.D.W (cell (Was.atom 0))+_≤_ from by
                                   rw [show cell (Was.atom 0)=0 from by simp [cell,Was.atom,hole]]; exact hk)
   rw [hs,hp]
   exact h.basic0 (show Was.Flight u.r u.x 0 0 x x by simp [Was.Flight,he]) (Nat.zero_le _) (Nat.zero_le _)
lemma oust {g:Surf}{v x i:ℕ}(h:u.Chart){p:MintV}(hB:Turf p u.r u.v)
     (hk:u.D.W 0+u.D.D v ≤ u.D.W v)(hx:x∈u.D.P)
     (hi:i<u.w0.p.M) (hp:g.sunset=(Was.atom (3+i),u.w0.p.M,i))
     (hf:radix u.w0.p.M x i∈u.D.P):
   LiftQ u g v x:=by
   let y:= radix u.w0.p.M x i
   have hs:g.windC x=y:=by simp [radix,y,windC,hp,Nat.add_comm]
   have he:x ≤ u.n:=Nat.le_of_lt_succ (mem_range.1 hx)
   have hy:y ≤ u.n:=Nat.le_of_lt_succ (mem_range.1 hf)
   have hv:3+i ≤ u.v.bonus:= (show 3+i  ≤  bootC u.r by unfold bootC; change i < u.r.w.p.M at hi;omega).trans hB.coinbook
   refine ⟨hx,hs.symm ▸ hf,?_,?_,?_⟩
   · rw [hp]; exact (Line.Chart.voteRoot (u := u)) hv (Nat.zero_le _)
   · rw [hp]; exact (show u.D.W (cell (Was.atom (3+i)))+_≤_ from by
                                   rw [show cell (Was.atom (3+i))=0 from by simp [cell,Was.atom,hole]]; exact hk)
   rw [hp]
   apply h.basic0 _ hv (Nat.zero_le _)
   have hq:¬(3+i=1∨3+i=2):=by omega
   have ht:=Nat.ne_of_gt (show 0<3+i by omega)
   have hL:3+i-3=i:=by omega
   rw [hs]
   simp only [Was.Flight,hq,ht,hL,ite_false, if_false,he,hy,show i<u.r.w.p.M from hi, ite_true, if_true]; refine ⟨?_,?_,?_,?_⟩ <;> first|rfl|trivial

lemma overly {s:Surf}(h:Spell s u)(b:Bool) :u.wick0.Ok (cube b s):=by
   refine ⟨?_,h.t⟩
   cases b
   · exact Helix.Torch.housed u.r u.v u.x (by decide: (5:ℕ) ≤ 16) h.a h.b h.c0 h.c1 h.d
   exact Helix.Torch.housed u.r u.v u.x (by decide: (4:ℕ) ≤ 16)
                           (Nat.zero_le _) h.b (Nat.zero_le _) (Nat.zero_le _) h.d

open Was

lemma basePort {p:Crew u}(h:p.Good) {i:ℕ}(ha:p.t.A=(Was.atom i,0))
   (hh:u.D.W 0+u.D.D p.src ≤ u.D.W p.src)(hb:i ≤ u.v.bonus)(hr:p.bound ≤ u.v.bonus+1)
   (hf:∀ k j,p.lampQ=true→ (p.entrance=some (k,j)↔ k<p.bound∧Flight u.r u.x i k p.x j))
   (hv:∀ k j,p.lampQ=true→ p.entrance=some (k,j)→ Partner u p.t p.src j (p.exit0 j)):
   p.Arrived:=by
     have h1:p.t.A.1=atom i:=by rw [ha]
     have h2:p.t.A.2=0:=by rw [ha]
     let m:= Hood.spill u.r u.x p.t.A.1 p.x p.bound
     refine ⟨h, fun e=>?_,fun k j e hz=>?_⟩
     · have hx:m=portM p.entrance:=by
           unfold m; rw [h1]
           cases hh:p.entrance with
           | none=> exact (Hood.dawn _).2 fun j hj v he=>by have hp:=(hf j v e).2 ⟨hj,he⟩; simp [hp] at hh
           | some s=>
             rcases s with ⟨k,b⟩
             obtain ⟨he,hp⟩:=(hf _ _ e).1 hh
             exact (Hood.lastE u.r he).2 ⟨b,hp⟩
       rw [←hx]; have ht:m ≤ p.bound:=Hood.ankle u.r
       exact ⟨ht,Keel.tome p.g (h.chart.rent h.pro.pos) ((by omega:2 ≤ 4).trans h.capcost) h.ix h.fiat h2 (h.capw m ht)⟩
     obtain ⟨ht,hp⟩:=(hf _ _ e).1 hz
     have hk:k ≤ u.v.bonus:=by omega
     refine ⟨?_,?_,hv k j e hz⟩
     · unfold Crew.hitP; rw [h1]
       exact ⟨by rw [show cell (atom i)=0 from by simp [cell,atom,hole]]; exact hh,
              h.ix,(Line.Chart.voteRoot (u := u)) hb hk,(h.chart.bootsBasic _).canonicalS⟩
     rw [h1]; exact h.chart.basic0 hp hb hk

lemma echoPort {p:Crew u} {w:Fabric u}{f:Producer}{s:MintV}(h:p.Good) (h0:w.Efine s f)
    (hg:w.govern=true){i:ℕ}(hi:i<w.Rslots)
    (he:p.t.A=(w.slotWord i,hole w.leaveE.dataN (hole 0 i)))
    (hA:u.D.W w.leaveE.dataN+u.D.D p.src ≤ u.D.W p.src)
    (hW:u.D.W (w.c 12 0)+u.D.D p.src ≤  u.D.W p.src)
    (hk:clim u.w0.p+1  ≤  p.bound)
    (hh:∀ k j,p.lampQ=true → (p.entrance=some (k,j) ↔ k≠0 ∧ f.tag p.x i=k∧ f.locate p.x i=j))
    (hv:∀ k j,p.lampQ=true→ p.entrance=some (k,j)→ Partner u p.t p.src j (p.exit0 j)):
    p.Arrived:=by
    have h1:p.t.A.1=w.slotWord i:=by rw [he]
    have h2:p.t.A.2=hole w.leaveE.dataN (hole 0 i):=by rw [he]
    have h3:w.leaveE.tagop=0:=rfl
    let K:=f.tag p.x i
    refine ⟨h, fun e=>?_,fun k j e hz=>?_⟩
    · have hm:=h0.sector.suit
      have hf:K  ≤  clim u.w0.p:=by
          by_cases hl:K=0; rw [hl]; omega
          exact h0.tin hg _ _ hl
      have hX:portM p.entrance=Keel.cream K:=by
         cases hq:p.entrance with
         | none=> have hj :K=0:=by by_contra hc; have hp:= (hh K (f.locate p.x i) e).2 ⟨hc,rfl,rfl⟩; simp [hp] at hq
                  unfold Keel.cream; rw [hj]; rfl
         | some r=>obtain ⟨k,j⟩:=r; obtain ⟨hv,hw,_⟩:=(hh _ _ e).1 hq; unfold Keel.cream K; rw [hw,ite_eq_right hv]; rfl
      rw [hX]
      have hu:Keel.cream K ≤ p.bound:=by unfold Keel.cream; split<;>omega
      refine ⟨hu,Keel.summons p.g (h.chart.rent h.pro.pos) ((by omega:2 ≤ 4).trans h.capcost)
                h.ix h.fiat hA h2 ?_ (h.capw K (by omega)) (h.capw _ hu) ?_⟩
      · exact (hm.trace p.x h.ix).next i (hm.coil.awake (hm.coil.size0 _ hi))
      rw [h2]; exact ne_of_gt (Fret.Seek.binpos w.leaveE.dataN _)
    obtain ⟨hl,hk0,hj⟩:= (hh k j e).1 hz
    have hy:k ≤ clim u.w0.p:=by rw [← hk0]; exact h0.tin hg _ _ (by show f.tag _ _≠0; rw [hk0]; exact hl)
    obtain ⟨he,hq,hx⟩:=h0.source hg i hi k (Nat.pos_of_ne_zero hl) hy
    refine ⟨?_,?_,hv k j e hz⟩
    · unfold Crew.hitP; rw [h1]
      exact ⟨by rw [show cell (w.slotWord i)=w.c 12 0 from by simp [Fabric.slotWord,cell,hole]]; exact hW,
                             h.ix,he,hq⟩
    rw [h1,hx p.x h.ix,ite_eq_left hk0,hj]

end Era
end
end ExactDerandomization.Cambria

end

section

namespace ExactDerandomization.Cambria
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Terrain Terrain.Bank Glass Glass.Rod
open Arena Fret.Seats Pier Arena.Flash Surf Mica BadgeX
open Fret.Lyric Reed.Lu Arena.Song Arena.Amber
noncomputable section
open scoped Classical
variable {q w h:ℕ}

namespace Wear

lemma prefD(a i x): (prefixD a).f x i=rate0 (dec (packC.f x i)) a:=rfl

namespace Paper
lemma oneself (x:Lyric): same x x:=⟨rfl,rfl,fun _=>rfl⟩
lemma use (f g:Cog) (i:ℕ):same (.use i f) (.use i g):=⟨rfl,rfl,fun _=>rfl⟩
lemma everF {i:ℕ}{x y:Cub CoinQuery Coin}:same (.solo i x) (.solo i y):=⟨rfl,rfl,fun _=>rfl⟩
namespace same
lemma stronger {x y m n:Lyric}(h:same x y)(e:same m n)(v:Doop)(b:ℕ):same (.duet v x m b) (.duet v y n b):=by
   obtain ⟨_,_,_⟩:=h; obtain ⟨_,_,_⟩:=e
   simp_all [same,Lyric.weight,Lyric.cost,Lyric.tail]
lemma plies {x y m n:Lyric}(h:same x y)(e:same m n)(v:Doop):same (bi v x m) (bi v y n):=by
   unfold bi; rw [h.1,e.1]; exact h.stronger e v _
lemma score0 {x y}(h:same x y):same (Song.sQ x) (Song.sQ y):=
     (oneself _).plies ((oneself _).plies h _) _
lemma txt {x y}(h:same x y):same (takeF x) (takeF y):=
     let e:= ((oneself _).plies h Doop.prod).score0
     (e.plies e _).plies (e.plies e _) _
lemma rosebud {x y}(h:same x y):same (faded x) (faded y):=
    (h.txt.plies ((oneself _).plies ((oneself _).plies h Doop.minus).txt _) _).plies (oneself _) _
lemma red {x y}(h:same x y):same (boostR x) (boostR y):=
     (((oneself _).plies h Doop.prod).plies (oneself _) Doop.minus).rosebud
lemma stow {x y}(h:same x y)(i):same (reset x i) (reset y i):= h.stronger (oneself _) _ _
end same
lemma reed (i j k q s p u):same (Wear.nook i k s u) (Wear.nook j q p u):=by
   induction u with
   | zero=> exact oneself _
   | succ u ih=> exact ih.plies (use _ _ _) _
lemma reedX (i j k q s p M c):same (gemini i k s M c) (gemini j q p M c):=
     (((oneself _).plies ((use _ _ _).plies (oneself _) _) _).plies
             ((use _ _ _).plies (oneself _) _) _).plies (reed ..).red _
lemma biaS (p k s) (b:Bool):same (bia b p k) (bia b p s):= by
   have h (v:Sight):same (past k p v) (past s p v):= (use _ _ _).plies everF _
   cases b
   · exact h _
   exact (h _).plies (h _) _
lemma backS (v:MintV)(r:Rock q w h)(i j):same (moss v i r) (moss v j r):=
       (oneself _).plies everF _

lemma eras (p:MintV)(r:Rock q w h) (s:Scheme) (k:Knob) (b:Bool) (i:ℕ):
   Era.tariff r ≤ budgetD p r ∧ ∀ f, f=bia b p k∨ f=gemini i k s p r.w.p.T∨f=moss p i r →
       (reset f p.inputH).cost (Era.tariff r) ≤ budgetD p r ∧
          (reset f p.inputH).tail ≤ budgetD p r:=by
    let c:= Era.tariff r
    let t:=p.inputH
    have hh {f g:Lyric}(h:same f g)(he:money0 p f c ≤ budgetD p r):
        Lyric.cost (reset g t) c ≤ budgetD p r ∧ Lyric.tail (reset g t) ≤ budgetD p r:=by
       have hg:=same.stow h t; unfold money0 at he; unfold t at *; obtain ⟨-,hz,hz2⟩:=hg
       dsimp only at he; rw [hz,hz2] at he; omega
    refine ⟨?_,fun g h=>?_⟩
    · unfold budgetD; dsimp only; omega
    rcases h with rfl|rfl|rfl
    · apply hh (biaS p (knob r noneT) k b)
      cases b <;> unfold budgetD c <;> dsimp only <;> omega
    · apply hh (reedX 1 i (knob r noneT) _ (schedule r noneT) _ p _)
      unfold budgetD c; dsimp only; omega
    apply hh (backS p r 1 _); unfold budgetD c; dsimp only; omega
end Paper
end Wear
end
end ExactDerandomization.Cambria

end

section

namespace ExactDerandomization.Cambria
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Terrain Terrain.Bank Glass Glass.Rod
open Arena Fret.Seats Pier Arena.Flash Surf Mica BadgeX
open Fret.Lyric Reed.Lu Arena.Song Arena.Amber Wear Wear.Paper
noncomputable section
open scoped Classical
variable {q w h:ℕ}

namespace Rime

namespace Nest
variable {u:Line (q:=q) (w:=w) (h:=h)}
variable (s:Nest u)

namespace Good
variable {s:Nest u} (hp:s.Good)
include hp
lemma primary : u.D.Suite s.a :=
     hp.grip.stable.chart.rent hp.grip.stable.pro.pos

set_option maxRecDepth 6000 in
lemma nested {x:ℕ} (he:x∈u.D.P): Align ((s.whereF x).head) (krod u) ∧
                                           Standard (s.whereF x) (krod u) s.T:=by
    have hx:= hp.primary
    have hT:= Studio.positioned (u:=u) hx he 0 0
    have hf: (s.whereF x).stable (krod u):=by
        intro j hj
        have H:= Mold.knows u.r u.v u.x u.prog s.a x (of_decide_eq_true hx.stage) he
                                  hp.primary.shape.price
        have hm:=H j hj
        have hh : (dec s.v:GridY).1=s.a:=by rw [hp.scores,dec_round]
        refine ⟨hm.1,?_,?_⟩
        · change (knob u.r u.v).height.f u.x (dec s.v:GridY).1=_
          rw [hh]; exact hm.2.1
        change (knob u.r u.v).bank.f u.x (dec s.v:GridY).1=_
        rw [hh]; exact hm.2.2
    refine ⟨stable_home hf,hf,?_⟩
    change 2^s.T ≤ 2^u.D.H
    apply Nat.pow_le_pow_right (by omega)
    exact Studio.stayedC hx le_rfl hp.large0
lemma born0 :Standard s.home (krod u) s.T:= (hp.nested hp.grip.stable.ix).2
lemma press {b:ℕ}(h:u.D.W b+u.D.D s.a ≤ u.D.W s.a):s.T ≤ u.D.high b:=Studio.soonerC hp.primary h hp.large0 le_rfl
lemma ru : rx.f u.x s.v=s.diploma :=by
    rw [hp.scores]; change (dec (enc _) : GridY).2.2=_
    rw [Wire.eq]
lemma shade0 : skyG.f u.x s.v=s.ray.t :=by rw [hp.scores]; change (dec (enc _) : GridY).2.1=_; rw [Wire.eq]
lemma visE0(k): (visitAt (k+1)).f u.x s.v=(s.ray.t.A.1,k):=by
      change ((skyG.f u.x s.v).A.1,k+1-1)=_
      rw [hp.shade0]; simp

lemma sell0 {f:Sight}{x j y}{A:ℝ} (hr:s.VoiceS x y j A)(he:f.f u.x s.v=y)(hx:x∈u.D.P):
    (s.whereF x).band (Era.tariff u.r) s.T 0 (Bullet.snap f) (A/(2:ℝ)^j):=by
   obtain ⟨b,m,hv,hb,hR⟩:=hr
   exact Amber.normalizeF hp.primary f (Era.billed ..).2.1 hx (he.trans hv) hb hR (hp.press hb)

lemma scales : range0 s.t ≤ massB s.t.coin s.home.d:= by
    unfold massB
    apply pow_le_pow_right₀ (by norm_num)
    have hx:1 ≤ s.home.d:= hp.primary.well.1; nlinarith
omit hp in
lemma trueL : ((powerF s.t).f u.x (s.v,s.ray.x)).v=range0 s.t:=by simp [powerF,syrup,Health,range0]
lemma scrys (v:Coin){x i:ℕ}(he:x∈u.D.P)(hb:|v.v|  ≤  massB i (u.D.D s.a)):
   (s.whereF x).band (Era.tariff u.r) s.T i (choir (krod u) (.solo i ⟨_,Kn.fix v⟩)) v.v:=by
    have h:= (hp.nested he).2
    have hx:Chor (krod u) 1 s.T (s.whereF x) (.solo i ⟨_,Kn.fix v⟩) v.v:= .played h.st h.he (fun _ _=>rfl) hb
    exact flex (sing hx (by omega) (by simp [tail]))
           (cost_hi (p:=.solo i ⟨_,Kn.fix v⟩) (by omega :1 ≤ 1)) (Era.billed u.r).2.2 le_rfl
lemma barre {V:ℝ}(he:s.addr1 ≠ 0→s.VoiceS s.ray.x s.addr1 s.t.coin V) (hy:s.addr1=0 → V=1):
   s.beaming (dose (krod u) s.t) V :=by
    apply Amber.cast hp.born0 (j:=s.t.coin) ?_ (trueL (s := s)) hp.scales
    have hf: pin1.f s.home.l.x s.home.info=s.addr1:=congrArg (fun a:Rus=> a.2.2.1) hp.ru
    by_cases ht:s.addr1=0
    · apply Song.pinTrue (falls pin1) _
      · rw [hy ht]
        let g:=Coin.inv (Health s.t); have hh:g.v=1/(2:ℝ)^s.t.coin:=by simp [g,Health]
        have hb:|g.v| ≤ massB 0 s.home.d:=by
            rw [hh,abs_of_pos (by positivity)]; unfold massB
            simp only [Nat.zero_mul,pow_zero]
            apply (div_le_one (by positivity)).2; exact one_le_pow₀ (by norm_num)
        rw [←hh]; exact hp.scrys g hp.grip.stable.ix hb
      change decide (pin1.f s.home.l.x s.home.info=0)=true
      rw [hf];simp [ht]
    apply Song.pinFalse (falls pin1) _ (hp.sell0 (he ht) hf hp.grip.stable.ix)
    change decide (pin1.f s.home.l.x s.home.info =0)=false
    rw [hf];simp [ht]
lemma salve {k m:ℕ}(e:s.Etude k m){f:Sight}{j y}{A:ℝ} (hr:s.VoiceS m y j A)(he:f.f u.x s.v=y):
   s.home.band (Era.tariff u.r) s.T 0 (Pier.escort u.D.s (visitAt (k+1)) (Bullet.snap f)) (A/(2:ℝ)^j):=by
    have hm:2 ≤ Era.tariff u.r:= ((by omega: 2 ≤ 4).trans (Era.billed _).1)
    exact Pier.bowls hp.primary hm e.low (Era.billed _).2.1 (hp.visE0 k) e.yoke _
                                 (hp.sell0 hr he (Pier.street e.low e.yoke).xem)
lemma waltz {k m:ℕ}(e:s.Etude k m){A:ℝ} (hr:s.VoiceS m (s.addr3 1) s.t.coin A):
    s.beaming (Amber.blossoms (visitAt (k+1)) u.D.s (Wear.tone false 1) s.t.coin (powerF s.t)) A:=
   Amber.cast hp.born0 (hp.salve e hr (congrArg (fun a:Rus=>hole a.2.2.2.1.1 (hole 1 a.2.2.2.1.2)) hp.ru))
                                              (trueL (s := s)) hp.scales

set_option maxHeartbeats 1200000 in
lemma upso {i k m:ℕ}(e:s.Etude k m){A:ℝ} (hr:s.capV≠0→s.VoiceS m (s.catshot i) 0 A)(hy:s.capV=0→A=1) :
    s.beaming (puff (k+1) i (krod u) u.D.s) A:=by
    have hm:2 ≤ Era.tariff u.r:= ((by omega:2 ≤ 4).trans (Era.billed _).1)
    have hg:= (hp.nested (Pier.street e.low e.yoke).xem)
    refine Chor.byear (Pier.bowls hp.primary hm e.low (Era.billed _).2.1 (hp.visE0 k) e.yoke _ ?_)
    have hf: packC.f ((s.whereF m).l.x) (s.whereF m).info=s.capV:=congrArg (fun a:Rus=> a.2.2.2.2) hp.ru
    by_cases hz:s.capV=0
    · apply Song.pinTrue (falls packC) _
      · rw [hy hz]
        have hh : (Coin.ofZ 1).v=1:=by simp
        rw [←hh]; apply hp.scrys _ (Pier.street e.low e.yoke).xem
        simp [massB]
      change decide (packC.f ((s.whereF m).l.x) (s.whereF m).info=0)=true
      rw [hf];simp [hz]
    apply Song.pinFalse (falls packC) _
    · have hp0 : (prefixD i).f u.x s.v=s.catshot i:=
           by rw [prefD]; change rate0 (dec (packC.f ((s.whereF m).l.x) (s.whereF m).info)) i=_; rw [hf]; rfl
      simpa only [pow_zero,div_one] using hp.sell0 (hr hz) hp0 (Pier.street e.low e.yoke).xem
    change decide (packC.f ((s.whereF m).l.x) (s.whereF m).info=0)=false
    rw [hf];simp [hz]

lemma carmen {k m:ℕ}(e:s.Etude k m) (A:ℕ → ℝ)(d:ℕ)
    (hx:∀ i<d,s.capV≠0→s.VoiceS m (s.catshot i) 0 (A i))(hl:s.capV=0→∀ i<d,A i=1):
   s.beaming (Wear.nook (k+1) (krod u) u.D.s d) (maxs A d):=by
    induction d with
    | zero=> exact hp.born0.sil
    | succ d ih=> exact hp.born0.up0 (ih (fun i h=>hx i (by omega)) (fun k i h=>hl k i (by omega)))
                        (hp.upso e (hx _ (by omega)) (fun h=>hl h d (by omega)))

lemma warm (hs:|s.cut.v| ≤ massB s.t.prism (u.D.D s.a)):
     s.beaming (moonF tin s.t.prism) s.cut.v:=
    Amber.occlude hp.born0 _ _ (congrArg (fun a:Rus=>(a.2.1:Coin).v) hp.ru) hs
lemma salutation {k m:ℕ}(e:s.Etude k m)(A:ℕ → ℝ)(x y:ℝ)
    (hs:|s.cut.v| ≤ massB s.t.prism (u.D.D s.a))
    (he:s.addr1≠0→s.VoiceS s.ray.x s.addr1 s.t.coin x)(hy:s.addr1=0→x=1)
    (hr:s.VoiceS m (s.addr3 1) s.t.coin y)
    (hx:∀ i<u.w0.p.T,s.capV≠0→s.VoiceS m (s.catshot i) 0 (A i))(hl:s.capV=0→∀ i<u.w0.p.T,A i=1):
   s.beaming (gemini (k+1) (krod u) u.D.s s.t u.w0.p.T)
                    (s.cut.v*x*y*boost (maxs A u.w0.p.T)) :=
    hp.born0.mult0 (hp.born0.mult0 (hp.born0.mult0 (hp.warm hs) (hp.barre he hy)) (hp.waltz e hr))
                  (Song.Paint.boosted hp.born0 (hp.carmen e A _ hx hl))

lemma lecture {k i m:ℕ}(he:s.ray.t.A.1=Was.atom i)(hA:Was.Flight u.r u.x i k s.ray.x m)
    (hs:|s.cut.v| ≤ massB s.t.prism (u.D.D s.a)):
   s.beaming (moss s.t (k+1) u.r) (s.cut.v*(u.r.P.edge u.x s.ray.x m:ℝ)):=by
   let q:=u.r.P.edge u.x s.ray.x m
   have hz:q ≤ 2:=by unfold q Base.Source.edge; grind
   apply hp.born0.mult0 (hp.warm hs)
   apply occlude hp.born0
   · let g:= (skyG.f u.x s.v).A.1
     change (Coin.ofZ (u.r.P.edge u.x s.ray.x (_-1):ℤ)).v=_
     simp only [Coin.ofv,Int.cast_natCast]
     congr 2
     rw [show Hood.codeE u.r ..=m+1 from ?_]; omega
     change Hood.codeE u.r u.x (skyG.f u.x s.v).A.1 s.ray.x (k+1-1)=m+1
     rw [show skyG.f u.x s.v=s.ray.t from hp.shade0,he,show k+1-1=k from by omega]
     exact (Hood.codePos u.r).2 hA
   · change |(q:ℝ)|  ≤ _
     rw [abs_of_nonneg (by positivity)]
     exact le_trans (by exact_mod_cast hz) (swellB hp.primary.well.1).le
end Good
end Nest
end Rime
end
end ExactDerandomization.Cambria

end

section

namespace ExactDerandomization.Cambria.Rime.Nest
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Terrain Terrain.Bank Glass Glass.Rod
open Arena Fret.Seats Pier Arena.Flash Surf Mica BadgeX
open Fret.Lyric Reed.Lu Arena.Song Arena.Amber Wear Wear.Paper
noncomputable section
open scoped Classical
variable {q w h:ℕ}
variable {u:Line (q:=q) (w:=w) (h:=h)}
variable {s:Nest u}
namespace Good
variable (hp:s.Good)
include hp

lemma valueOld {A:ℝ}{f:Sight}{y}
   (hr:s.VoiceS s.ray.x y (2*s.t.sealR*u.D.D s.a) A)
   (he:f.f u.x s.v=y): s.beaming (past (krod u) s.t f) A:=
   Amber.cast hp.born0 (hp.sell0 hr he hp.grip.stable.ix)
       (Amber.scalingF (x:=s.ray.x) (q:=s.v) (hp.nested hp.grip.stable.ix).1 _) le_rfl

lemma biast (A:Pt)(y:ℝ)(b:Bool)
   (hr:∀ b:Bool,s.VoiceS s.ray.x (s.addr3 (if b then 1 else 2)) (2*s.t.sealR*u.D.D s.a) (Reed.sideq A b))
   (he:s.VoiceS s.ray.x (hole s.addr2.1 (hole 5 0)) (2*s.t.sealR*u.D.D s.a) y):
   s.beaming (bia b s.t (krod u)) (Reed.sideq (A-line y) b):=by
    have hp1(b):s.beaming (past (krod u) s.t (Wear.tone false (if b then 1 else 2))) (Reed.sideq A b):=
        hp.valueOld (hr b) (congrArg (fun (a:Rus)=>hole a.2.2.2.1.1 (hole (if b then 1 else 2) a.2.2.2.1.2)) hp.ru)
    have hp2:s.beaming (past (krod u) s.t (Wear.tone true 5)) y:=
        hp.valueOld he (congrArg (fun a:Rus=>hole a.2.2.2.1.1 (hole 5 0)) hp.ru)
    cases b
    · change s.beaming _ (A.2-0)
      rw [sub_zero]; exact hp1 false
    exact hp.born0.dubs (hp1 true) hp2
lemma knows0:hub u.r=s.ray.host0:=by
    unfold Crew.host0 hub; rw [hp.matches0,hp.arch]

lemma home0: s.home.rite (C0 s) ((hub u.r).garden u.D.s) (title s):=by
    rw [hp.knows0]
    have he:=hp.grip.wreath.2; rw [hp.earning] at he
    exact higher he (le_trans (by omega) (Era.billed ..).1)
              (eras s.t u.r u.D.s (krod u) true (title s)).1
lemma inoculates(b:Bool)(X:ℝ) (h:holding s b X):gross s b X:=
    Iris.parcel (by rw [hp.knows0]; exact hp.grip.wreath.1)
                                hp.home0 h
lemma lame : sailed s (snow (krod u) s.t.inputH) 0:=by
    have ht:= steam (krod u) s.t.inputH hp.born0 (Era.billed u.r).2.2
    have hz :1 ≤ Era.tariff u.r := by have := (Era.billed u.r).1; omega
    apply flex ht hz (eras s.t u.r u.D.s (krod u) true (title s)).1; unfold Nest.T; omega

lemma zen0(b:ℕ): (shapeC b).f s.home.l.x s.home.info=decide (s.optic.1=b):=
     congrArg (fun a:Rus=> decide (a.1.1=b)) hp.ru
lemma help0(b:Bool): (sourceB b).f s.home.l.x s.home.info=decide (s.optic.2=b):=by
   have he:s.diploma.1.2=s.optic.2:=rfl
   cases b
   · change (if (rx.f u.x s.v).1.2 then false else true)=_
     rw [hp.ru,he]; cases s.optic.2 <;> rfl
   change (rx.f u.x s.v).1.2=_
   rw [hp.ru,he]; cases s.optic.2 <;> rfl
lemma stellar (b:Bool)(X:ℝ){f:Lyric}
     (h:f=bia b s.t (krod u)∨ f=gemini (title s) (krod u) u.D.s s.t u.r.w.p.T∨f=moss s.t (title s) u.r)
     (hu:s.beaming f X)(he:capsum s X):
     sailed s (roost (krod u) f s.t.inputH) X:=by
   obtain ⟨hr,hs⟩:=(eras s.t u.r u.D.s (krod u) b (title s)).2 f h
   apply Amber.onQ _ _ _ hp.born0 hu (by have :=(Era.billed u.r);omega) _ hr he
   exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _

lemma torn (hx:title s=0)(b:Bool): gross s b 0:=by
   apply hp.inoculates; unfold holding coast
   dsimp only; rw [ite_eq_left hx]; exact hp.lame
lemma partOld {b X}(hr:title s≠0)(hs:s.optic.1=0)(ht:s.beaming (bia b s.t (krod u)) X)
    (he:capsum s X): gross s b X:=by
   apply hp.inoculates b X
   unfold holding coast; dsimp only; rw [ite_eq_right hr]
   apply Song.pinTrue _ _ (hp.stellar b X (Or.inl rfl) ht he)
   rw [hp.zen0,hs]; rfl

lemma youngNo {b}(hr:title s≠0)(hs:s.optic.1≠0)(ht:s.optic.2≠b):
    gross s b 0:=by
   apply hp.inoculates b 0
   unfold holding coast; dsimp only; rw [ite_eq_right hr]
   refine Song.pinFalse _ ?_ (Song.pinFalse _ ?_ hp.lame)
   · rw [hp.zen0]; simp [hs]
   rw [hp.help0]; simp [ht]
lemma youngYes {b X}(hr:title s≠0)(hs:s.optic.1≠0)(ht:s.optic.2=b)
    (hT : s.optic.1=1 → s.beaming (moss s.t (title s) u.r) X)
    (hA : s.optic.1≠1 → s.beaming (gemini (title s) (krod u) u.D.s s.t u.r.w.p.T) X)
    (he:capsum s X): gross s b X:=by
   apply hp.inoculates b X
   unfold holding coast; dsimp only; rw [ite_eq_right hr]
   refine Song.pinFalse (shapeC 0) (by rw [hp.zen0]; simp [hs]) (Song.pinTrue (sourceB b) (by rw [hp.help0];simp [ht]) ?_)
   · by_cases hv:s.optic.1=1
     · apply Song.pinTrue _ _ (hp.stellar b X (Or.inr (Or.inr rfl)) (hT hv) he)
       rw [hp.zen0]; simp [hv]
     apply Song.pinFalse _ _ (hp.stellar b X (Or.inr (Or.inl rfl)) (hA hv) he)
     rw [hp.zen0]; simp [hv]
omit hp in
lemma shekel {x:ℝ}{p:MintV}(h:Green u.r p)(ht:p=s.t) (he:|x| ≤  massB p.prism (u.D.D s.a)):
   capsum s x:= by
   subst p
   have hr:=h.honest
   exact he.trans (mass_mono (by unfold MintV.tokenH at hr; unfold MintV.inputH; omega) _)
end Good
end
end ExactDerandomization.Cambria.Rime.Nest

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_ConfigurationEvaluation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Uniform configuration, copy-arc, and reward evaluation.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Spring
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod
noncomputable section
open scoped Classical
variable {q w h:ℕ}

namespace Aqua

variable (r:Rock q w h)

section
variable {u:Line (q:=q) (w:=w) (h:=h)}
lemma tank (_:u.Chart) (i:ℕ):
   (u.plotM.stage i).S=range (u.r.P.size u.x*u.w0.p.M^i):=by
    let M:=u.w0.p.M
    have hM:0<M:=by have hp:=u.w0.p.mOK; dsimp only [M]; omega
    induction i with
    | zero=> rw [pow_zero,mul_one]; rfl
    | succ i ih=>
      rw [Scene.mature,Stg.next]
      change copyZone (u.plotM.stage i).p.M (u.plotM.stage i).S=_
      rw [u.plotM.aligned,ih]
      ext j; change j∈copyZone M _↔j∈range (_*M^(i+1))
      rw [member_copy hM,mem_range,mem_range]
      rw [Nat.div_lt_iff_lt_mul hM,pow_succ,mul_assoc]
lemma maxv (e:u.Chart) {i:ℕ}(hi:i ≤ u.B):
    tally u.r u.x i = u.r.P.size u.x *u.r.w.p.M ^ i:=by
   have hs:=e.sc
   have hk : u.w0.p.M ≤ 2^u.w0.p.M:=le_trans (by omega) (exp_big _)
   let m:=u.w0.p.M
   have hh : m^i ≤ (2:ℕ)^(u.w0.ceiling u.B):=le_trans (Nat.pow_le_pow_left hk i) (by
      rw [←pow_mul]
      apply Nat.pow_le_pow_right (by omega)
      unfold Wares.ceiling Wares.density
      have ht:=Nat.mul_le_mul_left m hi
      unfold m at ht;nlinarith)
   unfold tally
   rw [min_eq_right (show m^i ≤ u.n from le_trans hh hs.fuel)]
lemma room (e:u.Chart) {i:ℕ}(hi:i ≤ u.B):
    range (tally u.r u.x i)=(u.plotM.stage i).S:=by rw [tank e,maxv e hi]
end

lemma coinZ : zet.v=zeta:=by norm_num [zet,zeta,At.small,delta,Hie.A,Coin.place,Coin.v]

variable {n:ℕ} [Fact n.Prime]
omit [Fact (Nat.Prime n)] in
lemma priceT {k:ℕ}(h:2^k ≤ n):(dbox n k).v=(rate k)⁻¹:=by simp [dbox,rate,h]
omit [Fact (Nat.Prime n)] in
lemma priceV {k:ℕ}(h:2^k ≤ n):(qua n k).v=rate k:=by rw [Coin.inv0,priceT h, inv_inv]
omit [Fact (Nat.Prime n)] in
lemma pc (k:ℕ):(qq n k).v=pct n k:=by simp [qq,pct] <;> ring_nf
omit [Fact (Nat.Prime n)] in
lemma pureG {a k:ℕ}(h:2^(nar a k) ≤ n): (quo n a k).v=loaded n a k:=by
   have ha:2^a ≤ n:= le_trans (Nat.pow_le_pow_right Nat.zero_lt_two (le_max_left ..)) h
   have hk: 2^k ≤ n:= le_trans (Nat.pow_le_pow_right Nat.zero_lt_two (le_max_right ..)) h
   simp only [quo,Coin.mul0,priceT ha,priceV hk,Coin.inv0,pc]
   unfold loaded nar; ring_nf
omit [Fact (Nat.Prime n)] in
lemma raw (k:ℕ)(h:2^k ≤ n):(rawcoins n k).v=peeler n k:=by
    rw [rawcoins,Coin.mul0,priceV h,Coin.inv0,pc,peeler,div_eq_mul_inv]
omit [Fact (Nat.Prime n)] in
lemma seed (k:ℕ)(h:2^k ≤ n): (sbase n k).v=(2:ℝ)⁻¹*(rate k)⁻¹:=by
    simp [sbase,priceT h]
end Aqua

namespace WindY
lemma nowM : 0<tx:=Fintype.card_pos
variable (r:Rock q w h)
lemma rains (x: Word){l:ℕ}(h:l ≤ r.w.ell*Moon.M r x):
     (shower r x l).v=Env.weight^l:=by
   unfold shower; dsimp only
   have he:=below tx
   have hh: tx^l ≤  2^(planets r x * (r.w.ell*lb tx)):=by
       refine le_trans (Nat.pow_le_pow_left he.le l) ?_
       rw [← pow_mul]
       apply Nat.pow_le_pow_right (by omega)
       refine le_trans (Nat.mul_le_mul_left _ h) ?_
       have ht:Moon.M r x ≤ planets r x:=by unfold planets; omega
       nlinarith [Nat.mul_le_mul_right (r.w.ell*lb tx) ht]
   rw [min_eq_right hh,Coin.inv0,Coin.ofv]
   simp [Env.weight,tx,inv_pow]
lemma careful (l:ℕ):0 ≤ Env.weight^l ∧ Env.weight^l ≤1:=by
    have h:0≤Env.weight:=by unfold Env.weight; positivity
    have hs : 1 ≤ (tx:ℝ) := by exact_mod_cast nowM
    have hv:Env.weight ≤1:=by apply inv_le_one_of_one_le₀ hs
    exact ⟨by positivity,pow_le_one₀ h hv⟩
end WindY

/- environment remap for copy arcs -/
namespace Prism
lemma masked {n M:ℕ} [Fact n.Prime](h:0<M)(he:M<n)(i j:ℕ)(s:Pool n) :
    swap n M i j (Print.issued s)=Print.issued (Est.pane M i j s):=by
   have hs:(M:ZMod n)≠0:=by
     intro hm; have hh:=congrArg ZMod.val hm
     rw [ZMod.val_natCast,Nat.mod_eq_of_lt he,ZMod.val_zero] at hh; omega
   unfold swap Print.issued
   erw [Print.stretchy _ _ _ hs,Print.stretchy _ _ _ hs]
   simp only [pane,replica,dite_eq_right hs]; rfl

end Prism
end
end ExactDerandomization.Spring

end

section

namespace ExactDerandomization.Spring
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain
open Cambria Cambria.Wear Garden Blade Cambria.BadgeX Terrain
noncomputable section
open scoped Classical
variable {q w h:ℕ}

namespace Lily
variable (r:Rock q w h)
attribute [local irreducible] arms RowD.pickA
set_option maxHeartbeats 200000 in
lemma goalF (x a): (poseX r).f x a=pose0 r x a:=rfl

private lemma foreP_choice (v:Tags) (p:MintV) (base:Cog) (b:Bool):
    foreP r v p base (if b then 1 else 2) =
      liftq r (grainq p (Wear.shelf (knob r v)) r (schedule r v) b) := by
    cases b <;> rfl

attribute [local irreducible] bay Lily.poseX
attribute [local irreducible] Lily.recruit Arena.Gate.garden Wear.coast

namespace Service
open Cambria.Rime Rime.Nest Rime.Nest.Good
open Fret.Seats
variable {u:Line (q:=q) (w:=w) (h:=h)} {p:MintV}
namespace Fits
set_option maxHeartbeats 200000
variable {s:Nest u}{v:Fabric u}{i j}(h0:Fits s v i j)
include h0
lemma stow : bay u.r u.x ((Studio.stk u s.a s.ray.x j).info)=s.v:= by
   unfold bay Studio.stk Reed.film info panelx Reed.V
   dsimp only; rw [dec_round]
   rw [h0.good.scores]
   exact congrArg enc h0.book
lemma traced0 : (arms u.r u.x (s.a,j)).1=s.ray.t:=by
    have he:= congrArg (fun a:GridY=>a.2.1) h0.book
    exact he

lemma cupF {qB t c a b}(h:s.home.hear t c qB a b):(prS s j).hear t c (liftq u.r qB) a b:=by
   have hu:(panelx (prS s j) s.v).hear t c qB a b:=h
   apply importD (s:=prS s j) ⟨_,bayK u.r⟩ _ hu
   exact h0.stow
lemma cupG {qB t c a b}(h:s.home.band c t a qB b):(prS s j).band c t a (liftq u.r qB) b:=by
    have hu:(panelx (prS s j) s.v).band c t a qB b:=h
    apply transportD (s:=prS s j) ⟨_,bayK u.r⟩ _ hu
    exact h0.stow
lemma engrave(k): offer u.s.pave u.x (stem s.ray.cage.visN j k)=s.ray.t.priceC k:=by
    have hs:s.ray.cage.visN=v.c 2 i:= congrArg CageQ.visN h0.cageX
    have he:(uphold s.ray.cage.visN).1=2:=by rw [hs,Stone.roleR]
    unfold offer; rw [ite_eq_left (show (uphold s.ray.cage.visN).1=2 from he),h0.yarn,goalF]; unfold pose0
    have hf:pointer s.ray.cage.visN 1=s.a:=by
      rw [hs,Stone.pointing]
      exact congrArg CageQ.dataN h0.cageX |>.symm
    simp only []

    rw [hf]
    rw [h0.traced0]

lemma supplies (base) (hr:Studio.Parcel u s.a (Lily.prog u.r u.v s.t base))(hv:u.smallQ s.a j):
   u.D.swears (post s.a 0 j 0) s.ray.x (title s):=by
    let S:= Studio.stk u s.a s.ray.x j
    have hx:S.rite (C0 s) (foreP u.r u.v s.t base 0) (title s):= by
       have he:=h0.cupF (qB:=(hub u.r).garden u.D.s) h0.good.home0
       rw [foreP] <;> first| exact he | decide
    have hs:=Era.billed u.r
    have ht := (Wear.Paper.eras s.t u.r u.D.s (krod u) true (title s)).1
    exact Studio.echoTicket h0.good.primary (by omega: (0:ℕ) ≤ 5) (by omega) hv
                 (le_trans (le_trans (by omega) hs.1) ht) h0.good.large0 hx hr
lemma portraits(base) (hr:Studio.Parcel u s.a (Lily.prog u.r u.v s.t base))(hv:u.smallQ s.a j):
    u.eye.Flora u.torch.p s.ray.cage.visN j s.ray.x s.ray.outR:= by
    apply h0.good.grip.paths hv _ (h0.engrave _)
    rw [show s.ray.cage.tagop=0 from congrArg CageQ.tagop h0.cageX]
    exact h0.supplies base hr hv
private lemma beams_band (base) (b:Bool) (X:ℝ) (hx:gross s b X):
    (Studio.stk u s.a s.ray.x j).band (C0 s) s.H s.t.inputH
      (foreP u.r u.v s.t base (if b then 1 else 2)) X:=by
    have hs : u.D.s = schedule u.r u.v := rfl
    rw [foreP_choice, ← hs]
    exact h0.cupG (qB:=grainq s.t (krod u) u.r u.D.s b) hx

lemma beams (base) (hr:Studio.Parcel u s.a (Lily.prog u.r u.v s.t base))(hv:u.smallQ s.a j)
     (b:Bool)(X:ℝ)(hx:gross s b X):
   u.D.Voice s.a s.ray.x (hole (if b then 1 else 2) j) (u.D.high s.a) (s.t.inputH*u.D.D s.a) X:=by
    let S:= Studio.stk u s.a s.ray.x j
    let k:= if b then 1 else 2
    have hx': S.band (C0 s) s.H s.t.inputH (foreP u.r u.v s.t base k) X:=
      h0.beams_band base b X hx
    have hs:=Era.billed u.r
    have ht := (Wear.Paper.eras s.t u.r u.D.s (krod u) b (title s)).1
    have he:k ≤ 5:=by unfold k; split<;>omega
    exact Studio.scoreTicket (u := u) (a := s.a) (x := s.ray.x) (i := j) (j := s.t.inputH)
      (c := C0 s) (o := k) (m := 5) (H := s.H) (f := foreP u.r u.v s.t base)
      h0.good.primary he (by omega) hv
      (le_trans (le_trans (by omega) hs.1) ht) h0.good.large0 le_rfl hx' hr
end Fits
end Service
end Lily
end
end ExactDerandomization.Spring

end

section

namespace ExactDerandomization.Spring
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain
open Cambria Cambria.Wear Garden Blade Terrain Terrain.Bank BadgeX
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
namespace Fen
variable (w:Wares)
lemma Kpos:0<w.p.K:=by
   have hs:=w.p.KOK
   have hx:0 < (w.p.T+1:ℝ)/eta delta:=by unfold eta delta Hie.A; positivity
   by_contra! hn; rw [Nat.eq_zero_of_le_zero hn] at hs; push_cast at hs <;> nlinarith

variable (v:Fabric u)
lemma heir (i):enc (owner v i)=v.c 1 i:=rfl
lemma therein (i): (dec (v.c 1 i) : Crt)=owner v i:=by rw [← heir,Wire.eq]
lemma force (b:Bool)(j:ℕ):foreground u.w0 (owner v j) b=(ashes v b).rays :=by
    let a:=v.t
    cases b
    · change (if a.main=true∧(shaped a.tag).1≠4 then {(a.a,0)} else ∅)= (if a.two then {(a.a,0)} else ∅)
      unfold Quest.two
      cases he:a.tag <;> simp [Kind.paired, shaped]
      next b i=> cases b <;> simp
    change _= (a.start u.plotM v.roll v.m).rays
    unfold Quest.start
    let r:=owner v j
    have hp: origin r=(shaped a.tag).1:=rfl
    have hh: greenY r=a.a:=rfl
    have ht: Garden.stageQ r=a.i:=rfl
    have hn:m r=v.m:=rfl
    have hW:(fence r).2.2.1=(shaped a.tag).2:=rfl
    change foreground u.w0 r true=_
    unfold foreground countO asker
    rw [hp,hh,ht,hn,hW]
    cases hq:a.tag
    · cases he:a.i with
      | zero=> simp [shaped]
      | succ i=> simp only [Quest.agency,Quest.fleet,Quest.tray,shaped, Nat.add_sub_cancel,
                         ite_true, if_true, ite_eq_right (by omega:i+1≠0)]
                 rfl
    · simp [shaped,Quest.pipe,Quest.company,Quest.tray]; rfl
    · next b k=> cases b <;> simp [shaped,Quest.pipe,Quest.company,Quest.tray] <;> rfl
    simp [shaped,Quest.pipe,Quest.company,Quest.tray]; rfl

namespace GardenV
lemma oldcap {w:Wares} {d i:ℕ}(hd:0<d)(b:Bool)(hp:lb (enc i)  ≤  passport w*d):
   Pass.sized (Seed.old b i) (Pass.reserve w) d:= by
   let c:=passport w; have hc:50 ≤ c:=by unfold c passport; omega
   have ht (b:Bool) : Pass.sized b c d:=Pass.boo b _ _ (by omega) hd
   have he(a:ℕ)(h:a ≤ 1):Pass.sized a c d:=by
       apply Pass.left _ _ _ (Pass.little _ d hd)
       omega
   let p:Fog:= ((false,(true,0),0,0),false,0)
   have hP: Pass.sized p (4*(4*(4*(4*c)))) d:=by
     have h1:Pass.sized ((true,(0:ℕ)): Rain.Crack) (4*c) d:=Pass.pair hd (by omega) (ht _) (he 0 (by omega))
     have h2:Pass.sized (((0:ℕ),0):Rill.History) (4*c) d:=Pass.pair hd (by omega) (he 0 (by omega)) (he 0 (by omega))
     have h3:= Pass.pair hd (by omega) h1 h2
     have h5:= Pass.pair hd (by omega) (ht false) (he 0 (by omega))
     exact Pass.pair hd (by omega) (Pass.pair hd (by omega) (Pass.left Bool.false _ _ (ht Bool.false) _ (by omega)) h3)
                             (Pass.left _ _ _ h5 _ (by omega))
   have h1 := Pass.pair hd (by omega:2 ≤ c) (show Pass.sized i c d from hp) (he 0 (by omega))
   let k:ℕ:=if b then 0 else 1
   have h3:k  ≤  1:=by unfold k; split<;>omega
   have h2:=Pass.pair hd (by omega)
                        (Pass.left k _ _ (he k h3) (4*c) (by omega)) h1
   exact Pass.left _ _ _ (Pass.pair hd (by omega) (Pass.left _ _ _ h2 _ (by omega)) hP) _
                           (by unfold Pass.reserve; change _ ≤ _*c; omega)
lemma forestLen {w:Wares}{a:Crt}{b:Bool}{r:Ray}(h:r∈foreground w a b):
    r.2  ≤  w.p.M^2+2*w.p.M+2:=by
    unfold foreground at h
    split at h
    · split at h
      · split at h
        · simp only [notMem_empty] at h
        have ht:= mem_range.1 (mem_product.mp h).2; nlinarith
      simp only [mem_union,mem_product,mem_range] at h; grind
    split at h
    · simp only [mem_singleton] at h; rw [h]; dsimp only; omega
    simp only [notMem_empty] at h

set_option maxRecDepth 6000 in
lemma windowN {i:ℕ}(hi:i<Age.L v.m){p:MintV}(he:Green u.r p){s:Seed}(hg:ace u.w0 (owner v i) s):
   enc s < p.rangeN (gap v.m i):=by
   let d:=gap v.m i; let c:=owner v i
   have hd:1  ≤  d:=gap_pos ..
   apply lt_of_lt_of_le (below _) (Nat.pow_le_pow_right (by omega) ?_)
   change lb _ ≤ p.vol*d
   apply le_trans _ (Nat.mul_le_mul_right d ((le_trans (show Pass.reserve u.r.w ≤ 4+Pass.reserve u.r.w by omega) he.power)))
   change Pass.sized s _ d
   rcases hg with h|h|h
   · have hc:s=Seed.along s.2 s.x s.y:=h.1
     exact Eq.mp (congrArg (fun q=>Pass.sized q (Pass.reserve u.w0) d) hc.symm)
          (Pass.lengthC u.w0 (s:=year v) rfl hi (fun q _=>forestLen ‹_›)
                       h.2.2.2 h.2.1.le h.2.2.1.le)
   · obtain ⟨hc,hj,hq⟩:=h
     apply Eq.mp (congrArg (fun q=>Pass.sized q (Pass.reserve u.w0) d) hc.symm) (oldcap (w:=u.w0) (i:=s.x) hd true ?_)
     have hk : (i-1)+1=i:=by change i≠0 at hj; omega
     change s.x < capacity 2 u.w0.p.K (Age.L v.m) _ at hq
     rw [Green.capacityE] at hq
     have hu:gap v.m (Age.g (owner v i)-1)=2*d:=by
        apply Eq.trans (gap_step (i:=i-1) (by omega)) _
        rw [hk]
     rw [hu] at hq
     apply le_trans (modest hq (by unfold CarryE cexpo fexpo; nlinarith))
     have ht:2*CarryE u.w0 ≤ passport u.w0:=by unfold passport; omega
     nlinarith
   obtain ⟨hc,-,-,-,hj⟩:=h
   apply Eq.mp (congrArg (fun q=>Pass.sized q (Pass.reserve u.w0) d) hc.symm) (oldcap (w:=u.w0) (i:=s.x) hd false ?_)
   have hn:= lb_le_inc s.x
   change lb s.x ≤ _
   have hp:10 ≤ passport u.w0:=by unfold passport;omega
   nlinarith
end GardenV

open Census

lemma sauna {b:Bool}{i:ℕ}{z:Arc×ℕ×ℕ}(hz:z∈fanD v i b):
    atmos u.w0 (owner v i) (chenille v b z):=by
    obtain ⟨hx,hb,hc⟩:= show z.1∈area v b i∧ z.2.1< u.w0.p.K ∧ z.2.2<u.w0.p.K from by simpa [fanD] using hz
    have hp : (chenille v b z).fog.first0=b:=rfl
    refine ⟨rfl,hb,hc,?_⟩
    rw [hp,Fen.force]
    exact (grange (year v) rfl b hx).1
lemma skyfell {s:Seed}{i:ℕ}(b:Bool) :
   s∈ (fanD v i b).image (chenille v b) ↔ atmos u.w0 (owner v i) s∧ s.fog.first0=b:=by
    constructor
    · intro h; obtain ⟨v,h1,rfl⟩:=mem_image.1 h
      exact ⟨sauna _ h1,rfl⟩
    rintro ⟨h,rfl⟩
    let a:=greenY (owner v i)
    let M:=m (owner v i)
    let t:=s.fog
    let r:Arc:=(t.ray a,t.slackM M,t.2)
    let w:Arc×ℕ×ℕ:=(r,s.x,s.y)
    obtain ⟨he,hh,hc,hp⟩:=h
    rw [Fen.force] at hp
    have hg : t.habitat u.w0 (year v).key.a (year v).M i (ashes v t.first0).rays:=hp
    obtain ⟨hx,hA,hW⟩:= Fog.totally rfl hg
    have hf:r∈area v t.first0 i:=by
         refine (pat ..).2 ⟨hx,hA,?_⟩
         have he:t.event<Print.rad^(u.w0.ell*t.sig):= hg.2.2.2.2
         change t.event<Print.rad^(u.w0.ell*_); change _^ (u.w0.ell * t.sig)>t.event at he
         have hk : (year v).slack r.2.1=t.sig:=hp.2.2.1
         rwa [hk]
    refine mem_image.2 ⟨w,mem_product.2 ⟨hf,mem_product.2 ⟨mem_range.2 hh,mem_range.2 hc⟩⟩,?_⟩
    change Seed.along _ _ _=s
    rw [show drops (year v) s.fog.first0 w.1=t from hW]; exact he.symm
lemma meadow (b:Bool)(i:ℕ):Set.InjOn (chenille v b) ↑(fanD v i b):=by
    intro x hx y hy he
    obtain ⟨hf,hv,hq⟩:=Seed.along_inj.1 he
    exact Prod.ext ((disjoint0 (w:=u.w0) (year v) rfl b _ i) (mem_product.1 hx).1 (mem_product.1 hy).1 hf) (Prod.ext hv hq)
end Fen

end
end ExactDerandomization.Spring

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_HierarchyEvaluation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Correctness and space bounds of recursive hierarchy evaluation.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Chron
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Good
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
namespace Moon
variable (e:Moon u)
lemma baseD:u.D.D e.a=e.d:=by rw [show e.a=e.v.c 1 _ from rfl,Stone.D]; rfl
namespace Lo
variable {e:Moon u}(he:e.Lo)
include he
lemma ed:e.cageX.Front u:=he.majors.frontI he.s1 _ he.s2
lemma wpaid:u.D.Suite e.a:=he.majors.chart.rent he.ed.pos
end Lo

lemma heap {e:Moon u} (he:e.Lo)(q:Embellish){x}(hx:x∈u.D.P)(b f):
    let s:=e.stash q x b f
    s.ray.Good:=by
   let s:=e.stash q x b f
   apply Era.educated s.ray he.majors.book he.ed he.majors.chart rfl le_rfl hx
   change (dec (enc _):GridY).2.1=_
   rw [Wire.eq]; rfl
lemma cam {e:Moon u}(he:e.Lo)(q:Embellish) (x b f)
   (h:(e.stash q x b f).ray.Arrived):
     (e.stash q x b f).Good:=⟨h,rfl,rfl,rfl,rfl,he.money⟩
lemma loomF {e:Moon u}(he:e.Lo)(q:Embellish)(x b f)
    (h:(e.stash q x b f).Good){j}(hs:Lily.arms u.r u.x (e.a,j)=q):
      Lily.Service.Fits (e.stash q x b f) e.v e.i j:=⟨h,rfl,congrArg (fun q=> ((e.a,q):GridY)) hs,
                                                               he.term.symm⟩

end Moon

namespace Moon
variable (e:Moon u)(x j:ℕ) (g:Coinage)
namespace Spend
variable {e:Moon u} {x j:ℕ} {g:Coinage}
lemma briefly (h:e.Spend x j g):g.verge=(if g.i=0 then none else some (g.i,g.p)):=by
   by_cases he:g.i=0
   · rw [ite_eq_left he]; exact (h.zero0 he).1
   rw [ite_eq_right he]; cases hv:g.verge
   · exact False.elim (he (by unfold Coinage.i; rw [hv]; rfl))
   unfold Coinage.i Coinage.p; rw [hv]; rfl
end Spend
lemma cold (e:Moon u) (s:Nest u)(l:e.Lo){x b f y E i}
    (h:s=e.stash E x b f) (he:s.Good)(hx:Lily.arms u.r u.x (e.a,i)=E)
    (ho:∀ b:Bool, Nest.Good.gross s b (Reed.sideq y b))(hn:title s=0 →  y=0)
    (hz:title s≠0 →  x∈ e.v.S0 ∧ pointE s.ray.outR∈e.v.S1):
    Spend e x i ⟨s.ray.outR,y⟩:=by
   subst s
   have ht:=loomF l E x b f he hx; let s:=e.stash E x b f
   have hv:= he.grip.wreath.1
   have hf : title s=0  →  s.ray.outR=none:=by
         intro ha; cases hX:s.ray.outR <;> try rfl
         next a=> obtain ⟨i,j⟩:=a; obtain ⟨-,k,x,b,m,h1,h2,h3,h4,h5⟩:=spark hX
                  unfold title at ha; rw [hX] at ha; change i=0 at ha; omega
   exact ⟨hv,hz,fun h=>⟨hf h,hn h⟩,fun _=>he.grip.stable.caps _ hv,
            fun hu=>ht.supplies e.base l.hot hu,fun hu=>by
             have hh:=ht.portraits e.base l.hot hu
             change u.eye.Flora u.torch.p e.cageX.visN i x (s.ray.outR) at hh
             by_cases hr:title s=0
             · change u.eye.Flora u.torch.p e.cageX.visN i x (if title s=0 then _ else _)
               rw [hf hr] at hh; rw [ite_eq_left hr]; exact hh
             change u.eye.Flora u.torch.p e.cageX.visN i x (if title s=0 then _ else _); rw [ite_eq_right hr]
             have h2 : s.ray.outR=some (title s,pointE s.ray.outR):=by
                  cases hz:s.ray.outR
                  · exact (hr (by unfold title; rw [hz]; rfl)).elim
                  next a=> unfold title; rw [hz]; rfl
             rw [← h2]; exact hh,
            fun h b=>ht.beams e.base l.hot h b (Reed.sideq y b) (ho b)⟩

lemma dun (e:Moon u){x i:ℕ}(l:e.Lo)(hx:x∈u.D.P)(h:Lily.arms u.r u.x (e.a,i)=bald):
     Spend e x i Coinage.dies:=by
    let s:=e.stash bald x none fun _=>none
    have he0:s.ray.lampQ=false:=by
       change (decide (x<0) && _)=false
       simp
    have he:s.Good:= cam l bald x none _ ⟨heap l _ hx ..,
                fun h=>by change s.ray.lampQ=true at h; simp only [he0,reduceCtorEq] at h,fun _ _ h=>by change s.ray.lampQ=true at h; simp only [he0,reduceCtorEq] at h⟩
    have hp:s.ray.outR=none:= by unfold Crew.outR collect; rw [ite_eq_right (show ¬s.ray.lampQ=true by simp [he0])]
    have hu:title s=0:=by unfold title; rw [hp];rfl
    have hh:=cold e s l (y:=0) (b:=none) rfl he h (fun b=>by cases b <;> exact he.torn hu _) (fun _=>rfl)
                                                               (fun h=> (h hu).elim)
    rw [hp] at hh; exact hh
end Moon
end
end ExactDerandomization.Chron

end

section

namespace ExactDerandomization.Chron
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}

namespace Moon
variable (e:Moon u)
lemma formQ (e:Moon u)(b:Bool)(q:Rill.History):e.tideC b q=
   ((Aqua.tally u.r u.x e.v.t.i,e.v.t.u,e.ny b),q,Print.issued e.v.dye):=by
   unfold tideC HullT.tides ExactDerandomization.Chron.Moon.c owner; simp [kit,Age.env,ny,HullT.determine,greenY,stageQ,params,bitR,fence]
lemma parked (b c:Bool)(x:ℕ): e.played b x (0,0) c=true := by
   unfold played
   unfold Print.touched
   rw [Print.flowed]; rfl
lemma sunny (b x y p):e.walking x y b p=true ↔ e.played b x p true=true ∧ e.played b y p false=true:=
    Print.exactHit ..

lemma zeda (b): e.zone b=retain (e.ny b) (u.plotM.stage e.v.t.i).S e.v.dye.2.1:=by cases b <;> rfl
lemma zedo (e:Moon u):e.v.S0=retain e.v.t.u (u.plotM.stage e.v.t.i).S e.v.dye.1:=rfl

namespace Lo
variable {e:Moon u}(h0:e.Lo)
include h0
lemma zenith : e.v.t.u ≤ u.plotM.roof ∧ ∀ b,e.ny b ≤ u.plotM.roof:=by
   have he:= h0.majors.good.2
   rw [Quest.ready] at he
   refine ⟨by omega, fun b=>?_⟩; cases b <;> unfold ny <;> simp <;> omega

lemma city {s:Surf}(b:Bool)(j:Rill.History) (he:s.1=e.tideC b j) (x:ℕ):
      s.frontC u.n x=true ↔ x∈e.v.S0 ∧ e.played b x j true=true:=by
    unfold Surf.frontC Surf.flareQ Surf.heatC Surf.green Surf.chartQ Surf.days Surf.dye Surf.mx
    rw [he,e.formQ]; dsimp only
    simp only [Bool.and_eq_true,decide_eq_true_eq,← mem_range,e.zedo,
                                      Aqua.room h0.majors.chart h0.majors.good.2.1]
    simp only [ite_true, if_true,Print.issued,Print.shoots]
    unfold retain; rw [mem_filter]; exact (and_assoc ..).symm
omit h0 in
lemma ending {s:Surf}(b:Bool)(j:Rill.History)(he:s.1=e.tideC b j) (x:ℕ)(hp:s.windC x∈ (u.plotM.stage e.v.t.i).S):
      s.finalC u.n x=true ↔ s.windC x∈e.zone b ∧ e.played b (s.windC x) j false=true:=by
    unfold Surf.finalC Surf.flareQ Surf.heatC Surf.green Surf.chartQ Surf.days Surf.dye
    rw [he,e.formQ]; dsimp only
    simp only [Bool.and_eq_true]
    simp only [Bool.false_eq_true,ite_false, if_false, Print.issued,Print.shoots]
    rw [e.zeda]; unfold retain; rw [mem_filter]; simp only [hp,true_and]; rfl

lemma equinox {s:Surf}(b:Bool)(j:Rill.History)(he:s.1=e.tideC b j)
   (h:s.sunset.2.1 ≤ u.n)(hp:s.sunset.2.2 ≤ u.n)
   (ht:j.1 ≤ u.w0.ell*u.limitM)(hv:j.2 ≤ 2^(planets u.r u.x*u.v.e)):
   Era.Spell s u:=by
    have hf:s.days=(e.v.t.u,e.ny b):=by unfold Surf.days; rw [he,e.formQ]
    have hg:s.chartQ=j:=by unfold Surf.chartQ; rw [he,e.formQ]
    have hz:s.dye=Print.issued e.v.dye:=by unfold Surf.dye; rw [he,e.formQ]
    refine ⟨?_,?_,?_,?_,?_,h,hp⟩
    · rw [hf]; exact h0.zenith.1
    · rw [hf]; exact h0.zenith.2 _
    · rw [hg]; exact ht
    · rw [hg]; exact hv
    rw [hz]; exact (Print.boxbound _).le

lemma terra {s:Surf}(h:s.1=e.tideC true (0,0))(hp:s.sunset=(Was.atom 0,1,0)):∀ b,u.wick0.Ok (Mica.cube b s):=by
    have he:1 ≤ u.n:=by have hk:= NeZero.pos u.n;omega
    intro b
    apply Era.overly _ b
    refine h0.equinox true (0,0) h ?_ ?_ (Nat.zero_le _) (Nat.zero_le _)
    · rw [hp]; exact he
    rw [hp]; exact Nat.zero_le _

lemma join {b:Bool} {x:ℕ}(he:x∈e.zone b): x∈e.v.S1:=by
   cases b
   · change x∈e.v.S2 at he
     obtain ⟨ht,hQ⟩:= mem_filter.1 he
     exact mem_filter.2 ⟨ht, contained _ _ h0.majors.good.2.2.2.1 hQ⟩
   exact he
end Lo
lemma armleg (e:ExactDerandomization.Chron.Moon u){q:Seed}(hp:ace u.w0 e.c q):
   Lily.arms u.r u.x (e.a,enc q)= Lily.recruit u.r u.x (e.c,q):=by
    have he :(dec e.a:Crt)=e.c:=therein ..
    unfold Lily.arms; have hh: clean u.w0 (e.a,enc q)=true:=by unfold clean; simp only [Wire.eq,he,decide_eq_true_eq]; exact ⟨trivial,hp⟩
    rw [ite_eq_left hh,he,Wire.eq]

end Moon
end
end ExactDerandomization.Chron

end

section

namespace ExactDerandomization.Chron.Moon
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}

namespace Weather
variable {e:Chron.Moon u}
variable (c:Weather e)
lemma spokenE : RowD.skies u.r u.x e.c c.φ=Print.issued c.arcQ:=by
   let t:=Print.issued e.v.dye
   have h: (dec (Age.env e.c):Issue)=t:=dec_round ..
   unfold RowD.skies
   rw [h,Print.unpacked]
   cases hb:c.b
   · unfold arcQ;
     have hi : (params e.c).2.1=c.d0.u:=by unfold d0 gridR; rw [hb];rfl
     have hh : HullT.determine e.c c.φ.first0=c.d0.a:=by change (if c.b then e.v.t.a else e.v.t.t)=_;
                                                           unfold d0 gridR; rw [hb];rfl
     rw [hi,hh]
   unfold arcQ
   have hi : (params e.c).2.1=c.d0.u:=by unfold d0 gridR; rw [hb];rfl
   have hh : HullT.determine e.c c.φ.first0=c.d0.a:=by change (if c.b then e.v.t.a else e.v.t.t)=_;
                                                         unfold d0 gridR; rw [hb];rfl
   rw [hi,hh]

namespace forced
open Env
variable {c:Weather e}(h0:c.forced)
include h0
lemma house : c.φ.habitat u.w0 e.sE.key.a e.sE.M e.i c.job0.rays∧ c.φ.ray e.sE.key.a=c.raysQ∧
      c.φ.slackM e.sE.M=c.r.2.1:= Census.grange e.sE rfl _ h0.2
lemma step0 : c.raysQ∈ c.job0.rays∧ c.r.2.1∈ e.sE.layers c.raysQ.1 e.i∧
          c.φ.event< Print.rad^c.vol:=by exact (Census.pat ..).1 h0.2
lemma cost0 : e.d ≤ c.φ.sig∧ e.sE.cut c.raysQ.1 ≤ c.φ.sig∧ c.φ.sig < 2*e.d:=by
    have ht:=h0.step0.2.1
    exact ⟨(e.sE.full ht h0.1.s2).1,(e.sE.cheap (mem_Ico.1 ht).2).2.1,(e.sE.full ht h0.1.s2).2⟩
lemma cards : c.spark0+e.d ≤ e.v.m ∧ c.spark0 ≤ e.v.m-e.sE.cut c.raysQ.1:=by
    let y:= c.φ.sig
    have hz:e.d  ≤ y ∧ e.sE.cut c.raysQ.1 ≤ y:= ⟨h0.cost0.1,h0.cost0.2.1⟩
    let i:=c.r.2.1
    have hs:i+1<e.v.m:= (e.sE.cheap (mem_Ico.1 h0.step0.2.1).2).2.2
    have ht:y=e.v.m-(i+1):= rfl
    unfold spark0 Fog.budget
    rw [show c.φ.slackM (m e.c)=i from h0.house.2.2]
    split <;> omega
lemma early0 : c.spark0<e.v.m:=by have :=h0.cards.1; have ht:0< e.d:=Age.gap_pos ..; omega

lemma sigmas : c.φ.tick u.w0  ≤  u.w0.ell*u.limitM:=by
    let y:=c.r.2.1
    have hs : c.φ.sig=e.v.m-(y+1):= rfl
    have hp:=h0.1.majors.good.1
    unfold Fog.tick; rw [hs];gcongr;omega
lemma sphere {s:Surf} (he:s.1=c.hullC)
   (h:s.sunset.2.1 ≤ u.n)(hp:s.sunset.2.2 ≤ u.n): Era.Spell s u:=by
   apply h0.1.equinox _ _ he h hp h0.sigmas
   have ht:= h0.step0.2.2
   have hv : ↑(c.φ.event:ℕ) ≤  2^(planets u.r u.x *u.v.e):=by
      refine le_trans ht.le (le_trans (Nat.pow_le_pow_left (below Print.rad).le _) ?_)
      rw [← pow_mul]; apply Nat.pow_le_pow_right (by omega)
      let l:=lb Print.rad
      have hs : c.vol ≤ u.w0.ell*u.limitM := h0.sigmas
      have he1 : u.limitM ≤ planets u.r u.x:=by unfold planets; change Helix.Moon.M u.r u.x ≤ _; omega
      have hx:u.w0.ell*l  ≤  u.v.e:=by
         have hk:=h0.1.majors.book
         have h1:Pass.reserve u.w0+0 ≤ e.p.vol:=by have ht:(4+Pass.reserve u.w0) ≤ e.p.vol:=hk.saving.power; omega
         have h2:=hk.cost0; unfold Pass.reserve passport at h1; unfold Bank.hx at h2
         have he2 : u.w0.ell * lb Print.rad ≤ passport u.w0:=by unfold passport; nlinarith
         unfold l; unfold passport at he2; omega
      change l*c.vol ≤ _
      nlinarith [Nat.mul_le_mul_left l hs, Nat.mul_le_mul_right u.limitM hx,Nat.mul_le_mul_right u.v.e he1]
   exact hv

lemma stanza : c.α.v=(if c.r.2.2.1 then 1 else -1)* Env.weight^c.vol:=by
   have hv:=WindY.rains u.r u.x h0.sigmas
   unfold α RowD.startF
   change (if c.r.2.2.1 then WindY.shower u.r u.x (c.φ.tick u.w0) else _).v=_
   cases he:c.r.2.2.1
   · simp only [Bool.false_eq_true,ite_false, if_false,Coin.neg0,hv]
     rw [neg_one_mul]; rfl
   simp only [ite_true, if_true,hv];rw [one_mul];rfl
lemma humid (x y:ℕ) :
    c.windP x y = if e.walking x y c.b c.scroll then
        c.α.v * (c.job0.lines c.raysQ).seq c.spark0 c.arcQ x y else 0:=by
   have hr:c.scroll=(e.sE.lam*e.sE.slack c.r.2.1,c.r.2.2.2):=rfl
   unfold windP Census.wind; rw [h0.stanza]
   have hu: c.d0.u=e.v.t.u:=by cases h:c.b <;> simp [d0,gridR,h]; all_goals rfl
   have hv: c.d0.a=e.ny c.b:=by cases h:c.b <;> simp [d0,gridR,h,ny]; all_goals rfl
   have hh : c.spark0=(if c.r.2.2.1 then c.r.2.1+1 else c.r.2.1):=by
        unfold spark0 Fog.budget
        rw [show c.φ.slackM (m e.c)=c.r.2.1 from h0.house.2.2]; rfl
   dsimp only
   rw [hh]; unfold walking arcQ
   rw [hu,hv]; rfl

lemma braid (i j)(hi:i<e.v.Rslots)(hj:j<e.v.Rslots):
    atmos u.w0 e.c (c.lane0 i j):=
    Fen.sauna e.v (i:=e.i) (z:=(c.r,i,j)) (b:=c.b) (mem_product.2
                                   ⟨h0.2,mem_product.2 ⟨mem_range.2 hi,mem_range.2 hj⟩⟩)
lemma itemized (i j)(hi:i<e.v.Rslots)(hj:j<e.v.Rslots):
    Lily.arms u.r u.x (e.a,enc (c.lane0 i j))=RowD.pickA u.r u.x e.c (c.lane0 i j):=by
    rw [armleg e (Or.inl (h0.braid i j hi hj))]; rfl

lemma calm : |c.α.v| ≤ 1:=by
   rw [h0.stanza,abs_mul]
   simp only [abs_of_nonneg (WindY.careful c.vol).1]
   split <;> simpa only [abs_one,abs_neg,one_mul] using (WindY.careful c.vol).2
lemma shareq {k:ℕ} (hf:c.raysQ.1=k)(h:2^nar e.v.t.a k ≤ u.n):
     c.β.v=c.α.v*loaded u.n e.v.t.a k:=by
     unfold α β RowD.scaleB; rw [Coin.mul0]
     rw [show c.φ.ray (Garden.greenY e.c)=c.raysQ from h0.house.2.1,hf]; change _*(Aqua.quo u.n e.v.t.a k).v=_; rw [Aqua.pureG h]
lemma sharesC {k:ℕ}(he:c.raysQ.1=k)(h:2^nar e.v.t.a k ≤ u.n):
     |c.β.v|  ≤  massB 12 e.d:=by
   have hx:= h0.calm
   rw [h0.shareq he h,abs_mul,abs_of_pos (cost_pos ..)]
   apply le_trans (mul_le_mul_of_nonneg_right hx (cost_pos ..).le)
   rw [one_mul]; apply le_trans (burden h)
   have hm:=h0.cost0
   have hz:4*distn e.v.t.a k  ≤  8*e.d:=by
          subst k
          have hv:distn e.v.t.a c.raysQ.1+1 ≤  c.φ.sig:=hm.2.1;omega
   have hl : 4+4*distn e.v.t.a k ≤ 12*e.d:=by have hs:1≤e.d:=gap_pos ..; omega
   rw [show (16:ℝ)=Est.box 4 by norm_num [Est.box],← boxP]; exact box_mono hl
end forced

end Weather

namespace FogX
lemma alleG(M:MintV){u v w z:ℝ}{d:ℕ}(he:1 ≤ d)(hu:|u| ≤ massB 12 d)(hv:|v| ≤ range0 M)
   (hw:|w| ≤ range0 M)(hz:|z| ≤ 1): |u*v*w*z| ≤ massB M.prism d:=by
    have hl:range0 M≤ massB M.coin d:=by unfold range0 massB; apply pow_le_pow_right₀ (by norm_num); nlinarith
    simp only [abs_mul]
    apply le_trans (mul_le_mul (mul_le_mul (mul_le_mul hu (hv.trans hl) (abs_nonneg _) (mass0 ..).le)
                     (hw.trans hl) (abs_nonneg _) (mul_pos (mass0 ..) (mass0 ..)).le) hz (abs_nonneg _) (by positivity))
    rw [mul_one,← mass_mul,← mass_mul]
    exact mass_mono (by unfold MintV.prism; omega) _
end FogX
end
end ExactDerandomization.Chron.Moon

end

section

namespace ExactDerandomization.Chron.Moon.Weather
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Pier
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Chron.Moon u}

namespace Ship
variable (p:Ship e)
namespace Armed
variable {p:Ship e}(hT:p.Armed)
include hT
lemma mom (j:ℕ):u.D.W (p.s.c j 0)+u.D.D e.a ≤ u.D.W e.a:=by
    rw [show e.a=e.v.c 1 _ from rfl,Stone.W,Stone.W,Stone.D]
    exact Age.renewal hT.dawn
lemma here1 :u.D.W p.cage.visN+u.D.D e.a ≤ u.D.W e.a:= hT.mom _
lemma here0 :u.D.W p.src+u.D.D e.a ≤ u.D.W e.a:=hT.mom _
lemma pricey {j:ℕ}(hj:j<p.s.Rslots):u.smallQ p.src j:=by
    have hi:=hT.sturdy.sector.suit.coil; exact hi.awake (hi.size0 _ hj)
lemma tempo {x j:ℕ}(hx:x∈u.D.P)(hj:j<p.s.Rslots):
     u.D.Voice p.src x (hole 1 j) (u.D.high p.src) e.p.coin (p.scholar x j):=by
    have hh:=(hT.sturdy.sector.suit.voices x hx).ready j (hT.pricey hj)
    rw [show u.D.D p.cage.dataN=1 from p.s.ageEnd _ (by decide),mul_one] at hh
    exact hh
lemma stop {x j:ℕ}(hx:x∈u.D.P)(hj:j<p.s.Rslots): |p.scholar x j|≤ Wear.range0 e.p:=by
    obtain ⟨v,hp,hT⟩:=hT.tempo hx hj
    have h:=hp.1; rw [abs_div,abs_of_pos (show 0 < (2:ℝ)^e.p.coin by positivity),div_le_one (show 0 < (2:ℝ)^e.p.coin by positivity)] at h;exact h
end Armed
end Ship

namespace Pale
variable (v:Pale e)

namespace Span
variable {v:Pale e}(h0:v.Span)
include h0
lemma forming {j:ℕ}(hj:j<e.v.Rslots){x:ℕ}(hx:x∈u.D.P):Partner u (v.surf j) e.a x (v.F.f.coversF x j):=by
    let s:=v.surf j
    have ht:= h0.helm.1
    have he:=h0.fin
    have hp:= he.sturdy.sector.suit
    apply Partner.leaf
    · exact Age.cpos _
    · exact ht.pays _ hp.coil.path he.here1
    · exact fun b=> Era.overly (h0.helm.sphere (s:=s) rfl h0.dims.1 h0.dims.2) b
    · exact he.here1
    · have hz:u.D.D s.U.1=1:=v.F.s.ageEnd _ (by decide); rw [show u.D.D (v.surf j).U.1=1 from hz]
      have hX:=ht.wpaid.well.1; omega
    · exact hp.orbit hj hx
    intro i y h; unfold Producer.coversF at h
    split at h
    · next hi=> simp only [Option.some.injEq,Prod.mk.injEq] at h
                rw [←h.2]; exact (h0.esc x j hi).1
    contradiction

/-- Successful captures and their time-independent guard conditions. -/
lemma launch  :
    v.front=true ↔ v.x ∈ e.v.S0∧e.played v.k.b v.x v.k.scroll true=true:=h0.helm.1.city _ _ rfl _
lemma leading {j i:ℕ}(h:v.F.f.awake i j):
    let g:=v.F.f.locate i j
    (v.surf j).finalC u.n g=true ↔ v.crop g∈e.zone v.k.b ∧ e.played v.k.b (v.crop g) v.k.scroll false=true:=
    (Lo.ending (e := e) (s := v.surf j)) _ _ rfl _ (h0.esc i j h).2
omit h0 in
lemma harvest {j k y:ℕ}:
    (v.rest j).ray.outR=some (k,y)↔ v.front=true ∧ ∃ a m, v.b=some (a,m) ∧
      v.F.f.awake m j ∧ k=a+1∧v.crop (v.F.f.locate m j)=y∧ (v.surf j).finalC u.n (v.F.f.locate m j)=true:=by
    let s:=v.surf j
    constructor
    · intro h
      obtain ⟨ht,a,i,b,z,h0,h1,h2,h3,h4⟩:= spark h
      change v.F.f.coversF _ _=_ at h1
      unfold Producer.coversF at h1
      split at h1
      · next hh=>
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        refine ⟨ht,a,i,h0,hh,h2,?_,?_⟩
        · rw [show v.F.f.locate i j=z from h1.2]; exact h3.symm
        rw [show v.F.f.locate i j=z from h1.2]; exact h4
      contradiction
    rintro ⟨hf,a,m,hw,hp,hs,hr,hq⟩
    change collect s u.n v.x v.b _=_
    unfold collect; rw [ite_eq_left (show s.frontC u.n v.x=true from hf),hw]
    dsimp only
    rw [show (v.rest j).ray.exit0 m= v.F.f.coversF m j from rfl]; unfold Producer.coversF
    simp only [ite_eq_left hp]
    rw [ite_eq_left (show s.finalC _ _=true from hq),hs,← hr]; rfl
omit h0 in
lemma mayor {j:ℕ}(h:v.medal j≠0) :
    v.front=true∧∃ a m, v.b=some (a,m) ∧
      v.F.f.awake m j ∧ v.medal j=a+1∧pointE (v.rest j).ray.outR=v.crop (v.F.f.locate m j)∧
                                       (v.surf j).finalC u.n (v.F.f.locate m j)=true:=by
    cases he:(v.rest j).ray.outR
    · exact False.elim (h (by unfold medal title;rw [he];rfl))
    next t=>
      obtain ⟨k,y⟩:=t
      obtain ⟨hp,a,m,hh,hf,hg,hT,hL⟩:= (Pale.Span.harvest (v := v)).1 he
      exact ⟨hp,a,m,hh,hf,by unfold medal title; rw [he]; exact hg, hT.symm,hL⟩
end Span
end Pale
end
end ExactDerandomization.Chron.Moon.Weather

end

section

namespace ExactDerandomization.Chron.Moon.Weather.Pale
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Pier
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Chron.Moon u}
lemma meterB(i x) : ht (boltQ i x)=|x|:=by
    unfold Buf.ht boltQ harvest0.spread; cases i <;> simp
variable (v:Pale e)

namespace Span
variable {v:Pale e}(h0:v.Span)
include h0
lemma fee {j w k}(he:(v.rest j).ray.outR=some (k,w)):
   k≠0 ∧ v.screenP w:=by
    obtain ⟨h,a,m,hb,hc,rfl,ht,hj⟩:=(Pale.Span.harvest (v := v)).mp he
    obtain ⟨hs,hL⟩:=h0.launch.mp h
    obtain ⟨he0,hH⟩:=h0.leading hc|>.mp hj
    subst w
    exact ⟨by omega,hs,he0,(e.sunny ..).2 ⟨hL,hH⟩⟩

lemma upG(y:ℕ):v.goodY (v.crop y) ∧ v.peel (v.crop y)=y:=by
   have hh:=fromrad v.o.2.1 y v.o.2.2 h0.win
   rw [show radix _ _ _ = v.crop y by unfold crop radix;omega] at hh; exact ⟨hh.2,hh.1⟩
omit h0 in
lemma downG(y:ℕ)(h:v.goodY y): v.crop (v.peel y)=y:=by
    unfold crop peel; rw [Nat.add_comm,← show y % v.o.2.1=v.o.2.2 from h]; exact Nat.mod_add_div ..

lemma fizzle {y:ℕ}(h:¬(v.screenP y ∧ v.goodY y)):
    ∀ j,(v.grade0 j).pigment y=0:=by
    intro j; unfold Coinage.pigment; split
    · next hc=>
      change v.medal j≠0∧ pointE (v.rest j).ray.outR=y at hc
      obtain ⟨ht,a,m,hh,hm,hz,hp,hc'⟩:=(Pale.Span.mayor (v := v)) hc.1
      have hv:v.crop (v.F.f.locate m j)=y:=hp.symm.trans hc.2
      have he : (v.rest j).ray.outR=some (a+1,y):=
                        (Pale.Span.harvest (v := v)).mpr ⟨ht,a,m,hh,hm,rfl,hv,hc'⟩
      exact (h ⟨(h0.fee he).2,hv ▸ (h0.upG _).1⟩).elim
    rfl
omit h0 in
lemma haze (h:v.b=none):∀ j, v.medal j=0:=by
    intro j; by_contra hc; obtain ⟨-,a,m,h1,-,-,-,-⟩:=(Pale.Span.mayor (v := v)) hc; rw [h] at h1; contradiction
lemma dueP {y:ℕ} (h:v.screenP y ∧ v.goodY y){k m:ℕ}(hp:v.b=some (k,m))(j:ℕ):
    (v.grade0 j).pigment y=
       if v.F.f.locate m j=v.peel y then boltQ v.k.b (v.prodQ j m) else 0 :=by
   unfold Coinage.pigment
   have hf:v.front=true:= (h0.launch).mpr
                           ⟨h.1.1,((e.sunny ..).1 h.1.2.2).1⟩
   have hg : (v.grade0 j).fired∧ (v.grade0 j).p=y ↔ v.F.f.locate m j=v.peel y∧ v.F.f.awake m j:=by
        constructor
        · intro he; change v.medal j≠0∧ pointE (v.rest j).ray.outR=y at he
          obtain ⟨_,a,l,h1,h2,h3,h4,h5⟩:=(Pale.Span.mayor (v := v)) he.1
          have hh:m=l:=congrArg Prod.snd (Option.some.inj (hp.symm.trans h1))
          subst m
          exact ⟨(h0.upG _).2.symm.trans (congrArg _ (h4.symm.trans he.2)),h2⟩
        rintro ⟨hC,hE⟩
        have hb :v.crop (v.F.f.locate m j)=y:=by rw [hC,(Pale.Span.downG (v := v)) _ h.2]
        have hT:(v.surf j).finalC u.n (v.F.f.locate m j)=true:=by
             apply (h0.leading hE).mpr; rw [hb]; exact ⟨h.1.2.1,((e.sunny ..).1 h.1.2.2).2⟩
        have hv: (v.rest j).ray.outR=some (k+1,y):=(Pale.Span.harvest (v := v)).mpr ⟨hf,k,m,hp,hE,rfl,hb,hT⟩
        change (iris (v.rest j).ray.outR≠0 ∧ pointE (v.rest j).ray.outR=y); rw [hv]; exact ⟨Nat.succ_ne_zero _,rfl⟩
   by_cases hc:v.F.f.locate m j=v.peel y
   · rw [ite_eq_left hc]
     split
     · next hh=>
       have he:= hh.1
       change v.medal j ≠ 0 at he
       change (if v.medal j=0 then _ else _)=_
       rw [ite_eq_right he]; unfold harvest0; rw [hp]; rfl
     next hh=>
       have hp:¬v.F.f.awake m j:= fun k=>hh (hg.mpr ⟨hc,k⟩)
       have hu:v.F.scholar m j=0:=ite_eq_right hp
       unfold prodQ; rw [hu,mul_zero,zero_mul]
       cases v.k.b <;> rfl
   rw [ite_eq_right hc,ite_eq_right (fun h=>hc (hg.mp h).1)]

lemma architect {y}: ∑ j∈range e.v.Rslots,(v.grade0 j).pigment y=v.seekR y:=by
   unfold seekR
   split
   · next h=>
     cases hs:v.b with
     | none=>
       apply sum_eq_zero; intro j hj; apply ite_eq_right; intro hc
       exact hc.1 ((Pale.Span.haze (v := v)) hs j)
     | some r=>
       obtain ⟨k,m⟩:=r
       simp_rw [h0.dueP h hs]
       by_cases he:m∈u.D.P
       · have hf:= h0.fin.sturdy.sector.supply m (v.peel y) he
         unfold till
         rw [← show ∑ j∈range e.v.Rslots,(if v.F.f.locate m j=v.peel y then v.F.scholar m j else 0)=v.F.aimP m (v.peel y) from hf]
         unfold prodQ; simp only [mul_sum,sum_mul]
         have hh(j):v.warm*v.alphaQ m * (if v.F.f.locate m j=v.peel y then v.F.scholar m j else 0)*v.astro m=
                      if v.F.f.locate m j=v.peel y then v.warm*v.alphaQ m*v.F.scholar m j *v.astro m else 0:= by split<;> simp
         simp_rw [hh]
         apply boltLemma _ _ _ (fun x=> v.F.f.locate m x=v.peel y)
       have hf:∀ j,¬v.F.f.awake m j:=by
             intro j hp; exact he ((Fabric.Good.n0 h0.helm.1.majors.chart h0.fin.good)
                                                         (h0.fin.sturdy.sector.light.insured m j hp).1)
       have hu:v.F.aimP m (v.peel y)=0:=by
             by_contra hn
             obtain ⟨i,hi,_⟩:= h0.fin.sturdy.sector.light.defend _ _ hn; exact hf i hi
       unfold till; rw [hu,mul_zero,zero_mul, boltzero _]
       apply sum_eq_zero; intro j hj; split
       · unfold prodQ; rw [show v.F.scholar m j=0 from ite_eq_right (hf j),mul_zero,zero_mul]; exact boltzero _
       rfl
   next hm=> exact sum_eq_zero fun j _=> h0.fizzle hm j
 where
    boltzero (b:Bool): boltQ b 0=0:=by cases b<;> rfl
    boltLemma (M:ℕ)(b:Bool)(A:ℕ → ℝ)(p:ℕ → Prop)[DecidablePred p]:
         ∑ j∈range M,(if p j then boltQ b (A j) else 0)=boltQ b (∑ j∈range M,(if p j then A j else 0)):=by
          classical
          induction M with
          | zero=> simp [boltzero]
          | succ i ih=> rw [sum_range_succ,sum_range_succ,ih]
                        cases b <;> split <;> simp [boltQ,harvest0.spread]
end Span

namespace Kin
variable {v:Pale e}(h0:v.Kin)
include h0
lemma worn {j:ℕ}(hj:j<e.v.Rslots): ht (v.grade0 j).dye  ≤ massB e.p.prism e.d:=by
   have hp:= h0.geography
   have he:= h0.flew j hj; let s:= v.rest j
   change ht (if v.medal j=0 then _ else _ ) ≤ _
   split
   · rw [show ht (0:Pt)=0 by simp [Buf.ht]]; exact (mass0 ..).le
   next h=>
   obtain ⟨hf,a,m,hA,hg,hj0,hL,h2⟩:=(Pale.Span.mayor (v := v)) h
   unfold harvest0; rw [hA]
   change ht (boltQ _ (v.prodQ j m)) ≤_
   rw [meterB]
   obtain ⟨hPa,hC,H⟩:= he.grip.tours a m hf hA
   have hh:= (hPa.ready.swaps _ hPa.holds _ hPa.xem _ _ hC).1
   have hv : |v.astro m| ≤ 1:= by
        have ht:in01 (v.astro m):=rising_mem ..
        rw [abs_of_nonneg ht.1];exact ht.2
   exact FogX.alleG _ (gap_pos ..) h0.paid (h0.fees a m hf hA).1 (hp.fin.stop hh hj) hv

lemma draft {j:ℕ}(hj:j<e.v.Rslots):
     Spend e v.x (enc (v.k.lane0 v.p j)) (v.grade0 j):=by
   have hp:= h0.geography
   have he:= h0.flew j hj; let s:= v.rest j
   have hs:= hp.helm.1
   let t:=(v.grade0 j).dye
   have hz:title s=0→ t=0:=fun h=> ite_eq_left h
   have hT:= h0.worn hj
   refine e.cold s hs (y:=t) (b:=v.b) rfl he (hp.step _ hj) ?_ hz ?_
   · intro b
     by_cases hh:title s=0
     · rw [hz hh]; cases b <;> exact he.torn hh _
     obtain ⟨hf,a,m,hA,hg,hj0,hL,h2⟩:=(Pale.Span.mayor (v := v)) hh
     have hh0: t=boltQ v.k.b (v.prodQ j m):=by
         unfold t grade0; dsimp only; rw [ite_eq_right hh]
         unfold harvest0; rw [hA]; rfl
     rw [hh0]
     have hu :s.optic=(2,v.k.b):=rfl
     by_cases hX : b=v.k.b
     · subst b
       have ht:Reed.sideq (boltQ v.k.b (v.prodQ j m)) v.k.b=v.prodQ j m:=by cases v.k.b <;> rfl
       rw [ht]
       have hR:s.optic.1=2:=congrArg Prod.fst hu
       refine he.youngYes hh (by rw [hR];omega) (congrArg Prod.snd hu)
                    (fun e=>by rw [hR] at e; contradiction) (fun _=>?_) ?_
       · obtain ⟨ha,hb,hh2⟩:=he.grip.tours a m hf hA
         have hA1 :s.Etude a m:= ⟨ha,hb⟩
         have hPA:= h0.fees a m hf hA
         obtain ⟨hU,hV,hQ,hg1⟩:=hPA.2 j hj
         have hz :m∈u.D.P:= (ha.ready.swaps a ha.holds _ ha.xem _ _ hb).1
         rw [show title s=a+1 from hj0]
         apply he.salutation hA1 (fun i=> v.betaQ i m) (v.alphaQ m) _ ?_ hU hV ?_ hQ hg1
         · have h : 12  ≤  s.t.prism:=by unfold MintV.prism;omega
           exact le_trans (e.baseD.symm ▸ h0.paid) (mass_mono h _)
         exact ⟨v.F.src,hole 1 j, rfl,hp.fin.here0,hp.fin.tempo hz hj⟩
       apply Cambria.Rime.Nest.Good.shekel hs.majors.book.saving rfl; rw [show u.D.D s.a=e.d from e.baseD]
       change Buf.ht t ≤ _ at hT
       rw [hh0,meterB] at hT; exact hT
     have ht:Reed.sideq (boltQ v.k.b (v.prodQ j m)) b=0:=by
                            cases hm:v.k.b <;> cases b <;> first|rfl| (exact (hX hm.symm).elim)
     rw [ht]; exact he.youngNo hh (by rw [hu];change 2≠(0:ℕ);decide) (by rw [hu]; exact Ne.symm hX)
   intro h
   obtain ⟨hf,a,m,hA,hg,hj0,hL,h2⟩:=(Pale.Span.mayor (v := v)) h
   refine ⟨(hp.launch.mp hf).1,?_⟩
   change pointE (v.rest j).ray.outR∈_
   rw [hL]; exact hs.join (hp.leading hg|>.mp h2).1
end Kin
end
end ExactDerandomization.Chron.Moon.Weather.Pale

end

section

namespace ExactDerandomization.Chron.Moon.Weather
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Pier Pale
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable (e:Chron.Moon u)

namespace Crude
variable {e:Chron.Moon u}(hc:Crude e){b:Weather e}
include hc
lemma taken (hp:b.forced)(q:Quest)(s:Pool u.n)(he:q.ready u.plotM b.spark0):
   ∃ p:Producer, let v:Fabric u:=⟨q,b.spark0,s⟩
                 Ship.Armed (⟨v,p⟩:Ship e):=by
    let f:Fabric u:=⟨q,b.spark0,s⟩
    have hw:f.Good:=⟨le_trans hp.early0.le hc.lane.majors.good.1,he⟩
    obtain ⟨p,h⟩:=hc.milk f hw hp.cards.1
    exact ⟨p,hw,h,hp.cards.1⟩
lemma caul {x i wM t}(hp:b.forced)(h:i=b.spark0)(he:t.ready u.plotM i)(hz:x∈u.D.P):
     let q:=u.vecL t i 17 0 wM
     u.D.W q+u.D.D e.a ≤ u.D.W e.a ∧
       u.D.Voice q x (hole 1 0) (u.D.high q) 0 (e.v.roll i |>.outV t wM x):=by
     subst i
     dsimp only
     have ht : e.v.roll b.spark0 = forecast u.plotM b.spark0:= vault _ _ hp.early0
     rw [ht]
     refine ⟨?_,hc.span t b.spark0 wM (le_trans hp.early0.le hc.lane.majors.good.1) he hp.cards.1 x hz⟩
     rw [show e.a=e.v.c 1 _ from rfl,Stone.W,Stone.D]
     change Age.W _+_  ≤ _
     rw [vecL,u.rolfe]
     exact Age.renewal hp.cards.1
end Crude

variable {e:Chron.Moon u}
namespace Pale

namespace Span
variable {v:Pale e}(h0:v.Span)
include h0
lemma regionQ {j:ℕ}(_:j<e.v.Rslots):
   (v.rest j).ray.Good:= heap h0.helm.1 _ h0.source ..
lemma simple {i}(hp:v.A=(Was.atom i,0))
    (he:i ≤ u.v.bonus)(hs:∀ a x,v.front=true→(v.b=some (a,x) ↔ a<Era.budget u.r∧ Was.Flight u.r u.x i a v.x x)):
    ∀ j<e.v.Rslots,(v.rest j).Good:=by
   intro j hj
   let s:=v.rest j
   have hw:=h0.helm.1
   apply cam hw
   apply Era.basePort (h0.regionQ hj) hp (Stone.zeroR ..) he
                         (Nat.add_le_add_right hw.majors.book.coinbook 1) hs
   intro b i hs0 ht
   have hf:= (hs b _ hs0).mp ht
   exact h0.forming hj (mem_range.2 (Nat.lt_succ_of_le hf.2.2.1))
lemma listP (hp:v.A=(Was.atom 0,0))(he:v.b=some (0,v.x)):
   ∀ j<e.v.Rslots,(v.rest j).Good:=by
    have hx:v.x ≤ u.n:= Nat.le_of_lt_succ (mem_range.1 h0.source)
    apply h0.simple hp (Nat.zero_le _)
    intro a b _
    unfold Was.Flight
    have ht:0<Era.budget u.r:=Nat.zero_lt_succ _
    rw [he]; simp only [Option.some.injEq,Prod.mk.injEq, ite_true, if_true]; change (0=a ∧ v.x=b) ↔ _∧v.x≤u.n∧b≤u.n∧_; grind
end Span
lemma boostOne (p:Pale e) (i:ℕ) (h:∀ j< u.w0.p.T,p.betaQ j i=1):
   p.astro i=1:=by
    have he : ∀ j≤u.w0.p.T,Nest.Good.maxs (fun j=>p.betaQ j i) j=(if j=0 then 0 else 1):=by
       intro j; induction j with
       | zero=>simp [Nest.Good.maxs]
       | succ j ih=>
         intro hk; rw [Nest.Good.maxs,ih (by omega),h j (by omega),ite_eq_right (show j+1 ≠ 0 by omega)]
         split <;> norm_num
    unfold astro; rw [he _ le_rfl,ite_eq_right (Nat.ne_of_gt u.w0.p.tOK.1)]
    apply rising_top <;>norm_num
lemma windId {p:Pale e}(h:p.o=Crest.postN) (y:ℕ) :p.goodY y ∧ p.peel y=y:=by
    unfold goodY peel; rw [h]; simp []; omega
end Pale

/- Bucket equations sum over endpoint for each first port, then firsts. -/
lemma worth {v:Weather e}(hp:v.forced)(x y:ℕ):
    prize v x y=(if x∈e.v.S0 ∧ y∈e.zone v.b ∧ e.walking x y v.b v.scroll=true then
      boltQ v.b (v.α.v*(v.job0.lines v.raysQ).seq v.spark0 v.arcQ x y) else 0):=by
    have hz:boltQ v.b 0=0:=by cases v.b <;> rfl
    unfold prize; rw [hp.humid]
    split <;> grind

lemma only0(x): Coinage.dies.pigment x=0:=ite_eq_right (fun h=>h.1 rfl)
lemma solace {v:Pale e}(he:v.p=0)(h:v.Kin)
    (hp:∀ i < u.w0.p.K,i≠0→∀ j < u.w0.p.K,Lily.arms u.r u.x (e.a,enc (v.k.lane0 i j))=bald)
    (hq:∀ y,v.seekR y=prize v.k v.x y):
   Carnival v.k v.x (creditD v):=by
    have hE:=h.geography
    constructor
    · intro i hi hz hs
      unfold creditD; split
      · next hh=> rw [hh,←he];exact h.draft hs
      next hh=>exact dun e hE.helm.1 hE.source (hp _ hi hh _ hs)
    · intro i hi j hj
      unfold creditD; split
      · exact h.worn hj
      rw [Coinage.dies]; simp only; rw [show ht (0:Pt)=0 from by simp [Buf.ht]]; positivity
    intro y
    rw [sum_eq_single 0]
    · unfold creditD; simp only [ite_true, if_true,h.geography.architect,hq]
    · intro i _ h; unfold creditD; simp only [ite_eq_right h,only0,sum_const_zero]
    intro hv; have hc:=mem_range.2 (he ▸ hE.pre); exact False.elim (hv hc)

lemma festival {k:Weather e}{p:ℕ → Pale e}{x:ℕ}
     (hs:∀ i, (p i).k=k)(he:∀ i,(p i).x=x)
     (hM:∀ i<u.w0.p.K,(p i).p=i∧ (p i).Kin)
     (hq:∀ y,∑ i∈range u.w0.p.K,(p i).seekR y=prize k x y):
   Carnival k x (fun i j=> (p i).grade0 j):=by
    constructor
    · intro i hi j hj
      rw [← he i,←hs i]
      have hx:=(hM i hi).2.draft hj; rwa [(hM i hi).1] at hx
    · exact fun i hi j hj=> (hM i hi).2.worn hj
    intro y; rw [←hq]; apply sum_congr rfl
    intro i hi; exact (hM i (mem_range.1 hi)).2.geography.architect

end
end ExactDerandomization.Chron.Moon.Weather

end

section

namespace ExactDerandomization.Chron.Moon.Weather
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Pier Pale
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Chron.Moon u}
namespace Single

variable {c:Weather e}{f:Ship e}{a:Coin}

namespace Aim
variable (hS:Aim c f a)
include hS
lemma bears {x:ℕ}(hx:x∈u.D.P): (nave c f a x).Kin:=by
   let v:=nave c f a x; let s:=hS.chart.1
   have hb:v.Span:=by
      have hp:u.D.W 0+u.D.D e.a ≤ u.D.W e.a:= Stone.zeroR ..
      refine ⟨hS.chart,hx,Kpos _,hS.been,fun _=>rfl,?_,?_,(show 0<(1:ℕ) by omega),?_⟩
      · intro j hj; change Lily.arms u.r u.x (e.a,enc (c.lane0 0 j))=v.ash j; rw [hS.via _ (Kpos _) _ hj,ite_eq_left rfl,← hS.season]
        rfl
      · exact ⟨(NeZero.pos u.n),Nat.zero_le _⟩
      intro b j hl
      have hm := (hS.been.sturdy.sector.light.insured _ _ hl).2
      have hi:=Fabric.Good.n1 s.majors.chart hS.been.good hm
      refine ⟨Era.orn s.majors.chart hp hi rfl,?_⟩
      change 1*f.f.locate b j+0∈_
      rw [←hS.per,one_mul,add_zero]
      exact (mem_filter.1 hm).1
   have he:v.A=(Was.atom 0,0):=rfl
   refine ⟨hb,hb.listP rfl rfl,hS.fare,?_⟩
   intro k m hi ht
   have hz(k:ℕ):0≠k → k≥1:=by omega
   refine ⟨by change |(1:ℝ)| ≤ _ ; rw [abs_one]; exact one_le_pow₀ (by norm_num),?_⟩
   intro j _
   exact ⟨fun h=> (h rfl).elim,fun _=>rfl, fun i _ h=> (h rfl).elim,fun _ _ _=>rfl⟩

lemma partake (x y:ℕ):
   (nave c f a x).seekR y=prize c x y:=by
    let v:= nave c f a x
    rw [worth hS.chart, Pale.seekR]
    have he:v.astro x=1:=Pale.boostOne v x (fun _ _=> rfl)
    have hf:= windId (p:=v) rfl y
    by_cases h:v.screenP y
    · rw [ite_eq_left (show v.screenP y ∧ v.goodY y from ⟨h,hf.1⟩),ite_eq_left (show x∈e.v.S0 ∧ y∈e.zone c.b ∧ e.walking x y c.b c.scroll=true from h)]
      change boltQ _ (v.warm*1*f.aimP _ (v.peel y) * v.astro x) = _
      rw [he,hS.ship,hf.2,mul_one,mul_one]
      rfl
    rw [ite_eq_right (fun hz=>h hz.1),ite_eq_right (show ¬(x∈e.v.S0 ∧ y∈e.zone c.b ∧ e.walking x y c.b c.scroll=true) from h)]

lemma festival1 {x:ℕ}(hx:x∈u.D.P) :
     Carnival c x (creditD (nave c f a x)) :=
   solace rfl (hS.bears hx) (fun i hi hh j hj=>by
       exact (hS.via i hi j hj).trans (ite_eq_right hh)) (hS.partake x)

end Aim

lemma companion {c:Weather e}(he:c.forced)(h:c.b=false)(hv:Crude e) (x:ℕ)(hx:x∈u.D.P):
     ∃ f, Carnival c x f :=by
    let q:=e.v.t; let s:=u.plotM; let v:=q.fore
    let b:= c.job0
    have hp:=he.1
    have hh := hp.majors.good.2
    have ho:= he.step0.1
    have ht : c.raysQ∈ (q.companion s e.v.roll).rays:=by
         simpa only [job0,ashes,h,Bool.false_eq_true,ite_false, if_false] using ho
    have hQ:v.ready s c.spark0:=by
        unfold v Quest.fore Quest.ready
        have he2:c.spark0 ≤ e.v.m:= he.early0.le
        change _ ≤ s.height∧_ ≤ _∧ _ ≤ _∧ q.u+_ ≤ s.roof∧q.t+c.spark0 ≤ s.roof∧q.tag.sane s.P q.i q.a
        change q.ready s e.v.m at hh; obtain ⟨h1,h2,h3,h4,h5,h6⟩:=hh; exact ⟨h1,h2,h3,by omega,by omega,h6⟩
    obtain ⟨p,hP⟩:= hv.taken he v c.arcQ hQ
    let f:Ship e:=⟨⟨v,c.spark0,c.arcQ⟩,p⟩
    let A:= Coin.mult c.α Aqua.zet
    have he1:Aim c f A:=by
       refine ⟨he,hP,rfl,rfl,?_,?_,?_⟩
       · rw [show A.v=c.α.v*zeta from by simp [A,Aqua.coinZ],abs_mul]
         have hm:|zeta| ≤ 1:=by norm_num [zeta,At.small,delta,Hie.A]
         apply le_trans (mul_le_mul he.calm hm (abs_nonneg _) (by norm_num))
         simpa only [mul_one] using mass1 12 e.d
       · intro i hi j hj
         have hs : (c.lane0 i j).fog.first0=false:=h
         rw [he.itemized i j hi hj]
         unfold RowD.pickA
         dsimp only; rw [ite_eq_right (show ¬(c.lane0 i j).fog.first0=true from by rw [hs];decide)]
         change (if i=0 then _ else _)=_
         split
         · rw [h, show RowD.skies u.r u.x e.c (c.lane0 i j).fog=Print.issued f.s.dye from c.spokenE]
           rfl
         rfl
       intro x y
       have hu:e.v.roll c.spark0=forecast u.plotM c.spark0:= vault _ _ he.early0
       change c.α.v*_ = A.v*(forecast s c.spark0).outR v c.arcQ x y
       rw [←hu,show A.v=c.α.v*zeta from by simp [A,Aqua.coinZ]]
       unfold job0 ashes
       rw [h]
       change c.α.v*(zeta*_)=_
       rw [mul_assoc]
    exact ⟨_,he1.festival1 hx⟩

end Single
end
end ExactDerandomization.Chron.Moon.Weather

end

section

namespace ExactDerandomization.Chron.Moon.Weather
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Pier Pale Quest
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}

variable {e:Chron.Moon u}
namespace Pore

variable {c:Weather e}{b:Batch}
namespace MillX
variable (hC:MillX c b)
include hC
lemma cash : c.job0 = e.v.t.pipe u.plotM e.v.roll b e.v.m := by
    unfold job0 ashes Quest.start
    rw [hC.way,ite_eq_left rfl]
    obtain ⟨ha,hh|⟨he,hb⟩⟩|⟨ha,hb,hk,j,hj⟩:=hC.M
    · rw [hh]; conv_rhs=> rw [show b=⟨b.pilot,b.count,false⟩ from by cases b;grind]
    · rw [he]; dsimp only; congr <;>grind
    rw [hj]; dsimp only; congr <;> grind
lemma circle : c.raysQ∈e.v.t.company u.plotM b e.v.m:=by
    have hh:=hC.health.step0.1; rw [hC.cash] at hh; exact hh
lemma safe (h:c.raysQ.2<2): c.raysQ.1∈ e.v.t.tray u.plotM e.v.t.i e.v.m:=by
    have he:=hC.circle
    unfold company at he
    rcases mem_union.1 he with hz|hz
    · exact (mem_product.1 hz).1
    split at hz
    · next hc=> have he:c.raysQ=(e.v.t.i,2):=mem_singleton.1 hz;rw [he] at h; omega
    simp only [notMem_empty] at hz
lemma joint (h:c.raysQ.2=1): 0<b.count := by
    have he:=hC.circle
    unfold company at he
    by_contra! hc; rw [ite_eq_left (by omega:b.count=0)] at he
    obtain hm|hm:=mem_union.1 he
    · have ht:=mem_range.1 (mem_product.1 hm).2;omega
    split at hm
    · next hj=> have hw:c.raysQ=(e.v.t.i,2):=mem_singleton.1 hm
                rw [hw] at h; omega
    contradiction
lemma chop(h:2 ≤ c.raysQ.2): c.raysQ.2=2∧ b.trim=true ∧ c.raysQ.1=e.v.t.i :=by
    have he:=hC.circle
    unfold company at he; obtain hm|hm:=mem_union.1 he
    · have hr:=mem_range.1 (mem_product.1 hm).2;split at hr <;>omega
    split at hm
    · next hj=> have hw:c.raysQ=(e.v.t.i,2):=mem_singleton.1 hm
                rw [hw]; exact ⟨rfl,hj,rfl⟩
    contradiction
lemma door (h:c.raysQ.2<2)(p _ : ℕ)(hu:p ≤ e.v.t.u)(hi:e.v.t.i≤p) :
    (binReq e.v.t p c.raysQ.1).ready u.plotM c.spark0:=
     Quest.eddy hC.health.1.majors.good.2 (hC.safe h) hC.health.cards.2 hi hu
lemma spiral (h:c.raysQ.2<2) :
     2^nar e.v.t.a c.raysQ.1 ≤ u.n:=by
    let s:=u.plotM
    have he:= hC.health.1; have hv := he.majors.good.2
    have hp := e.v.t.trayBudget s hv (hC.safe h) hC.health.cards.2
    apply s.fits he.majors.chart.sc
    omega

lemma potC :
    origin e.c≠0 :=by
    change (shaped e.v.t.tag).1 ≠0
    obtain ⟨-,hh|⟨he,_⟩⟩|⟨-,-,-,j,hj⟩:=hC.M
    · rw [hh]; cases b.pilot <;>simp [shaped]
    · rw [he]; exact Nat.ne_of_gt (by change 0<4;omega)
    rw [hj]; exact Nat.ne_of_gt (by change 0<1;omega)
lemma wing(n:ℕ):
   RowD.hinge u.w0 e.c n=bitR (e.v.t.bend b n):=by
    have hP(o:Quest)(b:Batch)(u0 g i z:ℕ)(hw:Befit u.plotM o b):
      RowD.hinge u.w0 (kit i (u0,g) (bitR o) z) n=bitR (o.bend b n):=by
         obtain ⟨j,k,t,v,a,h⟩:=o
         obtain ⟨z,m,l⟩:=b; unfold Befit at hw; dsimp only at hw
         obtain ⟨hl,hr|⟨hr,hs⟩⟩|⟨hl,hs,hx,w,hr⟩:=hw
         · subst a; cases z <;> rfl
         · subst a; subst z; rfl
         subst a; subst z; subst m; rfl
    exact hP e.v.t b e.v.m e.i (1:ℕ) (Age.env e.c) hC.M
omit hC in
lemma beams(b:Bool)(k:ℕ):
    RowD.school e.c k b=bitR (e.v.t.binReq (if b then e.v.t.i else e.v.t.u) k):=rfl

lemma actor (he:c.raysQ.2=0)(hT:Crude e)(x:ℕ)(hx:x∈u.D.P) :
    ∃ f, Carnival c x f:=by
    let k:=c.raysQ.1
    let p:=e.v.t
    let q:=p.binReq p.u k
    have hp:=hC.health.1
    have hh:=hp.majors.good.2
    have h0:c.raysQ.2<2:=by omega
    obtain ⟨f,hf⟩:=hT.taken hC.health q c.arcQ (hC.door h0 p.u 0 le_rfl hh.2.1)
    let v:Ship e:=⟨⟨q,c.spark0,c.arcQ⟩,f⟩
    have hr:= hC.spiral h0
    have HA:Single.Aim c v c.β:=by
      refine ⟨hC.health,hf,rfl,rfl,hC.health.sharesC (k:=k) rfl hr,?_,?_⟩
      · intro i hi j hj
        rw [hC.health.itemized i j hi hj]
        unfold RowD.pickA; dsimp only
        let s:= c.lane0 i j
        have hp:s.fog.first0=true:=hC.way
        have hm:(s.fog.ray (greenY e.c))=c.raysQ:=hC.health.house.2.1
        rw [ite_eq_left hp,ite_eq_right hC.potC,
            ite_eq_left (show s.fog.cell0.2.1=0 from (congrArg Prod.snd hm).trans he),
            show (c.lane0 i j).fog.k (greenY e.c)=k from congrArg Prod.fst hm,
            hC.way]
        change (if i=0 then _ else _)=_
        rw [show RowD.skies u.r u.x e.c (c.lane0 i j).fog=Print.issued c.arcQ from (show RowD.skies u.r u.x e.c (c.lane0 i j).fog=_ from c.spokenE), (Pore.MillX.beams (e := e))]
        rfl
      intro i j
      rw [hC.cash,hC.health.shareq (k:=k) rfl hr]
      have hm:e.v.roll c.spark0=forecast u.plotM c.spark0:= vault _ _ hC.health.early0
      dsimp only [pipe,sign]
      rw [ite_eq_left he]
      change _*(loaded u.n e.v.t.a k*(e.v.roll c.spark0).outR q c.arcQ i j)=_
      rw [hm,mul_assoc]
    exact ⟨_,HA.festival1 hx⟩

lemma lastC (he:2 ≤ c.raysQ.2)(hT:Crude e)(x:ℕ)(hx:x∈u.D.P) :
    ∃ f,Carnival c x f:=by
   let p:=e.v.t
   let i:=p.i
   let n:=max p.a p.i
   let s:=u.plotM
   have hp:=hC.health.1
   have hh:=hp.majors.good.2
   obtain ⟨h1,h2,h3⟩:=hC.chop he
   let q:=p.bend b n
   have hl:= hC.M.count hh
   have hg:= hC.M.pos h2
   have hf: q.ready s c.spark0:= Quest.BendOK hC.M hh hg (le_max_right ..) (by
             have hi0:=hC.health.early0; obtain ⟨_,hv,ht,hb,hw,hQ⟩:=hh
             unfold n p; change _ ≤ u.plotM.roof; omega) hC.health.early0.le
   have hw:2^nar p.a i  ≤ u.n:= s.fits hp.majors.chart.sc (by
            have he := hf.2.2.2.2.1
            change nar p.a i+c.spark0 ≤ _ at he; omega)
   obtain ⟨f,hf⟩:=hT.taken hC.health q c.arcQ hf
   let v:Ship e:=⟨⟨q,c.spark0,c.arcQ⟩,f⟩
   let C:=Coin.neg c.β
   have HA:Single.Aim c v C:=by
      refine ⟨hC.health,hf,rfl,rfl,?_,?_,?_⟩
      · unfold C; rw [Coin.neg0,abs_neg]; exact hC.health.sharesC h3 hw
      · intro i hi j hj
        rw [hC.health.itemized i j hi hj]
        unfold RowD.pickA; dsimp only
        let t:= c.lane0 i j
        have hp:t.fog.first0=true:=hC.way
        have hm:t.fog.ray (greenY e.c)=c.raysQ:=hC.health.house.2.1
        have hi : t.fog.cell0.2.1 =2:=(congrArg Prod.snd hm).trans h1
        rw [ite_eq_left hp,ite_eq_right hC.potC,ite_eq_right (by omega:t.fog.cell0.2.1≠0),ite_eq_right (by omega:t.fog.cell0.2.1≠1),hC.way]
        rw [hC.wing, show RowD.skies u.r u.x e.c (c.lane0 i j).fog=Print.issued c.arcQ from (show RowD.skies u.r u.x e.c (c.lane0 i j).fog=_ from c.spokenE)]; rfl
      intro x y
      rw [hC.cash,show C.v=-c.β.v from Coin.neg0 c.β,hC.health.shareq h3 hw]
      have hm:e.v.roll c.spark0=forecast u.plotM c.spark0:= vault _ _ hC.health.early0
      dsimp only [pipe,sign]
      rw [ite_eq_right (by omega:c.raysQ.2≠0),ite_eq_right (by omega:c.raysQ.2≠1)]
      change _* (-(loaded u.n p.a i*(e.v.roll c.spark0).outR q c.arcQ x y))=_
      rw [hm,mul_neg,neg_mul,mul_assoc]
   exact ⟨_,HA.festival1 hx⟩
end MillX
end Pore
end
end ExactDerandomization.Chron.Moon.Weather

end

section

namespace ExactDerandomization.Chron.Moon.Weather
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Pier Pale Quest
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Chron.Moon u}
namespace Pairing

variable {p t:Ship e} {c:Weather e}{a:Coin}
namespace Union4
variable (hC:Union4 c p t a)
include hC
lemma forms {x i:ℕ}(hx:x∈u.D.P)(hi:i<e.v.Rslots):
   let v:= servants c p t a x i
   v.Kin:=by
   let v:= servants c p t a x i; have hp:=hC.loft.1
   have hc12:= hC.fitp.here0
   have hZ:v.Span:=by
      have hl:u.D.W 0+u.D.D e.a ≤ u.D.W e.a:= Stone.zeroR ..
      refine ⟨hC.loft,hx,hi,hC.fitq,fun _=>rfl,hC.cue x i hi,
                         ⟨(NeZero.pos u.n),Nat.zero_le _⟩,(show (0:ℕ)<1 by decide),?_⟩
      intro k j hf
      have hg := (hC.fitq.sturdy.sector.light.insured k j hf).2
      have hv:= Fabric.Good.n1 hp.majors.chart hC.fitq.good hg
      refine ⟨Era.orn hp.majors.chart hl hv rfl,?_⟩
      change 1*t.f.locate k j+0∈ _
      rw [one_mul, add_zero,←hC.land]
      exact (mem_filter.1 hg).1
   refine ⟨hZ,?_,hC.coin0,?_⟩
   · intro j hj
     apply cam hp
     have H:=hZ.regionQ hj
     refine Era.echoPort H hC.fitp.sturdy hC.front hi rfl
                             hc12 (hC.fitp.mom 12) ?_ ?_ ?_
     · change clim u.w0.p+1  ≤ Era.budget u.r
       unfold Era.budget bootC; change clim u.r.w.p+1 ≤ _; omega
     · intro m j h; change p.f.coversF x i=some (m,j)↔m≠0 ∧ p.f.tag x i=m∧ p.f.locate x i=j
       unfold Producer.coversF Producer.awake
       split
       · next h=> simp only [Option.some.injEq,Prod.mk.injEq]; grind
       next h=> simp only [reduceCtorEq,false_iff]; grind
     intro m b _ hh; change p.f.coversF x i=some _ at hh
     unfold Producer.coversF at hh; split at hh
     · next he=>
                simp only [Option.some.injEq,Prod.mk.injEq] at hh
                have hT := (hC.fitp.sturdy.sector.light.insured _ _ he).2
                have hs:b∈u.D.P:=hh.2 ▸ Fabric.Good.n1 hp.majors.chart hC.fitp.good hT
                exact hZ.forming hj hs
     contradiction
   intro m l h hp
   have hr:= hC.fitp
   refine ⟨hr.stop hx hi,fun j _=>?_⟩
   refine ⟨fun _=>⟨p.src,hole 1 i,rfl,hc12,hr.tempo hx hi⟩,?_,?_,fun h x _=>rfl⟩
   · intro h
     exact False.elim ((Nat.ne_of_gt (Seek.binpos p.src (hole 1 i))) h)
   intro x h hp; exact (hp rfl).elim

lemma royalty(x y:ℕ)(hx:x∈u.D.P) :
     ∑ i∈range u.w0.p.K,(servants c p t a x i).seekR y =prize c x y := by
    let v(i):=servants c p t a x i
    rw [worth hC.loft]
    by_cases he:(v 0).screenP y
    · rw [ite_eq_left (show x∈e.v.S0 ∧ y∈e.zone c.b∧e.walking x y c.b c.scroll=true from he),hC.focus ..]
      let f(k):ℝ:=p.scholar x k*t.aimP (p.f.locate x k) y
      let P:=p.s.S1
      have hm : ∑ j∈P,p.aimP x j*t.aimP j y=∑ i∈range u.w0.p.K,f i:= by
         let S:=range u.w0.p.K
         have hs : ∑ j∈P,p.aimP x j*t.aimP j y=
              ∑ j∈P, ∑ k∈S,(if p.f.locate x k=j then p.scholar x k else 0)*t.aimP j y:=by
            apply sum_congr rfl; intro j hj
            rw [←sum_mul]; exact congrArg (fun a=>a*_) (hC.fitp.sturdy.sector.supply x j hx).symm
         rw [hs,sum_comm]
         apply sum_congr rfl; intro j hj
         let a0:= p.f.locate x j
         rw [sum_eq_single a0]
         · rw [ite_eq_left rfl]
         · intro i _ he; rw [ite_eq_right (Ne.symm he),zero_mul]
         intro ht
         have hh :¬p.f.awake x j:=fun e=>ht (hC.fitp.sturdy.sector.light.insured _ _ e).2
         rw [show p.scholar x j=0 from ite_eq_right hh]; split<;>rw [zero_mul]
      have hu(i): (v i).seekR y=boltQ c.b (a.v*f i):=by
           have hv:(v i).o=Crest.postN:=rfl
           have hp:(v i).screenP y:=he
           unfold Pale.seekR; rw [ite_eq_left ⟨hp,(Pale.windId hv y).1⟩]
           change (match p.f.coversF x i with | none=> _| some (k,w)=> boltQ c.b ((v i).till w y))=_
           unfold Producer.coversF
           by_cases hl:p.f.awake x i
           · rw [ite_eq_left hl]; dsimp only
             have hh: (v i).peel y=y:= (Pale.windId hv y).2
             unfold Pale.till; rw [hh,Pale.boostOne (v i) _ (by intro; intros; rfl)]
             unfold f; rw [mul_one,mul_assoc]; rfl
           rw [ite_eq_right hl]
           unfold f
           rw [show p.scholar x i=0 from ite_eq_right hl]; simp only [zero_mul,mul_zero]; cases c.b <;> rfl
      rw [show ∑ i∈p.s.S1,_ = _ from hm,mul_sum]
      have hL (i:ℕ) : ∑ j∈range i,boltQ c.b (a.v*f j)=boltQ c.b (∑ j∈range i,a.v*f j):=by
           induction i with
           | zero=>simp only [range_zero,sum_empty]; cases c.b <;> rfl
           | succ i ih=> rw [sum_range_succ,sum_range_succ,ih]; cases c.b <;> simp [boltQ,harvest0.spread]
      change ∑ i∈range _,(v i).seekR y=_
      simp_rw [hu]; exact hL _
    rw [ite_eq_right (show ¬ (x∈e.v.S0 ∧ y∈e.zone c.b∧e.walking x y c.b c.scroll=true) from he)]; apply sum_eq_zero; intro i _
    have hh:¬(v i).screenP y:=he
    exact ite_eq_right (fun hx=> hh hx.1)

lemma bills(x:ℕ)(he:x∈u.D.P):
   ∃ f, Carnival c x f:=
   ⟨_,festival (p:=fun i=>servants c p t a x i) (fun _=>rfl) (fun _=>rfl)
                                          (fun _ hi=>⟨rfl,hC.forms he hi⟩)
                                                (fun y=>hC.royalty x y he)⟩

end Union4
end Pairing
end
end ExactDerandomization.Chron.Moon.Weather

end

section

namespace ExactDerandomization.Chron.Moon.Weather.Pore.MillX
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Pier Pale Quest Pairing
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Chron.Moon u}
variable {c:Weather e}{b:Batch}
lemma mix4 (hC:MillX c b)(he:c.raysQ.2=1)(hT:Crude e){x:ℕ}(hx:x∈u.D.P):
    ∃ f, Carnival c x f:=by
   let q:= e.v.t; let k:=c.raysQ.1
   let i:= q.i
   let p:= q.bend b i
   let g:= q.binReq i k
   let A:= c.arcQ
   have hp:= hC.health
   have ha:=hp.1
   have hh:=ha.majors.good.2
   have hz:i+c.spark0  ≤  u.plotM.roof:=by
        have h0:=hp.early0; have ht:=hh.2.1;have hw:=hh.2.2.2.1; unfold i q; omega
   have hP:p.ready u.plotM c.spark0:=Quest.BendOK hC.M hh (hC.joint he) le_rfl hz hp.early0.le
   have hQ:g.ready u.plotM c.spark0:=hC.door (by omega) _ 0 hh.2.1 le_rfl
   obtain ⟨f,hf⟩:= hT.taken hp p (leftP A) hP
   obtain ⟨s,hs⟩:= hT.taken hp g (rightP A) hQ
   let v:Ship e:=⟨⟨p,c.spark0,leftP A⟩,f⟩
   let w:Ship e:=⟨⟨g,c.spark0,rightP A⟩,s⟩
   let a:= Coin.mult c.β (Aqua.rawcoins u.n i)
   have h0:= hC.spiral (by omega)
   have hY:2^i ≤ u.n:= u.plotM.fits ha.majors.chart.sc (by omega)
   have hx':a.v=c.β.v*peeler u.n i:= by unfold a; rw [Coin.mul0,Aqua.raw _ hY]
   have HK:Union4 c v w a:= by
      refine ⟨hp,hf,hs,rfl,rfl,?_,?_,?_⟩
      · rw [hx',abs_mul]
        have ht:=hC.health.sharesC (k:=k) rfl h0
        have he:= Est.spins hY
        rw [abs_of_nonneg he.1]
        exact le_trans (mul_le_mul_of_nonneg_left he.2 (abs_nonneg _)) (by rwa [mul_one])
      · intro x j hj t ht
        rw [hp.itemized _ _ hj ht]
        unfold RowD.pickA; dsimp only
        let r:= c.lane0 j t
        have hm:r.fog.cell0.2.1=1 :=he
        rw [ite_eq_left (show r.fog.first0=true from hC.way),ite_eq_right hC.potC,
             ite_eq_right (show r.fog.cell0.2.1≠0 by omega),ite_eq_left hm,
             show (c.lane0 j t).fog.k (greenY e.c)=k from congrArg Prod.fst hp.house.2.1,(Pore.MillX.beams (e := e))]
        rw [show RowD.skies u.r u.x e.c r.fog=Print.issued A from c.spokenE]
        have hU:RowD.hinge u.r.w e.c (stageQ e.c)=bitR p:=hC.wing _
        rw [hU]

        unfold Pale.ash; rw [show (servants c v w a x j).k.b=true from hC.way]
        rfl
      intro x y
      rw [hC.cash,hx',hp.shareq (k:=k) rfl h0]
      simp only [pipe,sign,ite_eq_right (show c.raysQ.2≠0 by omega),ite_eq_left he]
      have he:= vault (s:=u.plotM) _ _ hp.early0
      let D:= q.plan u.plotM
      change c.α.v*(loaded u.n e.v.t.a k*(peeler u.n i*
        ∑ j∈D.midpoint i c.arcQ,(e.v.roll c.spark0).outR p (leftP c.arcQ) x j*(e.v.roll c.spark0).outR g (rightP c.arcQ) j y))=_
      rw [show e.v.roll c.spark0=_ from he]
      change c.α.v*(loaded u.n e.v.t.a k*(peeler u.n i*∑ j∈v.s.S1,v.aimP x j*w.aimP j y))=_
      ring
   exact HK.bills _ hx
end
end ExactDerandomization.Chron.Moon.Weather.Pore.MillX

end

section

namespace ExactDerandomization.Chron.Moon.Weather
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Pier Pale Quest
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Chron.Moon u}
namespace Royal

namespace Corona
variable {c:Weather e}{f:Ship e}{l i j:ℕ}(h0:Corona c f l i j)
include h0
lemma tokenM : (u.plotM.stage e.v.t.i).S=copyZone (M u) (u.plotM.stage f.s.t.i).S:= by
   obtain ⟨hl,hb⟩:=h0.hop
   rw [←hl, Scene.mature, Stg.next]
   change copyZone _ _=_
   rw [u.plotM.aligned,hb]; rfl
lemma cardK : M u < u.n :=h0.start.1.majors.chart.sc.radix_small
lemma alive {b:ℕ}(hi:b<u.w0.p.T): (detector l b).ready u.plotM f.s.m:=by
   have hx:=h0.fuel.good.2
   unfold Quest.ready at hx
   have hL:=h0.hop.2
   unfold Peek.ready detector
   dsimp only
   exact ⟨by omega,le_rfl,by omega,rfl,hi⟩

omit h0 in
lemma cornea (x z:ℕ): (ratchet c f l i j x).astro z=pick e f l i z:=by
    let v:= ratchet c f l i j x
    unfold pick
    by_cases h:i=0
    · apply Eq.trans (v.boostOne z (by intro j hj; exact ite_eq_left h))
      unfold carrier; rw [ite_eq_left h]
    unfold carrier; rw [ite_eq_right h]
    let r:= fun a=> (e.v.roll f.s.m).outV (detector l a)
    have he(n:ℕ) : Nest.Good.maxs (fun j=>v.betaQ j z) n=Maxer r n f.s.dye z:= by
      induction n with
      | zero=> rfl
      | succ n ih=>exact congrArg₂ max ih (show lace e f l i n z=_ from ite_eq_right h)
    exact congrArg boost (he _)

lemma labour {x:ℕ}(hx:x∈u.D.P): (ratchet c f l i j x).Kin := by
    let v:=ratchet c f l i j x; let m:=M u
    have hg:0 < m:=by have hj:=h0.posI;dsimp only [m];omega
    have hh:=(h0.start.1).majors; let S:= (u.plotM.stage f.s.t.i).S
    have hp:u.D.W 0+u.D.D e.a ≤ u.D.W e.a:= Stone.zeroR ..
    have hZ:v.Span:=by
      refine ⟨h0.start,hx,Kpos _,h0.fuel,fun _=>rfl,?_,?_,h0.posJ,?_⟩
      · intro j hj
        exact (h0.front x 0 (Kpos _) j hj).trans (ite_eq_left rfl)
      · exact ⟨h0.cardK.le,(h0.posJ.trans h0.cardK).le⟩
      intro b k h
      have hz:= (h0.fuel.sturdy.sector.light.insured _ _ h).2
      let y:=f.f.locate b k; have ht:y∈u.D.P:= Fabric.Good.n1 hh.chart h0.fuel.good hz
      have hc : v.crop y=radix m y j:=by unfold crop radix; change m*y+j=j+m*y; omega
      have hy:radix m y j∈ (u.plotM.stage e.v.t.i).S:=by
         rw [h0.tokenM];exact Hie.inside (mem_filter.1 hz).1 h0.posJ
      have hf := Fabric.Good.encs hh.chart hh.good hy
      refine ⟨Era.oust hh.chart hh.book hp ht h0.posJ rfl (mem_range.2 (Nat.lt_succ_of_le hf.le)),?_⟩
      change v.crop y∈_
      rwa [hc]
    refine ⟨hZ,hZ.simple rfl ?_ ?_,h0.fair,?_⟩
    · refine le_trans ?_ hh.book.coinbook
      unfold Was.downX Was.fan bootC; have ht : i<u.r.w.p.M:=h0.posI; unfold Was.radixG;omega
    · intro b y hs
      let p:=v.surf 0
      unfold Was.Flight
      change (if x%m=i then some _ else none)=_ ↔ _∧ x ≤ u.n ∧ y ≤ u.n ∧
                     (if 3+(i+m)=0 then _ else if 3+(i+m)=1∨3+(i+m)=2 then _ else _)
      have he:i < m:=h0.posI
      have hr:x≤u.n:= Nat.le_of_lt_succ (mem_range.1 hx)
      have hq:y%m < m:=Nat.mod_lt _ hg
      have H(y): radix m y i /m=y∧radix m y i%m=i:= fromrad _ _ _ he
      have hE:3+(i+m)-3=i+m:=by omega
      have hW: ¬ ((3+(i+m)=1) ∨ (3+(i+m)=2)):=by omega
      have hQ:¬(3+(i+m)=0):=by omega
      change (if x%m=i then some ((0,x/m):Rill.History) else none)=some (b,y) ↔
                 b<Era.budget u.r ∧ x≤u.n ∧ y≤u.n ∧ if 3+(i+m)=0 then x=y∧b=0 else if 3+(i+m)=1∨3+(i+m)=2 then _ else b=0 ∧ if 3+(i+m)-3 < m then _ else 3+(i+m)-3-m < m∧ x=radix m y (3+(i+m)-3-m)
      simp only [ite_eq_right hQ,ite_eq_right hW,hE,ite_eq_right (by omega: ¬ i+m < m),show i+m-m=i by omega]
      constructor
      · intro hv; split at hv
        · next hw=>
          simp only [Option.some.injEq, Prod.mk.injEq] at hv
          have hy:y ≤ x:=by rw [←hv.2];exact Nat.div_le_self ..
          refine ⟨?_,hr,hy.trans hr,hv.1.symm,he,?_⟩
          · rw [←hv.1]; exact Nat.zero_lt_succ _
          unfold radix; rw [←hv.2,←hw,Nat.mod_add_div]
        contradiction
      rintro ⟨-,hc,hu,hD,hi,hT⟩;rw [hD,hT,(H y).1,(H y).2,ite_eq_left rfl]
    intro b y hs hL; have h1:v.Span:=hZ
    have hc:(if x%m=i then some ((0,x/m):Rill.History) else none)=some (b,y):=hL
    split at hc
    · next hv=>
               simp only [Option.some.injEq,Prod.mk.injEq] at hc
               have hy:y ≤ u.n:=by rw [←hc.2]; exact le_trans (Nat.div_le_self ..)
                                           (Nat.le_of_lt_succ (mem_range.1 hx))
               refine ⟨?_, fun z hz=>⟨?_,fun h=> rfl,?_,?_⟩⟩
               · change |(1:ℝ)| ≤  _
                 rw [abs_one]; exact one_le_pow₀ (by norm_num)
               · intro h; exact (h rfl).elim
               · intro a ha h
                 have hm:i≠0:=fun e=> h (by show (if i=0 then _ else _) = 0;rw [ite_eq_left e])
                 have HE:= h0.pp.caul (wM:=f.s.dye) h0.start h0.momento.symm (h0.alive ha)
                                 (show y∈u.D.P from mem_range.2 (Nat.lt_succ_of_le hy))
                 let s:=v.rest z
                 refine ⟨wreath f l a,hole 1 0,?_,HE.1,?_⟩
                 · unfold Nest.catshot
                   have hk:s.capV=wreath f l 0:=ite_eq_right hm
                   change rate0 (dec s.capV) a=_; rw [hk]
                   unfold wreath vecL clr; rw [dec_round]
                   rfl
                 change u.D.Voice _ _ _ _ _ (lace e f l i a _)
                 unfold lace; rw [ite_eq_right hm]; exact HE.2
               intro h b _
               have hl:i=0:=by
                  change (if i=0 then 0 else _) = 0 at h; split at h; assumption; exact False.elim (Age.cpos _ h)
               exact ite_eq_left hl
    contradiction

lemma royale (x y:ℕ) :(ratchet c f l i j x).seekR y=prize c x y:= by
     let m:= M u
     let v:=ratchet c f l i j x
     rw [worth h0.start]
     unfold Pale.seekR
     by_cases hp:v.screenP y
     · rw [ite_eq_left (show x∈e.v.S0∧ y∈e.zone c.b∧e.walking x y c.b c.scroll=true from hp),h0.shape]
       by_cases hz:v.goodY y
       · rw [ite_eq_left (show v.screenP y∧ v.goodY y from ⟨hp,hz⟩)]
         change (match (if x%m=i then some ((0,x/m):Rill.History)else none) with
                 |none=>_
                 |some (k,w)=>boltQ c.b (v.till w y))=_
         by_cases hc :x%m=i
         · rw [ite_eq_left hc,ite_eq_left (show x%M u=i∧y%M u=j from ⟨hc,hz⟩)]
           change boltQ _ (_*1*_ * v.astro (x/m))=_
           rw [show v.astro (x/m)=pick e f l i (x/m) from (Royal.Corona.cornea (c := c) (f := f) (l := l) (i := i) (j := j) x (x/m)),mul_one];rfl
         rw [ite_eq_right hc,ite_eq_right (show ¬ (x%M u=i∧ y%M u=j) from fun he=>hc he.1)]; cases c.b <;> rfl
       rw [ite_eq_right (fun e=>hz e.2),ite_eq_right (fun e=>hz e.2)]; cases c.b<;> rfl
     rw [ite_eq_right (show ¬(x∈e.v.S0∧ y∈e.zone c.b∧e.walking x y c.b c.scroll=true) from hp),ite_eq_right (fun h=>hp h.1)]
lemma spiral {x:ℕ}(hx:x∈u.D.P):∃ u, Carnival c x u:=by
    let v:=ratchet c f l i j x
    refine ⟨creditD v,solace rfl (h0.labour hx) ?_ (h0.royale x)⟩
    intro b hb hh v hv; exact (h0.front x _ hb _ hv).trans (ite_eq_right hh)
end Corona
end Royal
end
end ExactDerandomization.Chron.Moon.Weather

end

section

namespace ExactDerandomization.Chron.Moon.Weather
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Pier Pale Quest
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable {e:Chron.Moon u}

namespace Royal
lemma roadCrew {c:Weather e}(h:c.forced)(hb:c.b=true)(hc:Crude e)(ht:e.v.t.tag=.chip)
    {x:ℕ} (hx:x∈u.D.P):
    ∃ f, Carnival c x f:=by
    let p:=e.v.t
    let s:=u.plotM
    have he:= h.step0.1
    have hP:c.job0=p.start s e.v.roll e.v.m:=by unfold job0 ashes; rw [hb]; rfl
    cases hI:p.i with
    | zero=> rw [hP] at he
             unfold Quest.start at he; rw [show p.tag=.chip from ht, hI] at he
             exact False.elim ((notMem_empty c.raysQ) he)
    | succ l=>
       have hh:c.job0=p.agency s e.v.roll l e.v.m:=by
                           rw [hP]; unfold Quest.start; rw [show p.tag=.chip from ht,hI]
       let q:=c.raysQ; let m:=s.P.M
       have hf:q∈p.fleet s l e.v.m:= by rw [hh] at he;exact he
       let i:=q.2/m; let j:=q.2%m
       have hp :0 < m:=by have hh:=s.P.mOK; unfold m;omega
       obtain ⟨ha,hW⟩:=mem_product.mp hf
       have hi:i < m:=(Nat.div_lt_iff_lt_mul hp).2 (mem_range.1 hW)
       have hj:j < m:=Nat.mod_lt _ hp
       have ht0 :l≤ q.1+pad s.P:= (mem_filter.1 ha).2
       let u0:=p.briq l j q.1
       have hS:p.ready s e.v.m:= h.1.majors.good.2
       have hk:=h.cards.2
       have hk0:= p.trayBudget s hS ha hk
       have hL: u0.ready s c.spark0:= by
          obtain ⟨hv,hb,he,hD,hR,hF⟩:=hS
          have hm:=h.early0
          exact ⟨show l≤ s.height by omega,show l ≤ p.u by omega,
                  le_max_right ..,show p.u+c.spark0 ≤ s.roof by omega,hk0,ht0,hj⟩
       let E:= pane m i j c.arcQ
       obtain ⟨f,hf⟩:=hc.taken h u0 E hL
       let F:Ship e:= ⟨⟨u0,c.spark0,E⟩,f⟩
       have hr:2^nar p.a q.1 ≤ u.n:=by
           apply s.fits h.1.majors.chart.sc; omega
       have ht1:m<u.n:= h.1.majors.chart.sc.radix_small
       have hg:Corona c F l i j:=by
          refine ⟨h,hc,hi,hj,hf,rfl,⟨hI.symm,rfl⟩,h.sharesC (k:=q.1) rfl hr,?_,?_⟩
          · intro x a ha b hh0
            rw [h.itemized _ _ ha hh0]
            let v:=c.lane0 a b
            unfold RowD.pickA; dsimp only
            have he:origin e.c=0:=by change (shaped _).1=0;rw [ht]; rfl
            have hj:v.fog.first0=true:=hb
            have hD:v.fog.ray (greenY e.c)=q:=h.house.2.1
            rw [ite_eq_left hj,ite_eq_left he]
            change (if a=0 then _ else _)=_
            split
            · rw [show (c.lane0 a b).fog.k (greenY e.c)=q.1 from congrArg Prod.fst hD,show stageQ e.c=l+1 from hI, Nat.add_sub_cancel]
              have hE:Prism.swap u.n m i j (RowD.skies u.r u.x e.c c.φ)=Print.issued E:=
                      (congrArg (Prism.swap u.n m i j) c.spokenE).trans (Prism.masked hp ht1 ..)
              have hr :RowD.coral e.c q.1 j=bitR u0:=by
                   unfold RowD.coral;rw [show stageQ e.c=l+1 from hI,Nat.add_sub_cancel];rfl
              change Crest.twins _ _ b (RowD.coral e.c q.1 j) i j m l u.n (RowD.skies u.r u.x e.c c.φ) c.β=_
              rw [hr]
              unfold Crest.twins
              rw [hE]
              unfold Pale.ash
              rw [show (ratchet c F l i j x).k.b=true from hb]
              rfl
            rfl
          intro x y
          rw [hh,h.shareq (k:=q.1) rfl hr]
          unfold agency; dsimp only
          change _*(loaded u.n p.a q.1 * pep _ _ _ _ _ x y)=_
          unfold pep markM
          have hx:e.v.roll c.spark0 = forecast u.plotM c.spark0:=vault _ _ h.early0
          change _*(_*(if _ then _ else _))=_
          split
          · next ha=>
             rw [ite_eq_left (show x%M u=i∧y%M u=j from ha)]
             unfold honor pick
             let g:=fun r=>carrier s e.v.roll r l i E (x/m)
             change c.α.v*(loaded u.n p.a q.1*((e.v.roll c.spark0).outR u0 E (x/m) (y/m)*g c.spark0))=
               c.α.v*loaded u.n p.a q.1*(forecast s c.spark0).outR u0 E (x/m) (y/m)*g c.spark0
             rw [← show e.v.roll c.spark0=forecast s c.spark0 from hx]; ring
          next ha=> rw [ite_eq_right (show ¬(x%M u=i∧ y%M u=j) from ha)]; ring
       exact hg.spiral hx

end Royal

lemma rally {c:Weather e}(h:c.forced)(hv:Crude e){x:ℕ}(hx:x∈u.D.P):
   ∃ f, Carnival c x f:=by
    cases hB:c.b
    · exact Single.companion h hB hv _ hx
    by_cases he:e.v.t.tag=.chip
    · exact Royal.roadCrew h hB hv he hx
    have hh:∃ b:Batch, Pore.MillX c b:=by
        cases hI:e.v.t.tag
        · contradiction
        · next j=> exact ⟨⟨false,u.plotM.P.T,true⟩,h,hB,Or.inr ⟨rfl,rfl,rfl, j,hI⟩⟩
        · next b k=> exact ⟨⟨b,k,false⟩,h,hB,Or.inl ⟨rfl,Or.inl hI⟩⟩
        next k=> exact ⟨⟨true,k,false⟩,h,hB,Or.inl ⟨rfl,Or.inr ⟨hI,rfl⟩⟩⟩
    obtain ⟨b,hp⟩:=hh
    by_cases ht:c.raysQ.2=0
    · exact hp.actor ht hv x hx
    by_cases hs:c.raysQ.2=1
    · exact hp.mix4 hs hv hx
    exact hp.lastC (by omega) hv x hx

end
end ExactDerandomization.Chron.Moon.Weather

end

section

namespace ExactDerandomization.Chron.Moon
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}

variable (e:ExactDerandomization.Chron.Moon u)

namespace Recent
variable {e:ExactDerandomization.Chron.Moon u}
open Surf Fabric Stem

namespace Ink
variable {l x:ℕ}(q:Ink e l x)

namespace Prints
variable {q:Ink e l x}(hA:q.Prints)
include hA
lemma turn0 (j:ℕ)(hj:j<q.u0.n): retired u.w0 e.c (rear0 j):=by
    refine ⟨rfl,?_,?_⟩
    · change e.i≠0; rw [hA.step]; omega
    change j< e.v.Snum (e.i-1)
    rw [hA.step,Nat.add_sub_cancel]
    exact hA.insight.card0 ▸ hj
lemma board (j:ℕ)(hj:j<q.u0.n):
    Lily.arms u.r u.x (e.a,enc (rear0 j))= word e j:=by
     rw [armleg e (Or.inr (Or.inl (hA.turn0 j hj)))]
     rfl

lemma teeth (a:ℕ): Crest.pastC e.c a=e.v.c a l:=by
    unfold Crest.pastC
    refine congrArg enc (Prod.ext rfl (Prod.ext ?_ rfl))
    exact Prod.ext rfl (by change e.i-1=l;rw [hA.step,Nat.add_sub_cancel])

lemma history (o)(he:Brole o):
   u.D.W (e.v.c o l)+u.D.D e.a ≤ u.D.W e.a ∧ u.D.D (e.v.c o l)=2*u.D.D e.a:=by
   let q:=e.c; have ht:l+1<Age.L e.v.m:= hA.step ▸ hA.east.s2
   change u.D.W _+u.D.D (e.v.c 1 e.i) ≤ u.D.W (e.v.c 1 e.i)∧ u.D.D _=2*u.D.D (e.v.c 1 e.i)
   rw [Stone.W,Stone.W,Stone.D,Stone.D,hA.step]
   refine ⟨Age.oldpay ht (by decide:Brole 1) he,?_⟩
   simp only [slackT,he, (by decide:Brole 1),ite_true, if_true, gap_step ht]

lemma legacy (j)(hj:j<q.u0.n): (q.s j).Good:=by
    let R:= e.v.β l
    let c:=(q.s j).ray
    let s:= c.t
    have hf:s.sunset=(Was.atom 0,1,0):=rfl
    have hg:s.1=e.tideC true (0,0):=rfl
    have hp:=hA.east.majors
    have hh:= heap hA.east (word e j) hA.target (some (0,x)) (fun _=> q.pulse j)
    have h1:u.D.W 0+u.D.D e.a  ≤ u.D.W e.a:= Stone.zeroR e.v 1 e.i
    have ht:x ≤ u.n:= Nat.le_of_lt_succ (mem_range.1 hA.target)
    have hx:Was.Flight u.r u.x 0 0 x x:= by simp [Was.Flight,ht]
    apply cam hA.east
    apply Era.basePort hh rfl h1 (Nat.zero_le _) (Nat.add_le_add_right hp.book.coinbook 1)
    · intro b i hs
      change some ((0,x):Rill.History)=some (b,i)↔_
      unfold Was.Flight; change _↔ b<Era.budget u.r ∧ _
      constructor
      · intro he; have h5:= Option.some.inj he; have h2:b=0:= (congrArg Prod.fst h5).symm; have h3:i=x:=(congrArg Prod.snd h5).symm
        rw [h2,h3]; exact ⟨Nat.zero_lt_succ _,hx⟩
      rintro ⟨_,hl,hu,h⟩; simp only [ite_true, if_true] at h; exact congrArg some (Prod.ext h.2.symm h.1)
    intro b i hs ha
    change some ((0,x):Rill.History)=some _ at ha
    simp only [Option.some.injEq,Prod.mk.injEq] at ha
    obtain ⟨hh2,hh3⟩:=ha; subst i; subst b
    have hz:s.U=(R.visN,j):=by
       change (Crest.pastC e.c 4,j)=_
       rw [hA.teeth 4]
    have h2 :l<Age.L e.v.m:=by have h:=hA.east.s2; rw [hA.step] at h; omega
    have ho:= hp.frontP hA.east.s1 l h2
    have he:=hA.history 4 (by decide)
    apply Partner.leaf
    · change s.U.1≠0
      rw [hz]; exact Age.cpos _
    · change u.wick0.Veil u.torch s.U.1; rw [hz]; exact hA.east.pays _ ho.path he.1
    · exact hA.east.terra hg hf
    · change u.D.W s.U.1+_ ≤ _; rw [hz]; exact he.1
    · change u.D.D s.U.1 ≤ _; rw [hz, show R.visN=e.v.c 4 l from rfl,he.2]; exact le_rfl
    · change u.eye.Flora u.torch.p s.U.1 s.U.2 x (q.pulse j)
      rw [hz]
      have hh':= hA.insight.found.road j (ho.awake (ho.size0 j (show j < e.v.Snum l from hA.insight.card0 ▸ hj)))
      unfold pulse
      by_cases hm:q.u0.live j
      · rw [ite_eq_left hm]; rw [ite_eq_right (show q.u0.tag j≠0 from hm)] at hh'; exact hh'
      rw [ite_eq_right hm]; rwa [ite_eq_left (show q.u0.tag j=0 from by
                        unfold Depot.live at hm;exact not_not.1 hm)] at hh'
    intro i y hy; change (if q.u0.live j then _ else none)=some _ at hy
    split at hy
    · next h=> simp only [Option.some.injEq, Prod.mk.injEq] at hy
               have ht:y∈e.v.S1:= hA.insight.dst ▸ hy.2 ▸ hA.insight.solid.into j h
               exact Era.orn hp.chart h1 (Fabric.Good.n1 hp.chart hp.good ht) hf
    contradiction

lemma harvested (j):
    (q.s j).ray.outR=(if q.u0.live j then some (1,q.u0.pos j) else none):=by
    let s:=(q.s j).ray.t
    have hc:s.1=e.tideC true (0,0):=rfl
    change collect s u.n x _ _=_
    unfold collect
    by_cases hi:q.u0.live j
    · have hp: x∈e.v.S0:=by by_contra! hz; exact hA.insight.kill hz j hi
      have hf:s.frontC u.n x=true:= (hA.east.city true (0,0) hc x).mpr ⟨hp,e.parked true true _⟩
      have he:q.u0.pos j∈e.v.S1:= hA.insight.dst ▸ hA.insight.solid.into j hi
      let y:=q.u0.pos j
      have ht:s.windC y=y:=by change 1*y+0=y; omega
      have h1:s.windC y∈e.zone true:= by rw [ht];exact he
      have h2 := h1
      rw [e.zeda] at h1
      have hv:s.finalC u.n y=true:= ((Lo.ending (e := e)) true (0,0) hc y (mem_filter.1 h1).1).mpr
                                                 ⟨h2,e.parked true false _⟩
      rw [ite_eq_left hi,ite_eq_left hf]; change (match q.pulse j with|none=>none|some (a,y1)=> if s.finalC u.n y1 then some ((0+1,s.windC y1):Rill.History) else none)=some (1,y)
      unfold pulse; rw [ite_eq_left hi]; change (if s.finalC u.n y then _ else none)=_
      rw [ite_eq_left hv,ht]
    have he:q.pulse j=none:=ite_eq_right hi
    rw [ite_eq_right hi]
    split; change (match q.pulse j with|none=>none|some (a,y1)=> if s.finalC u.n y1 then some ((0+1,s.windC y1):Rill.History) else none)=none; rw [he]
    rfl

end Prints
end Ink
end Recent
end
end ExactDerandomization.Chron.Moon

end

section

namespace ExactDerandomization.Chron.Moon
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Was
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable (e:ExactDerandomization.Chron.Moon u)
namespace Local
lemma knows(x i b y:ℕ):
    interim (u:=u) x i=some (b,y) ↔ Flight u.r u.x (i+1) b x y:=by
   unfold interim; dsimp only
   split
   · rename_i h
     let k:= Classical.choose h
     have he: Flight u.r u.x (i+1) k.1 x k.2:= Classical.choose_spec h
     refine ⟨fun e=>?_,fun e=>?_⟩
     · change some k=some _ at e; rw [Option.some.inj e] at he; exact he
     obtain ⟨hk,hz⟩:=fly_pair _ he e
     change some k=some (b,y)
     rw [← hk,←hz]
   next h=> exact iff_of_false (by simp) (fun v=>h ⟨(b,y),v⟩)
lemma seekRead (e:ExactDerandomization.Chron.Moon u) {j}(he:ready e) (h:j<2):
       began e.c (firstG j) := by
   obtain ⟨hi,h1,h2⟩:=he
   refine ⟨rfl,hi,?_,h2,h⟩
   change (shaped e.v.t.tag).1=0
   rw [h1]; rfl
lemma flair (e:ExactDerandomization.Chron.Moon u){j} (he:ready e)(h:j<2):
     Lily.arms u.r u.x (e.a,enc (firstG j))=seed e j:=by
    rw [armleg _ (Or.inr (Or.inr (seekRead e he h)))]; rfl

namespace Ready
variable {e:ExactDerandomization.Chron.Moon u}(h0:e.Lo)(he:ready e)
include h0 he
omit h0 in
lemma home0 : (u.plotM.stage e.v.t.i).S=u.r.P.dom u.x:=by rw [he.2.2]; rfl
lemma truthX (x y:ℕ) : (ashes e.v true).base x y=trueW e x y:=by
    let a:= e.v.t.a
    have hh:2^a≤u.n:=u.plotM.fits h0.majors.chart.sc (h0.zenith.2 true)
    rw [trueW,Aqua.seed _ hh]
    unfold ashes Quest.start
    rw [he.2.1,he.2.2]
    unfold Quest.question
    simp only [he.2.1, he.2.2]
    change (((u.r.P.S u.x x y):ℚ):ℝ)/rate a=_
    unfold Base.Source.S
    push_cast
    change (u.r.P.edge u.x x y:ℝ)/2 / _=_
    ring
omit h0 he in
lemma extentA (e:ExactDerandomization.Chron.Moon u)(l:e.Lo) (ht:e.i=0):
       2*e.v.t.a ≤ e.v.m ∧ e.v.m ≤ 2*e.d:=by
    have h1:=l.s1
    unfold Fabric.activeR onQ at h1
    have he:= of_decide_eq_true h1; change 2*e.v.t.a+_+_ < _ at he
    refine ⟨by omega,?_⟩
    unfold ExactDerandomization.Chron.Moon.d; unfold gap Age.L
    rw [ht,show e.v.m.log2+1-1-0=e.v.m.log2 by omega]
    have ha : e.v.m < 2^(e.v.m.log2+1):=Nat.lt_log2_self; rw [pow_succ] at ha;omega
lemma cash :
   |(Aqua.sbase u.n e.v.t.a).v| ≤ massB (e.p.prism-1) (u.D.D e.a):=by
    let a:=e.v.t.a
    have hh:2^a≤u.n:=u.plotM.fits h0.majors.chart.sc (h0.zenith.2 true)
    rw [Aqua.seed a hh,e.baseD]
    unfold rate
    let d:= e.d
    have hz :4*a ≤ (e.p.prism-1)*d:=by
      have hh:=extentA e h0 he.1
      have hv:20 ≤ e.p.prism:=by unfold MintV.prism; omega
      have ht:4  ≤ e.p.prism-1:=by omega
      exact le_trans (show 4*a  ≤ 4*d by unfold d a; omega) (Nat.mul_le_mul_right d ht)
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) hz)
    rw [abs_of_pos (by positivity)]
    rw [←inv_pow,inv_inv,show 4*a=a*4 by omega,pow_mul]; nlinarith [show 0 ≤ ((2:ℝ)^a)^4 by positivity]
lemma minted (x y:ℕ):
    |trueW e x y|≤ massB e.p.prism (gap e.v.m e.i):=by
    have hp := h0.s2
    let d:= e.d
    have hs:1 ≤ d:=gap_pos ..
    let q:=e.p.prism-1
    have hi:q+1=e.p.prism:=by unfold q MintV.prism; omega
    have hz:0  ≤  massB q d:= (mass0 ..).le
    have ht : (2:ℝ)  ≤ massB 1 d:=by norm_num [massB]; exact_mod_cast le_trans (show 2≤ (d+1) by omega) (exp_big d)
    let W:=u.r.P.edge u.x x y; have hw: W  ≤  2:=by unfold W Base.Source.edge; grind
    unfold trueW; rw [abs_mul]
    change _  ≤ massB e.p.prism d
    rw [← hi,mass_mul]
    apply mul_le_mul
    · change _ ≤ massB _ e.d; rw [←e.baseD]; exact cash h0 he
    · rw [abs_of_nonneg (by positivity)]; apply le_trans _ ht; exact_mod_cast hw
    · exact abs_nonneg _
    exact hz

omit he in
lemma illustrious {x:ℕ}(hx:x∈u.D.P){i:ℕ}(hi:i<2): (ucanon e x i).Good:=by
    let s:=ucanon e x i; let q:=s.ray.t
    have hf:q.sunset=(atom 0,1,0):=rfl
    have hp:=h0.majors
    have hh:= heap h0 (seed e i) hx (interim (u:=u) x i) (fun j=> (some (0,j):Stars))
    have h1:u.D.W 0+u.D.D e.a  ≤ u.D.W e.a:= Stone.zeroR ..
    apply cam h0
    apply Era.basePort hh rfl h1 (le_trans (show i+1 ≤ bootC u.r by unfold bootC; omega) hp.book.coinbook)
                                                             (Nat.add_le_add_right hp.book.coinbook 1)
    · intro b j hs; rw [show (s.ray.entrance=some (b,j)) ↔ _ from knows x i b j]
      refine ⟨fun he=>?_,And.right⟩
      refine ⟨?_,he⟩
      have hL:=he
      unfold Flight at hL
      simp only [Nat.add_one_ne_zero,show (i+1=1∨i+1=2) from by omega,ite_true, if_true] at hL
      have ht:air u.r u.x x j:=hL.2.2.1
      have hz:= (passage _ _ _ _ ht).2; change b<Era.budget u.r
      have hm:b=bright u.r u.x false j x+1:= hL.2.2.2.2
      unfold Era.budget bootC;omega
    intro b j hs ho
    have hT:= (knows x i b j).1 ho; apply Partner.soil rfl; apply Era.orn h0.majors.chart h1 _ hf
    exact mem_range.2 (Nat.lt_succ_of_le hT.2.1)

lemma kindness {x i j:ℕ}(_:x∈u.D.P)(hi:i<2){k} (he1:(sell e x i).verge=some (k,j)):
    x∈ e.v.S0∧ j∈ e.v.S1 ∧ k≠0 ∧ Flight u.r u.x (i+1) (k-1) x j:=by
    let s:=(ucanon e x i).ray.t
    have hf:s.1=e.tideC true (0,0):=rfl
    change (ucanon e x i).ray.outR=some (k,j) at he1
    obtain ⟨hh,b,m,a,n,hr,ht,rfl,hc,hL⟩:=spark he1
    have hn:n=m:=by change some ((0,m):Rill.History)=some _ at ht; exact (congrArg Prod.snd (Option.some.inj ht)).symm
    subst n
    have hk:s.windC m=m:=by change 1*m+0=m; omega
    change j=s.windC m at hc; rw [hk] at hc; subst j
    have hv:=(knows x i b m).1 hr
    have hh0:=hv
    unfold Flight at hh0; simp only [Nat.add_one_ne_zero,show (i+1=1∨i+1=2) from by omega,ite_true, if_true] at hh0
    have hG:= (birth u.r u.x _ _ hh0.2.2.1).2
    have he0:= (((Lo.ending (e := e)) true (0,0) hf m (by rw [hk,home0 he]; exact hG)).mp hL).1
    rw [hk] at he0
    exact ⟨((h0.city true (0,0) hf x).mp hh).1,he0,(by omega),by simpa using hv⟩

lemma crystal {x:ℕ}(hx:x∈u.D.P){i:ℕ}(hi:i<2):
    Spend e x (enc (firstG i)) (sell e x i) ∧
             ht (sell e x i).dye ≤ massB e.p.prism e.d:=by
    let s:=ucanon e x i
    let a:=sell e x i
    have hs:=illustrious h0 hx hi
    have hY :title s ≠0 →∃ k j,title s=k∧s.ray.outR=some (k,j):=by
       intro h; cases hh:s.ray.outR
       · exact False.elim (h (by unfold title; rw [hh];rfl))
       next z=> obtain ⟨k,j⟩:=z; exact ⟨k,j,by unfold title; rw [hh];rfl,rfl⟩
    have hz:title s=0→a.dye=0:=by
       intro h; exact ite_eq_left h
    have hp {k j}(h:title s=k)(hf:s.ray.outR=some (k,j)):
        a.dye=(trueW e x j,0):=by
         have hh:= kindness h0 he hx hi (show (sell e x i).verge = _ from hf)
         change (if title s=0 then _ else _)=_
         rw [ite_eq_right (h.symm ▸ hh.2.2.1),hf]
         rfl
    have hn : ht a.dye ≤ massB e.p.prism e.d:=by
       by_cases hh:title s=0
       · rw [hz hh,show ht (0:Pt)=0 by simp [Buf.ht]]; positivity
       obtain ⟨k,j,h,hf⟩:=hY hh
       rw [hp h hf]
       simpa [Buf.ht] using minted h0 he x j
    refine ⟨?_,hn⟩
    apply cold e s h0 (y:=a.dye) (b:=_) (by rfl) hs (flair e he hi) _ hz
    · intro h
      obtain ⟨k,j,h,hf⟩:=hY h; rw [hf]
      have hh:= kindness h0 he hx hi (show (sell e x i).verge = _ from hf)
      exact ⟨hh.1,hh.2.1⟩
    intro c
    by_cases hh:title s=0
    · rw [hz hh]; cases c <;> exact hs.torn hh ..
    obtain ⟨k,j,h,hf⟩:=hY hh
    have hq:=minted h0 he x j
    rw [hp h hf]; cases c
    · exact hs.youngNo hh (by show 1≠(0:ℕ);omega) Bool.noConfusion
    apply hs.youngYes hh (by show 1≠(0:ℕ);omega) rfl _ (fun h=>False.elim (h rfl))
                  (Cambria.Rime.Nest.Good.shekel h0.majors.book.saving rfl (e.baseD.symm ▸ hq))
    intro _
    have hp := kindness h0 he hx hi (show (sell e x i).verge = _ from hf)
    have hv:title s=k-1+1:=by omega
    rw [hv]
    apply hs.lecture rfl hp.2.2.2
    apply (cash h0 he).trans; exact mass_mono (show e.p.prism-1 ≤ e.p.prism by omega) _
end Ready
end Local
end
end ExactDerandomization.Chron.Moon

end

section

namespace ExactDerandomization.Chron
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Pier Quest ExactDerandomization.Chron.Moon.Weather
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
namespace Moon
variable (e:ExactDerandomization.Chron.Moon u)

lemma basef (b:Bool)(x y) :
    (if x∈e.v.S0 ∧ y∈ e.zone b ∧ e.i=0 then (ashes e.v b).base x y else 0)=Reed.sideq (e.basepart x y) b:=by
   cases b
   · unfold basepart Reed.sideq ashes companion
     simp; split<;>rfl
   unfold basepart
   by_cases h:x∈e.v.S0 ∧ y∈e.zone true∧e.i=0
   · rw [ite_eq_left h]
     split
     · rfl
     next ht=>
       change _ = 0; unfold ashes
       simp only [ite_true, if_true]
       unfold Quest.start
       cases he:e.v.t.tag <;> first | rfl| skip
       next =>
        cases hs:e.v.t.i
        · exact (ht ⟨⟨h.2.2,he,hs⟩,h.1,h.2.1⟩).elim
        rfl
   rw [ite_eq_right h, ite_eq_right (fun h0=> h ⟨h0.2.1,h0.2.2,h0.1.1⟩)]
   rfl

namespace Local.Ready
variable {e:ExactDerandomization.Chron.Moon u}(h0:e.Lo)(he:Local.ready e)
include h0 he
omit he in
lemma remits {x i y:ℕ} (_:x∈u.D.P) (_:i<2)(hh:x∈e.v.S0)(hy:y∈e.v.S1){b:ℕ}
    (h:Was.Flight u.r u.x (i+1) b x y):(sell e x i).verge=some (b+1,y):=by
   let s:=(ucanon e x i).ray.t
   have hf:s.1=e.tideC true (0,0):=rfl
   have hp:s.frontC u.n x=true:= (h0.city true (0,0) hf x).mpr ⟨hh,e.parked ..⟩
   have hs:s.windC y=y:=by change 1*y+0=y;omega
   have hk:s.windC y∈e.zone true:=hs.symm ▸ hy
   have hc:=hk; rw [e.zeda] at hc
   have hz:s.finalC u.n y=true:= ((Lo.ending (e := e)) true (0,0) hf _ (mem_filter.1 hc).1).mpr ⟨hk,e.parked ..⟩
   change collect s u.n x (interim _ i) (fun p=>some (0,p))=_
   unfold collect; rw [ite_eq_left hp,(knows ..).2 h]
   dsimp only; rw [ite_eq_left hz,hs]
lemma taunted {x y j:ℕ}(hx:x∈u.D.P)(hj:j<2) :
    ((sell e x j).fired∧(sell e x j).p=y) ↔
       x∈e.v.S0∧y∈e.v.S1∧∃ b,Was.Flight u.r u.x (j+1) b x y:=by
    let s:=sell e x j
    constructor
    · intro h; change s.fired ∧ s.p=y at h
      have hm:= ((crystal h0 he hx hj).1).briefly
      rw [ite_eq_right h.1,show (sell e x j).p=y from h.2] at hm
      obtain ⟨h1,h2,_,hp⟩:=kindness h0 he hx hj hm
      exact ⟨h1,h2,_,hp⟩
    rintro ⟨h1,h2,b,ha⟩; have hc:= remits h0 hx hj h1 h2 ha
    unfold Coinage.fired Coinage.i Coinage.p; rw [hc]
    exact ⟨Nat.succ_ne_zero _,rfl⟩
lemma total {x:ℕ}(hx:x∈u.D.P)(y):
     ∑ i∈range 2,(sell e x i).pigment y=e.basepart x y:=by
    by_cases hm:x∈e.v.S0 ∧ y∈e.v.S1
    · rw [basepart,ite_eq_left ⟨he,hm⟩,truthX h0 he]
      let p:= u.r.P
      let i:=Was.bright u.r u.x true x y
      have hc: x ≤ u.n∧ y ≤ u.n:=by
         have ht:= (Fabric.Good.n1 h0.majors.chart h0.majors.good hm.2)
         exact ⟨Nat.le_of_lt_succ (mem_range.1 hx),Nat.le_of_lt_succ (mem_range.1 ht)⟩
      by_cases hs:Was.air u.r u.x x y
      · have ht:i<2:= (Was.passage u.r u.x x y hs).1
        rw [sum_eq_single i]
        · have hv:Was.Flight u.r u.x (i+1) (Was.bright u.r u.x false y x +1) x y:=by
                   unfold Was.Flight
                   refine ⟨hc.1,hc.2,?_⟩
                   rw [ite_eq_right (Nat.succ_ne_zero _),ite_eq_left (by omega)]
                   exact ⟨hs,rfl,rfl⟩
          have hg:= (taunted h0 he hx ht (y:=y)).mpr ⟨hm.1,hm.2,_,hv⟩
          unfold Coinage.pigment; rw [ite_eq_left hg]
          change (if _ then _ else _)=_
          change iris (ucanon e x i).ray.outR≠0∧pointE (ucanon e x i).ray.outR=y at hg; rw [ite_eq_right hg.1,hg.2]
        · intro j hj hz
          apply ite_eq_right; intro h
          replace hj:=mem_range.1 hj
          obtain ⟨hx,hy,a,he⟩:= (taunted h0 he hx hj).mp h
          unfold Was.Flight at he
          rw [ite_eq_right (Nat.succ_ne_zero _),ite_eq_left (by omega)] at he
          exact hz (by have hm:= he.2.2.2.1; change j+1=i+1 at hm; omega)
        intro he; exact False.elim (he (mem_range.2 ht))
      rw [show trueW e x y=0 from ?_]
      · apply sum_eq_zero; intro j hj; replace hj:=mem_range.1 hj
        apply ite_eq_right; intro hm
        obtain ⟨_,_,a,he⟩:= (taunted h0 he hx hj).mp hm
        unfold Was.Flight at he
        rw [ite_eq_right (Nat.succ_ne_zero _),ite_eq_left (by omega)] at he; exact hs he.2.2.1
      unfold Was.air at hs; unfold trueW; rw [show _=0 from Nat.eq_zero_of_not_pos hs]; simp
    rw [basepart,ite_eq_right (fun h=>hm h.2)]
    apply sum_eq_zero; intro i hi; apply ite_eq_right; intro h
    obtain ⟨hp,hx,_⟩:= (taunted h0 he hx (mem_range.1 hi)).1 h
    exact hm ⟨hp,hx⟩
end Local.Ready

lemma rains0 (b:Bool)(x y:ℕ):
   let _:= (ashes e.v b)
   Reed.sideq ((e.v.marathon x).inc e.i y) b=
       Reed.sideq (basepart e x y) b + ∑ i∈area e.v b e.i,Reed.sideq
                                                      (prize (⟨b,i⟩:Weather e) x y) b :=by
    intro q
    let d:= gridR e.v b
    let P:=area e.v b e.i
    have hz:Reed.sideq ((e.v.marathon x).inc e.i y) b=q.bundle e.sE d e.i e.v.dye x y:= by
          cases b <;> rfl
    have hl(x:ℝ):Reed.sideq (Weather.Pale.boltQ b x) b=x:=by cases b<;>rfl
    have hb:Reed.sideq 0 b=0:=by cases b <;> rfl
    have hp: ∀ i:Census.Arc, Reed.sideq (prize (⟨b,i⟩:Weather e) x y) b =
                 if x∈e.v.S0 ∧ y∈ e.zone b then Census.wind e.sE q d e.v.dye x y i else 0:=by
       intro i; unfold prize; split
       · exact hl _
       exact hb
    rw [hz,← basef e b]
    simp_rw [hp]
    unfold Flame.bundle
    rw [Census.humid]
    by_cases h:x∈ e.v.S0∧y∈ e.zone b
    · have hr:x∈src d.S d.u e.v.dye∧y∈dst d.S d.a e.v.dye:=by cases b <;> exact h
      have h1:x∈e.v.S0:=h.1; have h2:=h.2
      rw [ite_eq_left hr]; simp only [h1,h2,true_and,ite_true, if_true]
      exact add_comm _ _
    have hh : ¬(x∈src d.S d.u e.v.dye∧y∈dst d.S d.a e.v.dye):=by cases b <;> exact h
    have he:¬(x∈e.v.S0∧y∈e.zone b ∧ e.i=0):=fun p=> h ⟨p.1,p.2.1⟩
    simp only [ite_eq_right h,ite_eq_right hh,ite_eq_right he,sum_const_zero,add_zero]
end Moon
end
end ExactDerandomization.Chron

end

section

namespace ExactDerandomization.Chron.Moon
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Fabric Stem
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable (e:ExactDerandomization.Chron.Moon u)

namespace Recent.Ink
variable {e:ExactDerandomization.Chron.Moon u} {l x:ℕ} (q:Ink e l x)
namespace Prints
variable {q:Ink e l x}(hA:q.Prints)
include hA

lemma existent (j:ℕ): title (q.s j)=(if q.u0.live j then 1 else 0):=by rw [title,hA.harvested]; split <;> rfl

lemma teach (j:ℕ)(hj:j<q.u0.n):Spend e x (enc (rear0 j)) (q.turns j):=by
    let s:=q.s j
    let m:=e.i
    let p:=q.u0
    let u0:=e.p
    let v:=s.diploma
    let t:=2*u0.sealR
    have h1:=hA.east
    have hr:=hA.history 3 (by decide)
    let w:= e.v.β l
    have hx:= hA.east.majors.frontP hA.east.s1 l (by have :=h1.s2;have:=hA.step;omega)
    have he:=hx.awake (hx.size0 _ (hA.insight.card0 ▸ hj))
    have hg:w.dataN=s.addr2.1:=(hA.teeth 3).symm
    have hn:s.addr2.2=j:=rfl
    have hS:s.Good:=hA.legacy j hj
    have hI:= hA.insight
    have hd:u.D.D w.dataN= 2*u.D.D s.a:= hr.2
    have hp:e.p.sealR*u.D.D w.dataN=t*u.D.D s.a:=by rw [hd]; unfold t u0;ring
    let b:Pt:=q.diffq j
    have hz:title s=0→b=0:=by
       intro h
       have hm:¬q.u0.live j:=by
            rw [show title s=_ from hA.existent j] at h
            intro ht; rw [ite_eq_left ht] at h; omega
       unfold b diffq Depot.qpoint; simp [hm]
    apply e.cold s hA.east (b:=_) (by rfl) hS (hA.board j hj) _ hz
    · intro h
      have hl:q.u0.live j:=by
           rw [show title s=_ from hA.existent j] at h
           split at h
           · assumption
           contradiction
      have hz:x∈e.v.S0:=by by_contra! hs; exact hA.insight.kill hs j hl
      refine ⟨hz,?_⟩
      change pointE (q.s j).ray.outR∈ _
      rw [hA.harvested,ite_eq_left hl]
      exact hA.insight.dst ▸ hA.insight.solid.into j hl
    intro B

    by_cases hb:title s=0
    · rw [hz hb,show Reed.sideq 0 B=0 by cases B <;> rfl]
      exact hS.torn hb _
    have ht(B:Bool) : s.VoiceS s.ray.x (s.addr3 (if B then 1 else 2))
            (t*u.D.D s.a) (Reed.sideq (q.u0.qpoint j) B):=by
       refine ⟨w.dataN,hole (if B then 1 else 2) j,by rw [addr3,hg,hn],hr.1,?_⟩
       exact hp ▸ (hI.hue B).ready _ he
    have hZ:s.VoiceS s.ray.x (hole s.addr2.1 (hole 5 0))
          (t*u.D.D s.a) q.u0.y.base:= by rw [←hg]; exact ⟨w.dataN,_,rfl,hr.1,hp ▸ hI.at0⟩
    apply hS.partOld hb rfl (hS.biast _ _ B ht hZ)
    let C:= massB t (u.D.D s.a)
    have hw0(f:ℕ)(A:ℝ)(hr:s.VoiceS s.ray.x f (t*u.D.D s.a) A):|A|≤C:=by
        obtain ⟨b,i,ht,hc,w,hz,hq⟩:=hr

        have hv:= hz.1
        rw [abs_div,abs_of_pos (show 0 < (2:ℝ)^(t*u.D.D s.a) by positivity),div_le_one (show 0 < (2:ℝ)^(t*u.D.D s.a) by positivity)] at hv; exact hv
    let d:=u.D.D s.a
    have hh: |Reed.sideq b B| ≤ C+C:=by
          have h:=hw0 _ _ (ht B)
          have hx:=hw0 _ _ hZ
          unfold b diffq
          cases B
          · change |(q.u0.qpoint j).2-0|  ≤  _
            rw [sub_zero]; change |(q.u0.qpoint j).2|≤ C at h; linarith [abs_nonneg (q.u0.qpoint j).2]
          change |(q.u0.qpoint j).1-q.u0.y.base| ≤ _
          exact (abs_sub ..).trans (add_le_add h hx)
    apply hh.trans; change C+C ≤ massB (3*u0.sealR) d
    rw [show 3*u0.sealR=t+u0.sealR by unfold t; ring, mass_mul]
    change C+C ≤ C*massB u0.sealR d
    have hl :16 ≤ u0.roofX d:= u0.fluc h1.majors.book.saving.tested hS.primary.well.1
    nlinarith [(mass0 t d)]

lemma total (j:ℕ) (hj:j∈e.v.S1):
    ∑ i∈range q.u0.n,(q.turns i).pigment j=q.u0.y.ts j-line q.u0.y.base:=by
   let s:=q.u0
   have he (i:ℕ) :
     (q.turns i).pigment j=if s.live i∧ s.pos i=j then s.y.ts j-line s.y.base else 0:=by
         unfold turns
         rw [hA.harvested]
         by_cases hp:s.live i
         · rw [ite_eq_left hp]
           have hg:i=i:=rfl
           by_cases hk:s.pos i=j
           · rw [ite_eq_left ⟨hp,hk⟩]; rw [Coinage.pigment, ite_eq_left (by change 1 ≠ (0:ℕ) ∧ q.u0.pos i=j; exact ⟨by decide,hk⟩)]
             unfold diffq Depot.qpoint; rw [ite_eq_left hp,hk]
           rw [ite_eq_right (fun h=>hk h.2)]
           exact ite_eq_right fun h=>hk h.2
         rw [ite_eq_right hp,ite_eq_right (fun h=>hp h.1)]
         exact ite_eq_right fun h=>h.1 rfl
   have hp:j∈s.S:=hA.insight.dst ▸ hj
   by_cases hl:∃ i,s.live i∧ s.pos i=j
   · obtain ⟨i,hi,hj'⟩:=hl
     rw [sum_eq_single i]
     · rw [he,ite_eq_left ⟨hi,hj'⟩]
     · intro b hb ht
       rw [he]; exact ite_eq_right fun h=>ht (hA.insight.solid.uniq b i h.1 hi (h.2.trans hj'.symm))
     intro h; exact False.elim (h (mem_range.mpr (hA.insight.solid.card0 i hi)))
   have hf : s.y.ts j=line s.y.base:=hA.insight.solid.off j hp (fun i hi e=>hl ⟨i,hi,e⟩)
   change _=s.y.ts j-line s.y.base
   rw [hf,sub_self]; apply sum_eq_zero
   intro i _; rw [he,ite_eq_right (fun h=>hl ⟨_,h⟩)]

end Prints
end Recent.Ink
end
end ExactDerandomization.Chron.Moon

end

section

namespace ExactDerandomization.Chron
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Pier Quest ExactDerandomization.Chron.Moon.Weather
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
namespace Moon

namespace Fields
variable (l:Fields)
lemma flooded (p:Fields)(he:Disjoint l.T p.T)(y):
   (l.meet p).rain y=l.rain y+p.rain y:=by
   unfold meet rain; dsimp only; rw [sum_union he]
   congr 1
   · exact sum_congr rfl fun i hi=>congrArg (fun t:Coinage=> t.pigment y) (ite_eq_left hi)
   exact sum_congr rfl fun i hi=>congrArg (fun t:Coinage=> t.pigment y) (ite_eq_right (fun ht=>Finset.disjoint_left.1 he ht hi))

variable (e:Chron.Moon u)(x:ℕ)
namespace Good
variable {e:Chron.Moon u} {x:ℕ} {l t:Fields}{p f : Seed → Prop}
lemma fused (h:l.Good p e x) (he:t.Good f e x)(hh:Disjoint l.T t.T):
     (meet l t).Good (fun i=>p i∨ f i) e x:=by
   constructor
   · intro i; simp only [meet,mem_union,h.mem,he.mem]
   intro i hi; obtain hx|hx:=mem_union.1 hi
   · change e.Spend _ _ (if i∈l.T then _ else _); rw [ite_eq_left hx];exact h.sound _ hx
   change e.Spend _ _ (if i∈l.T then _ else _)
   rw [ite_eq_right (fun ht=>Finset.disjoint_left.1 hh ht hx)]; exact he.sound _ hx
lemma apart (h:l.Good p e x) (he:t.Good f e x)(hh:∀ i,p i→¬f i) :Disjoint l.T t.T:=
    Finset.disjoint_left.2 fun {i} hp hf=>hh _ ((h.mem i).mp hp) ((he.mem i).mp hf)
lemma fairM (h:l.fine e)(ht:t.fine e): (meet l t).fine e:=by
     intro i hi
     unfold meet; dsimp only; split
     · exact h _ (by assumption)
     next hc=>exact ht i ((mem_union.1 hi).resolve_left hc)
end Good

variable {α:Type}

lemma meadowed {S:Finset α}{f:α → Seed}{v:α}(g:α → Coinage)(h:Set.InjOn f S)(he:v∈S):
    (meadow S f g).f (f v)=g v:=by
    unfold meadow; dsimp only; have hz:∃ j∈S,f j=f v:=⟨_,he,rfl⟩
    rw [dite_eq_left hz]; exact congrArg _ (h (Classical.choose_spec hz).1 he (Classical.choose_spec hz).2)
lemma parkS {S:Finset α}{f:α → Seed}(g:α → Coinage)(h:Set.InjOn f S)(y): (meadow S f g).rain y=
              ∑ j∈S,(g j).pigment y:=by
   unfold rain; rw [show (meadow S f g).T=S.image f from rfl]
   rw [sum_image (show ∀ i∈S,∀ j∈S, f i=f j → i=j from fun _ h0 _ h1 he=>h h0 h1 he)]
   exact sum_congr rfl fun i hi=>by rw [meadowed _ h hi]
lemma floraC {S:Finset α}{f:α → Seed}{g:α → Coinage}(h:Set.InjOn f S){k:Seed → Prop}
   (he:∀ i,i∈(S.image f) ↔ k i )(hm:∀ i∈S, e.Spend x (enc (f i)) (g i)):
    (meadow S f g).Good k e x:=by
   refine ⟨he,?_⟩
   intro i hi; obtain ⟨t,hb,rfl⟩:=mem_image.1 hi; rw [meadowed g h hb]; exact hm _ hb
lemma flushed {S:Finset α}{f:α → Seed}{g:α → Coinage}(h:Set.InjOn f S)(hp:∀ i∈S,ht (g i).dye ≤ massB e.p.prism e.d):
   (meadow S f g).fine e:=by
     intro i hi; obtain ⟨i,he,rfl⟩:=mem_image.1 hi; rw [meadowed g h he]; exact hp _ he
end Fields

variable (e:Chron.Moon u)

namespace Spirit
open Fields
variable {e:Chron.Moon u}
lemma lamp (hc:Weather.Crude e)(b:Bool){x:ℕ}(hp:x∈u.D.P) :
    ∃ t:Fields, Spirit e x t b:=by
   have hh(r:Arc):∃ f, r∈area e.v b e.i→Carnival (⟨b,r⟩:Weather e) x f := by
       by_cases hr:r∈area e.v b e.i
       · obtain ⟨f,h⟩:=rally (c:=⟨b,r⟩) ⟨hc.lane,hr⟩ hc hp
         exact ⟨f,fun _=>h⟩
       exact ⟨fun _ _=>Coinage.dies,fun h=> (hr h).elim⟩
   choose p he using hh
   let P:=area e.v b e.i
   let q(z:Arc×ℕ×ℕ):=p z.1 z.2.1 z.2.2
   let S:=fanD e.v e.i b
   let f:=chenille e.v b
   have hm:Set.InjOn f S:=Fen.meadow ..
   let l:=Fields.meadow S f q
   have hs(i)(hi:i∈S):i.1∈P∧ i.2.1<e.v.Rslots∧i.2.2<e.v.Rslots:=by
                                              simpa [S,fanD,P] using hi
   refine ⟨l,floraC e x hm (fun v=>skyfell ..)
                      (fun k hk=>by obtain ⟨h1,h2,h3⟩:= hs k hk; exact (he k.1 h1).earns _ h2 _ h3),flushed e hm
                      (fun k hk=>by obtain ⟨h1,h2,h3⟩:=hs k hk;exact (he k.1 h1).stamp _ h2 _ h3),?_⟩
   intro y; rw [show l.rain y=_ from parkS _ hm _]
   unfold S fanD; rw [sum_product]
   apply sum_congr rfl; intro j hj; rw [sum_product]; exact (he _ hj).fund y
end Spirit

lemma appears {x:ℕ}(h:e.Lo)(hx:x∈u.D.P):
    ∃ l,Rise e x l:=by
   by_cases he:Local.ready e
   · let S:= range 2
     have hr:Set.InjOn (firstG) S:=fun _ _ _ _ h=> (Seed.old_inj.1 h).2
     let q:=Local.sell e x
     refine ⟨Fields.meadow S firstG q,Fields.floraC e x hr ?_
          (fun _ hp=>(Local.Ready.crystal h he hx (mem_range.1 hp)).1),Fields.flushed e hr
                          (fun _ hp=> (Local.Ready.crystal h he hx (mem_range.1 hp)).2),fun y=>
         (Fields.parkS q hr y).trans (Local.Ready.total h he hx y)⟩
     intro i
     constructor
     · rintro hd; obtain ⟨j,hA,rfl⟩:=mem_image.1 hd; exact Local.seekRead e he (mem_range.1 hA)
     intro h; exact mem_image.2 ⟨i.x,mem_range.2 h.2.2.2.2,h.1.symm⟩
   refine ⟨Fields.empty,⟨?_,fun _ hi=>False.elim (notMem_empty _ hi)⟩,fun _ hi=>False.elim (notMem_empty _ hi),?_⟩
   · intro q
     constructor
     · intro h; exact False.elim (notMem_empty _ h)
     intro h; refine False.elim (he ⟨h.2.1,?_,h.2.2.2.1⟩)
     have hp: (shaped e.v.t.tag).1=0:=h.2.2.1
     cases ht:e.v.t.tag
     · rfl
     · rw [ht,shaped] at hp; contradiction
     · next b i=>cases b <;> simp only [ht,shaped] at hp <;> omega
     rw [ht,shaped] at hp;contradiction
   intro y; unfold Fields.empty Fields.rain basepart; dsimp only; rw [sum_empty,ite_eq_right]; exact fun h=>he h.1

lemma smeared (b:Bool){α:Type}[DecidableEq α](g:α → Pt)(s:Finset α):
   Reed.sideq (∑ i∈s,g i) b=∑ i∈s,Reed.sideq (g i) b:=by
   induction s using Finset.induction_on with
   | empty=> cases b <;> simp only [sum_empty]<;>rfl
   | @insert i s hi ih=>
     rw [sum_insert hi,sum_insert hi,← ih]; cases b <;> rfl
lemma frolic {e:Chron.Moon u}(hc:Weather.Crude e)(x:ℕ)(hx:x∈u.D.P): ∃ l,Frolic e l x:=by
    obtain ⟨t,hT⟩:=Spirit.lamp hc true hx; obtain ⟨f,hF⟩:=Spirit.lamp hc false hx; obtain ⟨v,h⟩:=appears e hc.lane hx
    have hd:=hT.gear.apart hF.gear (fun i ht hz=> by have he:=ht.2.symm.trans hz.2; contradiction)
    let l:=t.meet f; let r:=l.meet v
    have hp:l.Good (atmos u.w0 e.c) e x:=by
       convert hT.gear.fused hF.gear hd using 1
       all_goals try with_reducible_and_instances rfl
       ext i; cases he:i.fog.first0 <;> simp [signE,he]
    have hD:=hp.apart h.gear (fun i ha hb=> Seed.old_not _ _ _ _ _ (hb.1.symm.trans ha.1))
    refine ⟨r,hp.fused h.gear hD,Fields.Good.fairM (Fields.Good.fairM hT.fees hF.fees) h.fee,?_⟩
    intro y
    have ht :∀ b:Bool,∀ j:Arc, Reed.sideq (Weather.prize (⟨b,j⟩:Weather e) x y) (!b)=0:=by
       intro b j; unfold Weather.prize; split <;> cases b <;> rfl
    have hh(b): Reed.sideq (r.rain y) b=Reed.sideq ((e.v.marathon x).inc e.i y) b:=by
       unfold r l
       rw [Fields.flooded _ _ hD,Fields.flooded _ _ hd,hT.tell,hF.tell,h.life,e.rains0]
       have he(v z:Pt):Reed.sideq (v+z) b=Reed.sideq v b+Reed.sideq z b:=by cases b<;>rfl
       rw [he,he,smeared,smeared]
       cases b
       · erw [sum_eq_zero (fun j _=> ht true j)]
         ring
       erw [sum_eq_zero (f:=fun i=>Reed.sideq (Weather.prize (⟨false,i⟩:Weather e) x y) true)
                                             (fun j _=>ht false j)]
       ring
    exact Prod.ext (hh true) (hh false)
end Moon
end
end ExactDerandomization.Chron

end

section

namespace ExactDerandomization.Chron
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Amber Song Reed.Lu Fret.Seats Fret.Lyric
noncomputable section
open scoped Classical
variable {q w h:ℕ}
namespace Bevel
open Wear.Paper
lemma estate (r:Rock q w h)(p:MintV)(k:Knob):
    let t:= Era.tariff r
    t  ≤  median p r∧ (reset (June p k) p.inputH).cost t ≤ median p r∧
                       (reset (June p k) p.inputH).tail ≤ median p r:=by
   intro t
   have he: Paper.same (June p k) (June p (knob r noneT)):=Paper.same.plies
                                     (Paper.use _ _ _) Paper.everF Doop.prod
   have hf:=he.stow p.inputH
   unfold median money0; dsimp only; unfold t; rw [hf.2.1,hf.2.2]; omega
end Bevel

variable {u:Line (q:=q) (w:=w) (h:=h)}
namespace Moon
variable (e:Chron.Moon u)
open Bevel
namespace Spire
variable {e:Chron.Moon u}(h0A:e.Spire)
include h0A
lemma stableA {x:ℕ}(hx:x∈u.D.P):Standard (e.homeE x) (k0 e) (tB e):=by
   have he:=h0A.lo.wpaid; let p:=Studio.dockA u e.a x
   have hz:= Studio.stayedC he (le_refl _) h0A.fuel
   exact ⟨Studio.positioned he hx _ _, Reed.spanFilm (Studio.vital _ hz) ..⟩
omit h0A in
lemma pin (x): proofL.f (e.homeE x).l.x (e.homeE x).info=e.c:=by
   change (dec (dec (enc ((_,_,_):Reed.Stool)) : Reed.Stool).1:Crt)=_
   rw [dec_round]; exact therein ..
omit h0A in
lemma tips(x): Thurs.f (e.homeE x).l.x (e.homeE x).info=decide (e.i=0):=by
    change decide (Age.g (proofL.f _ _)=0)=_
    rw [pin (e := e) x]
lemma echoU {b x} (hh:(e.homeE x).band (median e.p u.r) (u.D.high e.a) e.p.inputH e.base b):
    e.serve x b:=by
   have hf := (Era.billed u.r); have hk:Era.tariff u.r  ≤ median e.p u.r:= (Bevel.estate _ _ (k0 e)).1
   have he:= h0A.lo
   exact Studio.scoreTicket he.wpaid (by omega: (5:ℕ) ≤ 5) (by omega) (he.majors.wide0 1 e.i)
           (le_trans (le_trans (by omega) hf.1) hk) h0A.fuel le_rfl hh he.hot

lemma blank {x:ℕ}(ho:e.i=0)(hx:x∈u.D.P):e.serve x 0:=by
    apply h0A.echoU; rw [h0A.core]; apply Song.pinTrue Thurs _
    · have hp:= h0A.stableA hx
      have hz := (Bevel.estate u.r e.p (k0 e)).1
      have hb:= Era.billed u.r
      apply flex (steam _ _ hp (le_trans hb.2.2 hz)) ?_ le_rfl ?_
      · exact le_trans (le_trans (by omega) hb.1) hz
      unfold tB;omega
    rw [(Spire.tips (e := e)),ho]; decide
open Recent
lemma ante {j x:ℕ}{p:Ink e j x}(hp:p.Prints):
    e.serve x p.u0.y.base:=by
   let b:= (k0 e); let s:=e.homeE x; let v:=p.u0.y.base
   let t:=e.v.β j; let c:= Era.tariff u.r
   have hs:= h0A.stableA hp.target
   obtain ⟨h1,h2,h3⟩:= Bevel.estate u.r e.p b
   have ht:= Era.billed u.r
   have hn:=hp.history 3 (by decide)
   have hz: e.p.sealR*u.D.D t.dataN = (2*e.p.sealR)*u.D.D e.a :=by
          rw [hn.2]; ring
   have hm : supplyC.f s.l.x s.info = hole t.dataN (hole 5 0) :=by
      change hole (Spring.Blade.Crest.pastC (proofL.f s.l.x s.info) 3) (hole 5 0)=_
      rw [pin (e := e) x,hp.teeth]
   have hT:=Studio.soonerC h0A.lo.wpaid hn.1 h0A.fuel le_rfl
   have hw: s.band c (tB e) 0 (Bullet.snap supplyC) (v/massB (2*e.p.sealR) s.d):=
       Amber.normalizeF h0A.lo.wpaid supplyC ht.2.1 hp.target hm hn.1
                (hz ▸ hp.insight.at0) hT
   have ha:Chor b c (tB e) s (June e.p b) v:=Amber.cast (p:=u.D) (a:=e.a) (q:=s.info) (x:=x) (k:=b) (r:=2*e.p.sealR) (j:=2*e.p.sealR*u.D.D e.a) hs hw (scalingF (p:=u.D) (a:=e.a) (x:=x) (q:=s.info) (k:=b) (stable_home hs.st) _) le_rfl
   have hk:|v|  ≤ massB e.p.inputH s.d:=by
      have hl:= hw
      have hy:= Seats.maxv hw
      have hf:0 < massB (2*e.p.sealR) s.d:=mass0 ..
      change |_ / _| ≤ (2:ℝ)^_ at hy
      change |v/massB (2*e.p.sealR) s.d| ≤ (2:ℝ)^(0*s.d) at hy
      rw [abs_div,abs_of_pos hf,Nat.zero_mul,pow_zero,div_le_one hf] at hy; exact hy.trans
        (mass_mono (by unfold MintV.inputH; omega) _)
   apply h0A.echoU; rw [h0A.core]
   apply Song.pinFalse Thurs _
   · apply Amber.onQ b (June _ _) _ hs ha (by unfold c;omega) _ h2 hk
     exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h3) _
   rw [(Spire.tips (e := e)) x,hp.step]; simp
lemma projectB {x:ℕ}(hx:x∈u.D.P)
    (hE:∀ j,e.i=j+1→∃ t:e.v.Hinge e.p j x,e.v.HFine e.p j x t):
   ∃ l c,e.Back x l c :=by
    by_cases he:e.i=0
    · let q:e.v.HistoryC e.p x e.i:=⟨fun _=>false⟩
      have h0 : HistoryC.actual e.v q e.i= At.Blob.mk (0:ℝ) (fun _=>0):=by unfold HistoryC.actual; dsimp only [q]; rw [he]; rfl
      refine ⟨Fields.empty,q,⟨fun i=>?_,fun _ h0A=> False.elim (notMem_empty _ h0A)⟩,⟨fun _ hs=>False.elim ?_,
                                         fun _ hs=>False.elim ?_⟩,?_,?_⟩
      · apply iff_of_false (notMem_empty _) (fun e=>e.2.1 he)
      · omega
      · omega
      · rw [h0]; exact h0A.blank he hx
      intro y hy; rw [h0]; simp [Fields.empty,Fields.rain,Buf.line]; rfl
    obtain ⟨j,h1⟩:= Nat.exists_eq_succ_of_ne_zero he
    obtain ⟨q,hv⟩:= hE j h1
    let p:Ink e j x:= ⟨q⟩; have hP:p.Prints:=⟨h0A.lo,h1,hx,hv⟩
    let S:= range p.u0.n
    let f:= Fields.meadow S (rear0) p.turns
    let r:e.v.HistoryC e.p x e.i:=⟨q.hist.kap⟩
    have hf:r.Compared e.v:=by
       refine ⟨?_ ,?_⟩
       · intro i hi; exact hv.y0.cooling _ (by omega)
       intro i hi; exact hv.y0.shield _ (by omega)
    have hm:Set.InjOn rear0 S:= fun _ _ _ _ h0A=> (Seed.old_inj.1 h0A).2
    have hz : p.u0.y=HistoryC.actual e.v r e.i:=by
       have hb: (e.v.marathon x).actual _ q.hist.kap e.i= (e.v.marathon x).actual (HistoryC.R e.p e.v) r.kap (j+1):= congrArg (fun i=> (e.v.marathon x).actual (HistoryC.R e.p e.v) r.kap i) h1
       exact hv.ton.trans hb.symm
    refine ⟨f,r,Fields.floraC e x hm ?_ (fun i hi=>hP.teach i (mem_range.1 hi)),hf,
                                        hz ▸ h0A.ante hP,?_⟩
    · intro i
      constructor
      · intro he; obtain ⟨i,hi,rfl⟩:=mem_image.1 he; exact hP.turn0 _ (mem_range.1 hi)
      intro he; apply mem_image.2; refine ⟨i.x,mem_range.2 ?_,he.1.symm⟩
      rw [show p.u0.n=e.v.Snum j from hP.insight.card0]
      have hh:=he.2.2
      change i.x < e.v.Snum (e.i-1) at hh; rwa [h1,Nat.succ_sub_one] at hh
    intro y hy; rw [←hz]
    exact (Fields.parkS p.turns hm _).trans (hP.total y hy)
end Spire
end Moon
end
end ExactDerandomization.Chron

end

section

namespace ExactDerandomization.Chron.Moon
open Analysis Hie Counter Relay Rill Fret Grain Net Est At Buf Stage Finset
open Chime Scheme Dome Cone.ConeX _root_.OAI.ExactDerandomization.Sub Swirl
open Helix Helix.Age Helix.Mold Helix.Orbit Helix.Foil Helix.Moon Helix.Torch
open SiteX SiteX.Line Glass Glass.Rod Rain Cambria Cambria.Wear Terrain Bank
open Spring Garden Blade Fen BadgeX Mica Rime Nest Nest.Good Surf Fabric Census
open Arena Pier Quest ExactDerandomization.Chron.Moon.Weather
noncomputable section
open scoped Classical
variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
variable (e:ExactDerandomization.Chron.Moon u)

namespace Moonlit
open Fields

lemma genc : Function.Injective (fun x:Seed=>enc x):= fun _ _ he => (Wire.eq _).symm.trans ((congrArg dec he).trans (Wire.eq _))
lemma koa (F:Fields):(limit F).card=F.T.card:=card_image_of_injective _ genc

variable {e}
lemma kinship (F:Fields) {x:ℕ}(h:F.Good (ace u.w0 e.c) e x) (_:e.Lo) :
     ∀ i, i∈limit F ↔ clean u.w0 (e.a,i)=true:= by
   intro i
   simp only [clean,decide_eq_true_eq,show (dec e.a : Crt)=e.c from therein ..]
   unfold limit; rw [mem_image]; constructor
   · intro ht;obtain ⟨j,hj,rfl⟩:=ht;rw [Wire.eq]; exact ⟨rfl,(h.mem _).mp hj⟩
   intro hp;exact ⟨dec i,(h.mem _).2 hp.2,hp.1⟩

lemma begins(F:Fields){x:ℕ}(h:F.Good (ace u.w0 e.c) e x)(he:e.Lo):limit F⊆ range e.cageX.m:=by
    intro i hi; obtain ⟨j,hj,rfl⟩:=mem_image.1 hi
    exact mem_range.2 (Fen.GardenV.windowN _ he.s2 he.majors.book.saving ((h.mem _).1 hj))
lemma summer (F:Fields){x:ℕ}(h:F.Good (ace u.w0 e.c) e x) (he:e.Lo)(y:ℕ):
    ∑ i∈range e.cageX.m,(spread F i).pigment y= F.rain y:=by
   rw [←sum_subset (begins _ h he) ?_]
   · unfold limit; rw [sum_image (show ∀ i∈F.T,∀ j∈F.T,enc i=enc j → i=j from fun _ _ _ _ h=>genc h)]
     apply sum_congr rfl; intro i hi; unfold spread; rw [ite_eq_left (show enc i ∈ limit F from mem_image_of_mem _ hi),Wire.eq]
   intro i _ hA; unfold spread; rw [ite_eq_right hA]
   exact Weather.only0 _

lemma emits (F:Fields){x:ℕ}(hx:x∈u.D.P)(h:F.Good (ace u.w0 e.c) e x)
    (he:e.Lo)(i:ℕ):e.Spend x i (spread F i):=by
    unfold spread; split
    · next hg=> obtain ⟨j,hj,rfl⟩:=mem_image.1 hg;rw [Wire.eq]; exact h.sound _ hj
    next hm=>
    have hs: ¬clean u.w0 (e.a,i)=true:= fun he0=>hm ((kinship F h he i).2 he0)
    exact dun e he hx (ite_eq_right hs)
lemma terminal {α:Type}[DecidableEq α](f:α→Pt)(s:Finset α):
       ht (∑ i∈s,f i) ≤ ∑ i∈s,ht (f i):=by
   induction s using Finset.induction_on with
   | empty=>simp [Buf.ht]
   | @insert i s hi ih=>
     rw [sum_insert hi,sum_insert hi]; exact le_trans (ht_add ..) (add_le_add_right ih _)
lemma cloud (F L:Fields)(hp:L.T⊆F.T)
    {x:ℕ}(h:F.Good (ace u.w0 e.c) e x)(he:e.Lo)(hi:L.fine e)(y):
   ht (L.rain y)  ≤  massB e.p.tokenH e.d:=by
     have hx := le_trans (card_le_card hp)
                                (show F.T.card ≤ e.cageX.m from by
                                   rw [← koa]; exact (card_le_card (begins F h he)).trans_eq (card_range ..))
     let R:=massB e.p.prism e.d
     have ht :∀ i∈L.T, ht ((L.f i).pigment y)≤ R:= by
          intro i hi'; unfold Coinage.pigment
          split
          · exact hi _ hi'
          simp [Buf.ht] <;> positivity
     refine (terminal _ _).trans ((sum_le_sum ht).trans ?_)
     simp only [sum_const,nsmul_eq_mul]
     rw [mass_mul]
     refine mul_le_mul_of_nonneg_right ?_ (mass0 ..).le
     change (L.T.card:ℝ) ≤ _
     unfold massB; exact_mod_cast hx

lemma enrolled (h:Weather.Crude e)(x:ℕ)(hx:x∈u.D.P){c:e.v.HistoryC e.p x e.i}
   {l:Fields}(hh:e.Back x l c):
   ∃ b:e.v.Yolk e.p e.i x,e.v.YFine e.p e.i x b∧∀ j,b.raw.tag j ≤ Era.budget u.r :=by
   obtain ⟨F,hF⟩:= frolic h x hx
   let p:= l.meet F
   have hd:Disjoint l.T F.T :=by
      apply hh.gear.apart hF.gear
      intro i hi ht
      rcases ht with hP|hP
      · exact Seed.old_not _ _ _ _ _ (hi.1.symm.trans hP.1)
      have hs:=(Seed.old_inj.1 (hi.1.symm.trans hP.1)).1; contradiction
   have hp:p.Good (ace u.w0 e.c) e x:=by
      convert hh.gear.fused hF.gear hd using 1
      all_goals try with_reducible_and_instances rfl
      ext i; unfold ace; tauto
   let a := spread p; have ha(i):e.Spend x i (a i):= emits p hx hp h.lane i
   let z:= HistoryC.actual e.v c e.i
   let r:= e.v.marathon x
   let w:=r.shifted e.i z
   let g:Reed.Poolx:=
      ⟨r.pm e.i,w,e.cageX.m,fun i=>(a i).i,fun i=>(a i).p,fun i=>(a i).dye⟩
   refine ⟨⟨c,g⟩,⟨hh.acomp,rfl,rfl,rfl,?_,?_,?_,hh.bounds,?_,?_⟩,fun i=>(ha i).below⟩
   · refine ⟨?_, fun i _ ht=>(ha i).into ht|>.2, ?_⟩
     · exact r.actual_closed (HistoryC.R e.p e.v) c.kap e.i
     intro y hy
     change z.ts y+r.inc e.i y = line z.base+ ∑ i∈range e.cageX.m,(a i).pigment y
     rw [show ∑ i∈range _,(a i).pigment y = p.rain y from summer p hp h.lane _,
          show p.rain y=l.rain y+F.rain y from Fields.flooded _ _ hd y,hF.bloom _,hh.vita y hy]; abel
   ·
     refine ⟨fun i hi=>(ha i).key hi,fun i hi=> (ha i).sizes hi,?_,fun i hi=>?_⟩
     · intro i hi; have he: i∉limit p:= fun hx=>Nat.not_lt_of_ge hi (mem_range.1 (begins p hp h.lane hx))
       change (spread p i).i=0; rw [spread,ite_eq_right he];rfl
     exact (ha i).faith hi
   · intro b; exact ⟨fun j hj=> (ha j).stats hj b⟩
   · intro y _
     rw [←hF.bloom]; exact cloud p F subset_union_right hp h.lane hF.fees _
   intro hQ i
   by_contra hi
   exact hQ ((ha i).into hi).1

end Moonlit

/-- instruction-bound local derivation. -/
lemma nursery (h:Weather.Crude e)(hs:e.Spire)
     (ho:∀ x∈u.D.P,∀ j,e.i=j+1→∃ t:e.v.Hinge e.p j x,e.v.HFine e.p j x t):
   ∀ x∈u.D.P,∃ t:e.v.Yolk e.p e.i x,e.v.YFine e.p e.i x t∧∀ j,t.raw.tag j ≤ Era.budget u.r:=by
    intro x hx
    obtain ⟨b,c,ht⟩:=hs.projectB hx (ho x hx)
    exact Moonlit.enrolled h _ hx ht

end
end ExactDerandomization.Chron.Moon

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_DiagonalEvaluation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Diagonal estimator evaluation, inherited queries, and resource bounds.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Vessel
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line
open Rain
noncomputable section
open scoped Classical

variable {q w h:ℕ} {u:Line (q:=q) (w:=w) (h:=h)}
namespace OrbitV
variable (p:OrbitV u)
namespace Counsel
variable {v:OrbitV u}{k:MintV} (h0:Counsel v k)
include h0
lemma unitV : u.D.Suite (v.channel 17 0):=by
   apply h0.hp.rent
   exact ((Line.Chart.courseV (u := u)) v.dye).2 ⟨h0.he.1,(show 0<(1:ℕ) from Nat.one_pos),⟨rightV _,Or.inr rfl⟩,h0.he.2⟩

end Counsel

end OrbitV
end
end ExactDerandomization.Vessel

end

end OAI
end

section
-- module Solutions.OAIQ527.Logspace_UniformEstimator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
Simultaneous correctness of one uniform estimator program on all inputs.

From OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*.
-/

set_option autoImplicit true

section

namespace ExactDerandomization.Umbra
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Rain Spring
open Vessel Gamut
noncomputable section
open scoped Classical
variable {q w h:ℕ}

variable {u:Line (q:=q) (w:=w) (h:=h)}

namespace TrustQ
variable {p:MintV}{k:ℕ}(he:TrustQ u p k)
include he
lemma owns(v:Fabric u)(hp:v.Good):Stone.Rector v p:=⟨he.plan.t0,he.chart,hp⟩
lemma ownsV(v:OrbitV u)(hp:v.estate):v.Counsel p:=⟨he.chart,hp,he.plan.t0⟩

lemma scripted(i):u.s.scripted i=Codex.produce p u.r u.v i:=by rw [he.page]
lemma stock:u.s.pave=Codex.atlas u.r:=by rw [he.page]

lemma pearls {a i:ℕ}(hp:u.D.active a)(hm:a≠0)(hk:(uphold a).1=i)
      (hz:i≠0)(he1:∀ k,k=2∨k=4∨k=10∨k=11∨k=15→i≠k):
   Studio.Parcel u a (Codex.produce p u.r u.v i):= by
     have hx:=he.chart
     apply Studio.stationed
     all_goals first|exact hp|exact hx|exact hm|skip
     · rw [hk]; exact ⟨hz,he1⟩
     rw [hk]; exact he.scripted i

lemma pearlR (v: Fabric u)(i j:ℕ)(h:u.D.active (v.c i j))(hz:i≠0)(he1:∀ k,k=2∨k=4∨k=10∨k=11∨k=15→i≠k):
   Studio.Parcel u (v.c i j) (Codex.produce p u.r u.v i):=
      he.pearls h (Age.cpos _) (Stone.roleR ..) hz he1
end TrustQ

end
end ExactDerandomization.Umbra

end

section

namespace ExactDerandomization.Umbra
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Vessel Gamut
noncomputable section
open scoped Classical
variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}

namespace Elect
variable (p:MintV) (v:Fabric u)

namespace Promised
variable {p:MintV}{i:ℕ}(hg:Promised u p i)
include hg
lemma sooner {b}(hi:u.D.active b)(hp:u.D.W b+u.D.D i ≤ u.D.W i)(he:u.D.Suite i):FullV u p b:=
   hg b hi (by have := he.well.1; omega)
end Promised
end Elect

end
end ExactDerandomization.Umbra

end

section

namespace ExactDerandomization.Umbra
open Analysis Relay Counter Rill Fret At Hie
open Arena Amber Song Fret.Lyric Reed Lu Est Net
open Grain Terrain Bank Helix Helix.Age Helix.Mold Helix.Foil Helix.Moon Helix.Orbit Chime Dome Scheme Finset Stage
open SiteX Line Fret.Seats
open Vessel Gamut Spring
noncomputable section
open scoped Classical
variable {q w h:ℕ}{u:Line (q:=q) (w:=w) (h:=h)}
open Elect
namespace TrustQ
variable {p:MintV}{k:ℕ}(hQ:TrustQ u p k)
include hQ

lemma stara_oai (v:Fabric u) (i:ℕ) (hp:v.Good)(hi:v.activeR)(hj:i<Age.L v.m)
     (hc:Promised u p (v.c 1 i)):Birth p v i:=by
    let e:Chron.Moon u:=⟨p,v,i,Codex.mdi p u.r u.v⟩
    have ht:=hQ.owns v hp
    have hs:= (ht.midUnits hi 1 i (Or.inl ⟨by omega,by omega,hj⟩))
    have he:e.Lo:= ⟨ht,hi,hj,hQ.stock.symm,hQ.plan.funds.h1,hQ.pearlR v 1 i hs.stage (by omega)
                                                                               (by intro j;omega),
                               fun b h hh=>(hc.sooner h hh hs).wick⟩
    have hS:e.Spire:=⟨he,rfl,hQ.plan.funds.h2⟩
    have hf:Chron.Moon.Weather.Crude e:=by
        refine ⟨he,?_,?_⟩
        · intro a h hk
          have hl:u.D.W (a.c 14 0)+u.D.D (v.c 1 i) ≤ u.D.W (v.c 1 i):=by rw [Stone.W,Stone.D,Stone.W];exact Age.renewal hk
          have ha:= (hQ.owns a h).endUnits 14 (Or.inl rfl)
          exact (hc.sooner ha.stage hl hs).old.R0 a h rfl
        intro t m w hl hy hk
        let x:OrbitV u:=⟨m,t,w⟩
        have hf:x.estate:=⟨hl,hy⟩
        have ha: u.D.W (x.channel 17 0)+u.D.D (v.c 1 i) ≤ u.D.W (v.c 1 i):=by
              rw [show u.D.W (x.channel 17 0)=Age.weight m 17 0 from u.rolfe ..,Stone.D,Stone.W]
              exact Age.renewal hk
        exact (hc.sooner (hQ.ownsV x hf).unitV.stage ha hs).old.ε x hf rfl
    apply e.nursery hf hS
    intro x hx j he1
    have hh:i=j+1:=he1
    have hl:j+1<Age.L v.m:= hh ▸hj
    have hm:u.D.W (v.c 3 j)+u.D.D (v.c 1 i) ≤ u.D.W (v.c 1 i):=by
            rw [Stone.W,Stone.D,Stone.W,hh];exact Age.oldpay hl (by decide) (by decide)
    have hk:= (hc.sooner (ht.midUnits hi 3 j (Or.inl ⟨by decide,by decide,by omega⟩)).stage hm hs).old
    obtain ⟨a,ha,hf⟩:=hk.φ v hp hi j (by omega) rfl x hx
    exact ⟨a,ha⟩

end TrustQ

end
end ExactDerandomization.Umbra

end

end OAI
end

theorem solution : type_of% @OAI.ExactDerandomization.Umbra.TrustQ.stara_oai := @OAI.ExactDerandomization.Umbra.TrustQ.stara_oai
