-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.CurvePeriods.Reduction.assembled_q847
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T22:23:07.663888+00:00
-- url     : https://prove2.me/submissions/71720f49-51a2-48b6-ba92-40c3ddfe94b2

import Lean
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Dense
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.GaussNorm
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Restricted
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Rify
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.UniformRing
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Constructible
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Irreducible
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.UnitInterval
import Definitions.hex_24.hex_9d.Def_OAIQ847CP010
import Definitions.hex_4d.hex_61.Def_OAIQ847CP012

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.frameCost_self _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-!
# Basic gauge calculus
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι : Type*}

/-! ## Archimedean losses -/

lemma arch_eq {v : P} (h : IsArch v) (c : ℝ) : arch v c = c := ite_eq_left h

lemma arch_eq_zero {v : P} (h : ¬IsArch v) (c : ℝ) : arch v c = 0 := ite_eq_right h

lemma arch_add (v : P) (a b : ℝ) : arch v (a + b) = arch v a + arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]

lemma arch_const_mul (v : P) (a b : ℝ) : arch v (a * b) = a * arch v b := by
  by_cases h : IsArch v <;> simp [arch, h]

/-! ## Light functions -/

export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)

section

variable [Laws P] {f g : P → ℝ}

lemma light_zero : Light (fun _ : P => 0) := by
  simpa using (light_arch (P := P) 0)

lemma Light.mono (hg : Light g) (h : ∀ v, |f v| ≤ |g v|) : Light f :=
  Laws.light_of_le hg h

lemma Light.add (hf : Light f) (hg : Light g) : Light fun v => f v + g v :=
  Laws.light_add hf hg

lemma Light.const_mul (c : ℝ) (hf : Light f) : Light fun v => c * f v :=
  Laws.light_mul c hf

lemma Light.abs (hf : Light f) : Light fun v => |f v| :=
  hf.mono (fun _ => (abs_abs _).le)

lemma Light.neg (hf : Light f) : Light fun v => - f v :=
  hf.mono (fun _ => (abs_neg _).le)

lemma Light.sub (hf : Light f) (hg : Light g) : Light fun v => f v - g v := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma light_squeeze {h : P → ℝ} (hf : Light f) (hg : Light g)
    (hl : ∀ v, f v ≤ h v) (hr : ∀ v, h v ≤ g v) : Light h := by
  apply (hf.abs.add hg.abs).mono
  intro v
  rw [abs_of_nonneg (by positivity : 0 ≤ |f v| + |g v|), abs_le]
  exact ⟨le_trans (by linear_combination abs_nonneg (g v) + neg_le_abs (f v)) (hl v),
    (hr v).trans (by linear_combination abs_nonneg (f v) + le_abs_self (g v))⟩

lemma mean_zero : mean (fun _ : P => 0) = 0 := by simpa using (mean_arch (P := P) 0)

lemma mean_neg (hf : Light f) : mean (fun v => -f v) = -mean f := by
  simpa using mean_mul (-1) hf

lemma mean_sub (hf : Light f) (hg : Light g) :
    mean (fun v => f v - g v) = mean f - mean g := by
  simp only [sub_eq_add_neg]
  rw [mean_add hf hg.neg, mean_neg hg]

end

theorem Light.hasMean {f : P → ℝ} (hf : Light f) : HasMean f (mean f) := ⟨hf, rfl⟩

section

variable [Laws P] {f g : P → ℝ} {a b : ℝ}

theorem HasMean.le (hf : HasMean f a) (hg : HasMean g b)
    (h : ∀ v, f v ≤ g v) : a ≤ b := by
  rw [← hf.eq, ← hg.eq]
  exact mean_mono hf.light hg.light h

theorem hasMean_arch (c : ℝ) : HasMean (fun v : P => arch v c) c :=
  ⟨light_arch c, mean_arch c⟩

theorem hasMean_log (x : K) : HasMean (fun v : P => log (abv v x)) 0 :=
  ⟨light_log _, product_formula _⟩

theorem hasMean_zero : HasMean (fun _ : P => 0) 0 := ⟨light_zero, mean_zero⟩

theorem HasMean.add (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v + g v) (a + b) :=
  ⟨hf.light.add hg.light, by rw [mean_add hf.light hg.light, hf.eq, hg.eq]⟩

theorem HasMean.sub (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v - g v) (a - b) :=
  ⟨hf.light.sub hg.light, by rw [mean_sub hf.light hg.light, hf.eq, hg.eq]⟩

theorem HasMean.const_mul (c : ℝ) (hf : HasMean f a) :
    HasMean (fun v => c * f v) (c * a) :=
  ⟨hf.light.const_mul c, by rw [mean_mul c hf.light, hf.eq]⟩

theorem hasMean_sum {s : Finset ι} {f : ι → P → ℝ} {m : ι → ℝ}
    (h : ∀ i ∈ s, HasMean (f i) (m i)) :
    HasMean (fun v => ∑ i ∈ s, f i v) (∑ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (hasMean_zero (P := P))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (by simp)).add (ih (fun _ hj => h _ (by simp [hj])))

lemma light_sum {s : Finset ι} {f : ι → P → ℝ}
    (h : ∀ i ∈ s, Light (f i)) : Light (fun v => ∑ i ∈ s, f i v) :=
  (hasMean_sum (fun i hi => (h i hi).hasMean)).light

lemma exists_light_bound [Finite ι] {f : ι → P → ℝ}
    (h : ∀ i, Light (f i)) :
    ∃ g, Light g ∧ (∀ v, 0 ≤ g v) ∧ ∀ v i, f i v ≤ g v := by
  cases nonempty_fintype ι
  refine ⟨_, light_sum (s := Finset.univ) (fun i _ => (h i).abs),
    fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun v i => ?_⟩
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |f j v|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

end

/-! ## Local seminorms -/

theorem isSeminorm_abv (v : P) : IsSeminorm v (abv v) where
  nonneg := (abv v).nonneg
  add_le := (abv v).add_le
  smul := map_mul (abv v)
  nonarch := System.nonarch v

variable {v : P}

namespace IsSeminorm

variable {g : V → ℝ} (hg : IsSeminorm v g)
include hg

theorem map_zero : g 0 = 0 := by simpa using hg.smul 0 0

theorem map_neg (x : V) : g (-x) = g x := by simpa using hg.smul (-1) x

theorem sub_le (x y : V) : g (x - y) ≤ g x + g y := by
  simpa only [sub_eq_add_neg, hg.map_neg] using hg.add_le x (-y)

theorem comp (f : W →ₗ[K] V) : IsSeminorm v (fun x => g (f x)) where
  nonneg _ := hg.nonneg _
  add_le x y := by rw [map_add]; exact hg.add_le ..
  smul a x := by rw [map_smul, hg.smul]
  nonarch hv x y := by simp only [map_add]; exact hg.nonarch hv _ _

theorem scale {c : ℝ} (hc : 0 ≤ c) : IsSeminorm v (fun x => c * g x) where
  nonneg x := mul_nonneg hc (hg.nonneg x)
  add_le x y := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hg.add_le ..) hc
  smul a x := by rw [hg.smul, mul_left_comm]
  nonarch hv x y := by
    beta_reduce
    rw [← mul_max_of_nonneg _ _ hc]
    exact mul_le_mul_of_nonneg_left (hg.nonarch hv _ _) hc

theorem sum_le (s : Finset ι) (f : ι → V) :
    g (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hg.map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hg.add_le ..).trans (add_le_add le_rfl ih)

theorem sum_bound_nonarch (hv : ¬IsArch v) {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) : g (∑ i ∈ s, f i) ≤ C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa [hg.map_zero] using hC
  exact ((hg.nonarch hv).apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

theorem sum_bound {s : Finset ι} {f : ι → V}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) :
    g (∑ i ∈ s, f i) ≤ exp (arch v (log s.card)) * C := by
  by_cases hv : IsArch v
  · refine (hg.sum_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ h).trans ?_)
    rw [arch_eq hv, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_exp_log _) hC
  · simpa only [arch_eq_zero hv, exp_zero, one_mul] using hg.sum_bound_nonarch hv hC h

theorem sum_bound' [Fintype ι] {f : ι → V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, g (f i) ≤ C) :
    g (∑ i, f i) ≤ exp (arch v (log (Fintype.card ι))) * C :=
  hg.sum_bound hC (fun i _ => h i)

end IsSeminorm

theorem isSeminorm_iSup {g : ι → V → ℝ} (hg : ∀ i, IsSeminorm v (g i))
    (hb : ∀ x, BddAbove (Set.range (fun i => g i x))) :
    IsSeminorm v (fun x => ⨆ i, g i x) := by
  have h0 (x : V) : 0 ≤ ⨆ i, g i x := iSup_nonneg fun i => (hg i).nonneg x
  refine ⟨h0, fun x y => Real.iSup_le ?_ (add_nonneg (h0 _) (h0 _)),
    fun a x => ?_, fun hv x y => Real.iSup_le ?_ ((h0 _).trans (le_max_left ..))⟩
  · exact fun i => ((hg i).add_le x y).trans (add_le_add (le_ciSup (hb x) i) (le_ciSup (hb y) i))
  · rw [mul_iSup_of_nonneg ((abv v).nonneg _)]
    exact iSup_congr (fun i => (hg i).smul a x)
  · exact fun i => ((hg i).nonarch hv x y).trans (max_le_max (le_ciSup (hb x) i) (le_ciSup (hb y) i))

/-! ## Local gauges -/

namespace IsGauge

variable {g : V → ℝ} (hg : IsGauge v g)
include hg

theorem zero_iff (x : V) : g x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, by rintro rfl; exact hg.map_zero⟩
  by_contra hx
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨C, hc⟩ := hg.bound f
  specialize hc x
  norm_num [h, hf] at hc

theorem pos {x : V} (hx : x ≠ 0) : 0 < g x :=
  (hg.nonneg _).lt_of_ne' ((hg.zero_iff _).not.mpr hx)

theorem bound_exp (f : V →ₗ[K] K) : ∃ c : ℝ, ∀ x, abv v (f x) ≤ exp c * g x := by
  obtain ⟨C, h⟩ := hg.bound f
  exact ⟨log C, fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_exp_log _) (hg.nonneg _))⟩

theorem bound_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ c : ℝ, ∀ x i, abv v (f i x) ≤ exp c * g x := by
  choose c h using fun i => hg.bound_exp (f i)
  obtain ⟨d, hd⟩ := (Set.finite_range c).bddAbove
  exact ⟨d, fun x i => (h i x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| hd <| Set.mem_range_self i) (hg.nonneg _))⟩

theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    IsGauge v (fun x => g (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨hg.toIsSeminorm.comp _, fun l => ?_⟩
  obtain ⟨C, h⟩ := hg.bound (l.comp r)
  refine ⟨C, fun x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h (f x)

theorem of_le {h : V → ℝ} (hh : IsSeminorm v h) (C : ℝ)
    (hC : ∀ x, g x ≤ C * h x) : IsGauge v h := by
  refine ⟨hh, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg.bound_exp f
  refine ⟨exp c * C, fun x => (hc x).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC _) (exp_pos _).le

theorem scale {c : ℝ} (hc : 0 < c) : IsGauge v (fun x => c * g x) :=
  hg.of_le (hg.toIsSeminorm.scale hc.le) (c⁻¹) (fun _ => (inv_mul_cancel_left₀ hc.ne' _).symm.le)

end IsGauge

/-! ## Global gauges -/

namespace Good

variable {g : P → V → ℝ} (hg : Good g)
include hg

theorem isGauge (v) : IsGauge v (g v) := by
  refine ⟨hg.seminorm v, fun f => ?_⟩
  obtain ⟨E, -, h⟩ := hg.lower f
  exact ⟨_, h v⟩

theorem nonneg (v) (x) : 0 ≤ g v x := (hg.seminorm v).nonneg x

theorem pos (v) {x} (hx : x ≠ 0) : 0 < g v x := (hg.isGauge v).pos hx

theorem map_zero (v) : g v 0 = 0 := (hg.seminorm v).map_zero

theorem smul (v) (a : K) (x) : g v (a • x) = abv v a * g v x :=
  (hg.seminorm v).smul ..

theorem comp {f : W →ₗ[K] V} (hf : Function.Injective f) :
    Good (fun v x => g v (f x)) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨fun v => (hg.seminorm v).comp _, fun _ => hg.upper _, fun l => ?_⟩
  obtain ⟨E, hE, h⟩ := hg.lower (l.comp r)
  refine ⟨E, hE, fun v x => ?_⟩
  have hr' : r (f x) = x := LinearMap.congr_fun hr x
  simpa only [LinearMap.comp_apply, hr'] using h v (f x)

theorem submodule (S : Submodule K V) : Good (fun v (x : S) => g v x) :=
  hg.comp S.subtype_injective

variable [Laws P]

theorem upper_finite [Finite ι] (x : ι → V) :
    ∃ E, Light E ∧ ∀ v i, g v (x i) ≤ exp (E v) := by
  choose E hE h using fun i => hg.upper (x i)
  obtain ⟨F, hF, -, h'⟩ := exists_light_bound hE
  exact ⟨F, hF, fun v i => (h i v).trans (exp_le_exp.mpr <| h' v i)⟩

theorem lower_finite [Finite ι] (f : ι → V →ₗ[K] K) :
    ∃ E, Light E ∧ ∀ v x i, abv v (f i x) ≤ exp (E v) * g v x := by
  choose E hE h using fun i => hg.lower (f i)
  obtain ⟨F, hF, -, h'⟩ := exists_light_bound hE
  exact ⟨F, hF, fun v x i => (h i v x).trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr <| h' v i) (hg.nonneg ..))⟩

theorem light_log (x : V) : Light fun v => log (g v x) := by
  by_cases hx : x = 0
  · simpa only [hx, hg.map_zero, log_zero] using (light_zero (P := P))
  obtain ⟨A, hA, ha⟩ := hg.upper x
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hx
  obtain ⟨B, hB, hb⟩ := hg.lower f
  refine light_squeeze hB.neg hA (fun v => ?_) (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (ha v))
  rw [← exp_le_exp, exp_log (hg.pos v hx), exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _), mul_comm]
  simpa [hf] using hb v x

theorem hasMean_height (x : V) : HasMean (fun v => log (g v x)) (height g x) :=
  (hg.light_log _).hasMean

theorem height_zero : height g 0 = 0 := by simp [height, hg.map_zero, mean_zero]

theorem height_smul {a : K} (ha : a ≠ 0) (x : V) :
    height g (a • x) = height g x := by
  by_cases hx : x = 0
  · rw [hx, smul_zero]
  have e v : log (g v (a • x)) = log (abv v a) + log (g v x) := by
    rw [hg.smul, log_mul (by simpa) (hg.pos v hx).ne']
  unfold height
  simp_rw [e]
  exact (((hasMean_log _).add (hg.hasMean_height _)).eq).trans (zero_add _)

theorem height_le {x : V} (hx : x ≠ 0)
    {E : P → ℝ} (hE : Light E) (h : ∀ v, g v x ≤ exp (E v)) :
    height g x ≤ mean E :=
  (hg.hasMean_height x).le hE.hasMean (fun v => (log_le_iff_le_exp (hg.pos v hx)).mpr (h v))

end Good

/-! ## Sup and test gauges -/

theorem isGauge_abv (v : P) : IsGauge v (abv v) where
  toIsSeminorm := isSeminorm_abv v
  bound f := by
    refine ⟨abv v (f 1), fun x => ?_⟩
    rw [mul_comm, ← map_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

theorem good_abv [Laws P] : Good (fun v : P => abv v) where
  seminorm := isSeminorm_abv
  upper x := ⟨_, light_log x, fun _ => le_exp_log _⟩
  lower f := by
    refine ⟨_, light_log (f 1), fun v x => ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_exp_log _) ((abv v).nonneg _))
    rw [mul_comm, ← map_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

omit [AddCommGroup V] [Module K V] in
theorem copies_le {g : V → ℝ} {x : ι → V} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, g (x i) ≤ c) : copies g x ≤ c := Real.iSup_le h hc

omit [AddCommGroup V] [Module K V] in
theorem le_copies [Finite ι] (g : V → ℝ) (x : ι → V) (i : ι) :
    g (x i) ≤ copies g x := le_ciSup (Set.finite_range (fun i => g (x i))).bddAbove i

theorem IsSeminorm.copies [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g) :
    IsSeminorm v (copies (ι := ι) g) :=
  isSeminorm_iSup (fun i => hg.comp (LinearMap.proj (φ := fun _ => V) i))
    (fun _ => (Set.finite_range _).bddAbove)

theorem IsSeminorm.copies_single [Finite ι] [DecidableEq ι] {g : V → ℝ}
    (hg : IsSeminorm v g) (i : ι) (x : V) : Gauge.copies g (Pi.single i x) = g x := by
  apply le_antisymm
  · refine copies_le (hg.nonneg _) fun j => ?_
    by_cases h : j = i
    · rw [h, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, hg.map_zero]; exact hg.nonneg _
  · simpa using le_copies g (Pi.single i x) i

theorem IsSeminorm.bound_on_copies [Fintype ι] [DecidableEq ι] {g : V → ℝ}
    (hg : IsSeminorm v g) {h : W → ℝ} (hh : IsSeminorm v h)
    (f : (ι → V) →ₗ[K] W) {c : ℝ}
    (hf : ∀ y i, h (f (Pi.single i y)) ≤ exp c * g y) (x) :
    h (f x) ≤ exp (arch v (log (Fintype.card ι)) + c) * Gauge.copies g x := by
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  rw [exp_add, mul_assoc]
  exact hh.sum_bound' (mul_nonneg (exp_pos _).le (hg.copies.nonneg _))
    (fun i => (hf _ i).trans <| mul_le_mul_of_nonneg_left (le_copies g x i) (exp_pos _).le)

theorem IsGauge.copies [Finite ι] {g : V → ℝ} (hg : IsGauge v g) :
    IsGauge v (copies (ι := ι) g) := by
  refine ⟨hg.toIsSeminorm.copies, fun f => ?_⟩
  cases nonempty_fintype ι
  obtain ⟨c, hc⟩ := hg.bound_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
  exact ⟨_, hg.bound_on_copies (isSeminorm_abv _) f (c := c) hc⟩

theorem Good.copies [Laws P] [Finite ι] {g : P → V → ℝ} (hg : Good g) :
    Good (fun v => copies (ι := ι) (g v)) := by
  refine ⟨fun v => (hg.seminorm v).copies, fun x => ?_, fun f => ?_⟩
  · obtain ⟨E, hE, h⟩ := hg.upper_finite x
    exact ⟨E, hE, fun v => copies_le (exp_pos _).le (h v)⟩
  · cases nonempty_fintype ι
    obtain ⟨E, hE, h⟩ := hg.lower_finite (fun i => f.comp (LinearMap.single K (fun _ => V) i))
    exact ⟨_, (light_arch _).add hE,
      fun v => (hg.seminorm v).bound_on_copies (isSeminorm_abv _) f (c := E v) (h v)⟩

theorem sup_nonneg (v : P) (x : ι → K) : 0 ≤ sup v x :=
  iSup_nonneg (fun _ => (abv v).nonneg _)

theorem sup_le {x : ι → K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, abv v (x i) ≤ c) :
    sup v x ≤ c := Real.iSup_le h hc

theorem le_sup [Finite ι] (v : P) (x : ι → K) (i : ι) :
    abv v (x i) ≤ sup v x := le_copies _ _ _

theorem isGauge_sup [Finite ι] (v : P) : IsGauge v (sup (ι := ι) v) :=
  (isGauge_abv v).copies

theorem good_sup [Laws P] [Finite ι] : Good (sup (P := P) (ι := ι)) :=
  good_abv.copies

@[simp]
theorem sup_single [Finite ι] [DecidableEq ι] (v : P) (i : ι) (x : K) :
    sup v (Pi.single i x) = abv v x :=
  (isSeminorm_abv v).copies_single i x

/-! ## Estimates via a basis -/

theorem good_repr [Laws P] [Finite ι] (b : Basis ι K V) :
    Good (fun v : P => fun x => sup v (b.repr x)) := by
  simpa only [LinearEquiv.coe_coe, Basis.equivFun_apply] using
    (good_sup (P := P)).comp (f := b.equivFun.toLinearMap) b.equivFun.injective

@[simp]
theorem sup_repr_self [Finite ι] (v : P) (b : Basis ι K V) (i) :
    sup v (b.repr (b i)) = 1 := by simp [Finsupp.single_eq_pi_single]

theorem IsSeminorm.le_of_basis [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {x : V} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, abv v (b.repr x i) * g (b i) ≤ C) :
    g x ≤ exp (arch v (log (finrank K V))) * C := by
  cases nonempty_fintype ι
  rw [← b.sum_repr x, Module.finrank_eq_card_basis b]
  exact hg.sum_bound' hC (fun i => by rw [hg.smul]; exact h i)

theorem IsSeminorm.le_repr [Finite ι] {g : V → ℝ} (hg : IsSeminorm v g)
    (b : Basis ι K V) {c : ℝ} (h : ∀ i, g (b i) ≤ exp c) (x : V) :
    g x ≤ exp (arch v (log (finrank K V)) + c) * sup v (b.repr x) := by
  rw [exp_add, mul_assoc, mul_comm (exp c)]
  exact hg.le_of_basis b (mul_nonneg (sup_nonneg ..) (exp_pos _).le)
    (fun i => mul_le_mul (le_sup v _ i) (h i) (hg.nonneg _) (sup_nonneg ..))

theorem exists_exp_upper [Finite ι] (x : ι → ℝ) :
    ∃ c : ℝ, ∀ i, x i ≤ exp c := by
  obtain ⟨C, hC⟩ := (Set.finite_range x).bddAbove
  exact ⟨_, fun i => (hC (Set.mem_range_self i)).trans (le_exp_log _)⟩

theorem IsGauge.lower_basis [Finite ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    ∃ c : ℝ, ∀ x i, abv v (b.repr x i) ≤ exp c * g x :=
  hg.bound_finite b.coord

theorem Good.lower_basis [Laws P] [Finite ι] {g : P → V → ℝ} (hg : Good g) (b : Basis ι K V) :
    ∃ E, Light E ∧ ∀ v x i, abv v (b.repr x i) ≤ exp (E v) * g v x :=
  hg.lower_finite b.coord

theorem IsSeminorm.compare_basis [Finite ι]
    {g h : V → ℝ} (hg : IsSeminorm v g) (hh : IsSeminorm v h)
    (b : Basis ι K V) {c d : ℝ} (hc : ∀ i, g (b i) ≤ exp c)
    (hd : ∀ x i, abv v (b.repr x i) ≤ exp d * h x) (x) :
    g x ≤ exp (arch v (log (finrank K V)) + c + d) * h x := by
  refine (hg.le_repr b hc x).trans ?_
  rw [exp_add _ d, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sup_le (mul_nonneg (exp_pos _).le (hh.nonneg _)) (hd x)) (exp_pos _).le

theorem Good.bound_map [Laws P] [FiniteDimensional K V]
    {g : P → V → ℝ} {h : P → W → ℝ} (hg : Good g) (hh : Good h) (f : V →ₗ[K] W) :
    ∃ E, Light E ∧ ∀ v x, h v (f x) ≤ exp (E v) * g v x := by
  let b := Module.finBasis K V
  obtain ⟨E, hE, he⟩ := hh.upper_finite (fun i => f (b i))
  obtain ⟨F, hF, hf⟩ := hg.lower_basis b
  exact ⟨_, ((light_arch _).add hE).add hF,
    fun v => ((hh.seminorm v).comp f).compare_basis (hg.seminorm v) b (he v) (hf v)⟩

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_Det
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local and global determinant cost

* tests (bounds for the determinant of linear forms),
* change of basis and reindexing,
* height bounds and monotonicity,
* pivoting; existence of near-Auerbach bases.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι κ : Type*} {v : P}

/-! ## Evaluation matrices and determinant bounds -/

theorem evalMatrix_coord (b : Basis ι K V) (x : κ → V) :
    evalMatrix b.coord x = b.toMatrix x := rfl

variable [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem evalMatrix_coord_self (b : Basis ι K V) :
    evalMatrix b.coord b = 1 := by simp [evalMatrix_coord]

section

variable {L : Type*} [Field L] [Algebra K L]

omit [DecidableEq ι] in
theorem evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : κ → V) :
    evalMatrix f b * (b.toMatrix x).map (algebraMap K L) = evalMatrix f x := by
  ext i j
  simp only [Matrix.mul_apply, evalMatrix_apply, Matrix.map_apply, Basis.toMatrix_apply]
  simp_rw [mul_comm (f i _), ← Algebra.smul_def, ← map_smul, ← map_sum, Basis.sum_repr]

theorem det_evalMatrix_mul (b : Basis ι K V) (f : ι → V →ₗ[K] L) (x : ι → V) :
    (evalMatrix f b).det * algebraMap K L (b.det x) = (evalMatrix f x).det := by
  rw [← evalMatrix_mul b f x, Matrix.det_mul, Basis.det_apply, RingHom.map_det]
  rfl

private theorem log_factorial_le (n : ℕ) : log n.factorial ≤ n * log n := by
  rw [log_le_iff_le_exp (by exact_mod_cast n.factorial_pos), exp_nat_mul]
  exact le_trans (by exact_mod_cast n.factorial_le_pow : (n.factorial : ℝ) ≤ (n : ℝ) ^ n)
    (pow_le_pow_left₀ (by positivity) (le_exp_log _) _)

variable {α : AbsoluteValue L ℝ}

theorem abv_algebraMap (hα : IsSeminorm v α) (x : K) : α (algebraMap K L x) = abv v x := by
  simpa [Algebra.smul_def] using hα.smul x 1

theorem abv_det_le (hα : IsSeminorm v α) (M : Matrix ι ι L) (r c : ι → ℝ)
    (h : ∀ i j, α (M i j) ≤ exp (r i + c j)) :
    α M.det ≤ exp ((∑ i, r i) + (∑ j, c j) +
      Fintype.card ι * arch v (log (Fintype.card ι))) := by
  rw [Matrix.det_apply]
  refine (hα.sum_bound' (C := exp ((∑ i, r i) + (∑ j, c j)))
    (exp_pos _).le (fun σ => ?_)).trans ?_
  · rw [α.map_units_int_smul, map_prod]
    refine (Finset.prod_le_prod (fun _ _ => α.nonneg _) (fun i _ => h (σ i) i)).trans ?_
    rw [← exp_sum, Finset.sum_add_distrib, Equiv.sum_comp σ]
  · rw [← exp_add, exp_le_exp, Fintype.card_perm, add_comm, ← arch_const_mul]
    exact add_le_add le_rfl (arch_mono _ (log_factorial_le _))

end

/-! ## Local lower bound -/

theorem le_logDet {g : V → ℝ} {b : Basis ι K V} {c : ℝ}
    (h : ∀ a, c ≤ frameCost v g b a) : c ≤ logDet v g b :=
  have : Nonempty (Basis ι K V) := ⟨b⟩
  le_ciInf h

theorem det_pos (v : P) (b a : Basis ι K V) : 0 < abv v (b.det a) :=
  (abv v).pos (b.isUnit_det a).ne_zero

section

variable {L : Type*} [Field L] [Algebra K L] {α : AbsoluteValue L ℝ} {g : V → ℝ}

theorem tests_le_frameCost (hα : IsSeminorm v α)
    (f : ι → V →ₗ[K] L) (w : ι → ℝ)
    (hf : ∀ x i, α (f i x) ≤ exp (-w i) * g x)
    (b : Basis ι K V) (hd : (evalMatrix f b).det ≠ 0) (a : Basis ι K V) :
    log (α (evalMatrix f b).det) + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  have h (i j) : α (evalMatrix f a i j) ≤ exp (-w i + log (g (a j))) := by
    rw [exp_add]
    exact (hf _ i).trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)
  have H := abv_det_le hα (evalMatrix f a) (fun i => -w i) (fun j => log (g (a j))) h
  have hp := α.pos hd
  have hp' := det_pos v b a
  rw [Finset.sum_neg_distrib, ← Module.finrank_eq_card_basis b,
    ← det_evalMatrix_mul b f a, map_mul, abv_algebraMap hα,
    ← log_le_iff_le_exp (mul_pos hp hp'), log_mul hp.ne' hp'.ne'] at H
  unfold frameCost
  linear_combination H

theorem tests_le_logDet (hα : IsSeminorm v α)
    (f : ι → V →ₗ[K] L) (w : ι → ℝ)
    (hf : ∀ x i, α (f i x) ≤ exp (-w i) * g x)
    (b : Basis ι K V) (hd : (evalMatrix f b).det ≠ 0) :
    log (α (evalMatrix f b).det) + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  le_logDet (tests_le_frameCost hα f w hf b hd)

end

section

variable {g : V → ℝ}

theorem le_frameCost_of_repr (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp (-w i) * g x) (a) :
    (∑ i, w i) - finrank K V * arch v (log (finrank K V)) ≤ frameCost v g b a := by
  simpa [evalMatrix_coord_self] using tests_le_frameCost
    (g := g) (isSeminorm_abv v) b.coord w h b (by simp [evalMatrix_coord_self]) a

theorem le_logDet_of_repr (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp (-w i) * g x) :
    (∑ i, w i) - finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  le_logDet (le_frameCost_of_repr b w h)

theorem le_logDet_of_repr_const (b : Basis ι K V) (c : ℝ)
    (h : ∀ x i, abv v (b.repr x i) ≤ exp c * g x) :
    - (finrank K V * (c + arch v (log (finrank K V)))) ≤ logDet v g b := by
  have H := le_logDet_of_repr (v := v) (g := g) b (fun _ => -c) (by simpa)
  rw [Finset.sum_const, Finset.card_univ, ← Module.finrank_eq_card_basis b, nsmul_eq_mul] at H
  linear_combination H

namespace IsGauge

variable (hg : IsGauge v g)
include hg

theorem bddBelow (b : Basis ι K V) : BddBelow (Set.range (frameCost v g b)) := by
  obtain ⟨c, hc⟩ := hg.lower_basis b
  have h := le_frameCost_of_repr (v := v) (g := g) b (fun _ => -c) (by simpa)
  exact ⟨_, Set.forall_mem_range.mpr h⟩

theorem logDet_le_frameCost (b a : Basis ι K V) :
    logDet v g b ≤ frameCost v g b a :=
  ciInf_le (hg.bddBelow b) a

theorem logDet_le_sum (b : Basis ι K V) : logDet v g b ≤ ∑ i, log (g (b i)) := by
  rw [← frameCost_self v]
  exact hg.logDet_le_frameCost ..

theorem logDet_le_of_basis (b : Basis ι K V) (w : ι → ℝ)
    (h : ∀ i, g (b i) ≤ exp (w i)) : logDet v g b ≤ ∑ i, w i :=
  (hg.logDet_le_sum b).trans <| Finset.sum_le_sum
    fun i _ => (log_le_iff_le_exp (hg.pos (b.ne_zero i))).mpr (h _)

theorem logDet_le_zero (b : Basis ι K V) (h : ∀ i, g (b i) ≤ 1) : logDet v g b ≤ 0 := by
  simpa using hg.logDet_le_of_basis b (fun _ => 0) (by simpa)

end IsGauge

end

/-! ## Change of basis -/

section

variable (v : P) (g : V → ℝ) (h : W → ℝ)

theorem frameCost_change (b b' a : Basis ι K V) :
    frameCost v g b' a = frameCost v g b a + log (abv v (b.det b')) := by
  unfold frameCost
  rw [← Basis.det_mul_det b b' a, map_mul,
    log_mul (det_pos ..).ne' (det_pos ..).ne']
  ring

variable [Fintype κ] [DecidableEq κ]

theorem frameCost_reindex (e : ι ≃ κ) (b a : Basis ι K V) :
    frameCost v g (b.reindex e) (a.reindex e) = frameCost v g b a := by
  unfold frameCost
  rw [Basis.det_reindex, show a.reindex e ∘ e = ⇑a from funext (by simp)]
  rw [← Equiv.sum_comp e]
  simp

theorem logDet_reindex (e : ι ≃ κ) (b : Basis ι K V) :
    logDet v g (b.reindex e) = logDet v g b := by
  have hs : Function.Surjective (fun a : Basis ι K V => a.reindex e) :=
    fun a => ⟨a.reindex e.symm, by ext; simp⟩
  unfold logDet
  rw [← hs.iInf_comp]
  exact iInf_congr (frameCost_reindex v g e b)

end

theorem IsGauge.logDet_change {g : V → ℝ} (hg : IsGauge v g) (b b' : Basis ι K V) :
    logDet v g b' = logDet v g b + log (abv v (b.det b')) := by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    exact le_logDet (fun a => sub_le_iff_le_add.mpr
      ((hg.logDet_le_frameCost b' a).trans_eq (frameCost_change v g b b' a)))
  exact le_logDet (fun a => (add_le_add_left (hg.logDet_le_frameCost b a) _).trans_eq
    (frameCost_change v g b b' a).symm)

/-! ## Monotonicity -/

section

variable {g h : V → ℝ}

lemma log_le_of_le_exp_mul {x y c : ℝ} (hx : 0 < x) (h : x ≤ exp c * y) :
    log x ≤ log y + c := by
  rw [log_le_iff_le_exp hx, add_comm, exp_add]
  exact h.trans (mul_le_mul_of_nonneg_left (le_exp_log _) (exp_pos _).le)

namespace IsGauge

variable (hg : IsGauge v g)
include hg

theorem logDet_le_add (c : ℝ) (hle : ∀ x, g x ≤ exp c * h x) (b : Basis ι K V) :
    logDet v g b ≤ logDet v h b + finrank K V * c := by
  rw [← sub_le_iff_le_add]
  refine le_logDet fun a => sub_le_iff_le_add.mpr ((hg.logDet_le_frameCost b a).trans ?_)
  have hf := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    log_le_of_le_exp_mul (hg.pos (a.ne_zero i)) (hle _))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hf
  unfold frameCost
  rw [Module.finrank_eq_card_basis a]
  linear_combination hf

theorem logDet_scale (c : ℝ) (b : Basis ι K V) :
    logDet v (fun x => exp c * g x) b = logDet v g b + finrank K V * c := by
  apply le_antisymm
  · exact (hg.scale (exp_pos _)).logDet_le_add c (fun _ => le_rfl) b
  · rw [← le_sub_iff_add_le, sub_eq_add_neg, ← mul_neg]
    exact hg.logDet_le_add _ (fun _ => by rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]) b

end IsGauge

end

/-! ## Global cost -/

namespace Good

variable [Laws P] {g h : P → V → ℝ} (hg : Good g)
include hg

theorem light_logDet (b : Basis ι K V) : Light fun v => logDet v (g v) b := by
  obtain ⟨E, hE, he⟩ := hg.lower_basis b
  refine light_squeeze ((hE.add (light_arch _)).const_mul _).neg
    (light_sum (s := Finset.univ) (fun i _ => hg.light_log (b i)))
    (fun v => le_logDet_of_repr_const b (E v) (he v)) ?_
  exact fun v => (hg.isGauge v).logDet_le_sum b

theorem cost_eq (b : Basis ι K V) : cost g = mean (fun v => logDet v (g v) b) := by
  have : FiniteDimensional K V := b.equivFun.symm.finiteDimensional
  rw [cost, dite_eq_left this]
  let a := Module.finBasis K V
  let b' := b.reindex (b.indexEquiv a)
  have e v : logDet v (g v) b = logDet v (g v) a + log (abv v (a.det b')) :=
    (logDet_reindex ..).symm.trans ((hg.isGauge v).logDet_change a b')
  simp_rw [e]
  rw [mean_add (hg.light_logDet a) (Laws.light_log _), product_formula, add_zero]

theorem hasMean_logDet (b : Basis ι K V) :
    HasMean (fun v => logDet v (g v) b) (cost g) :=
  ⟨hg.light_logDet b, (hg.cost_eq b).symm⟩

omit [DecidableEq ι] in
theorem cost_le_sum_height (b : Basis ι K V) : cost g ≤ ∑ i, height g (b i) :=
  (hg.hasMean_logDet b).le (hasMean_sum (fun i _ => hg.hasMean_height (b i)))
    (fun v => (hg.isGauge v).logDet_le_sum b)

end Good

/-! ## Zero and rank one -/

theorem logDet_subsingleton [Subsingleton V] (v : P) (g : V → ℝ) (b : Basis ι K V) :
    logDet v g b = 0 := by
  have : IsEmpty ι := ⟨fun i => b.ne_zero i (Subsingleton.elim ..)⟩
  have : Nonempty (Basis ι K V) := ⟨b⟩
  simp [logDet, frameCost]

theorem cost_subsingleton [Laws P] [Subsingleton V] (g : P → V → ℝ) : cost g = 0 := by
  simp [cost, logDet_subsingleton, mean_zero]

theorem IsGauge.logDet_line [Unique ι] {g : V → ℝ} (hg : IsGauge v g) (b : Basis ι K V) :
    logDet v g b = log (g (b default)) := by
  have : Nonempty (Basis ι K V) := ⟨b⟩
  refine (iInf_congr (fun a => ?_)).trans ciInf_const
  have he := b.sum_repr (a default)
  have he' : (b.det a) • b default = a default := by
    rw [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
    rwa [Fintype.sum_unique] at he
  unfold frameCost
  rw [Fintype.sum_unique, ← he', hg.smul, log_mul (det_pos ..).ne' (hg.pos (b.ne_zero _)).ne']
  ring

theorem Good.cost_line [Laws P] {g : P → V → ℝ} (hg : Good g) (hr : finrank K V = 1)
    {x : V} (hx : x ≠ 0) : cost g = height g x := by
  have : FiniteDimensional K V := .of_finrank_pos (by rw [hr]; decide)
  let b := Module.finBasisOfFinrankEq K V hr
  have h := b.sum_repr x
  rw [Fintype.sum_unique] at h
  have hne : b.repr x default ≠ 0 := by
    intro hn
    rw [hn, zero_smul] at h
    exact hx h.symm
  conv_rhs => rw [← h]
  rw [hg.height_smul hne, hg.cost_eq b]
  simp_rw [fun v => (hg.isGauge v).logDet_line b]
  rfl

/-! ## The standard sup gauge -/

theorem logDet_sup_le_zero (v : P) :
    logDet v (sup v) (Pi.basisFun K ι) ≤ 0 :=
  (isGauge_sup v).logDet_le_zero _ (fun _ => by simp)

theorem le_logDet_sup (v : P) :
    - (Fintype.card ι * arch v (log (Fintype.card ι))) ≤
      logDet v (sup v) (Pi.basisFun K ι) := by
  have h (x : ι → K) (i) :
      abv v ((Pi.basisFun K ι).repr x i) ≤ exp 0 * sup v x := by
    rw [Pi.basisFun_repr, exp_zero, one_mul]
    exact le_sup ..
  simpa only [Module.finrank_pi, zero_add] using le_logDet_of_repr_const _ 0 h

/-! ## Pivoting -/

open Function (update)

theorem det_update (a : Basis ι K V) (i) (x) :
    a.det (update (⇑a) i x) = a.repr x i := by
  rw [Basis.det_apply, Basis.toMatrix_update, ← Matrix.cramer_apply]
  simp [Matrix.cramer_one]

theorem exists_basis_det (b : Basis ι K V) {x : ι → V} (h : b.det x ≠ 0) :
    ∃ a : Basis ι K V, ⇑a = x :=
  let h' := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr h)
  ⟨_, Basis.coe_mk h'.1 h'.2.ge⟩

theorem frameCost_perm (v : P) (g : V → ℝ) (b a : Basis ι K V) (e : ι ≃ ι) :
    frameCost v g b (a.reindex e) = frameCost v g b a := by
  unfold frameCost
  rw [Basis.coe_reindex, AlternatingMap.map_perm _ _ e.symm,
    AbsoluteValue.map_units_int_smul]
  exact congrArg (· - _) (e.symm.sum_comp (fun i => log (g (a i))))

theorem frame_update (v : P) (g : V → ℝ) (b a : Basis ι K V)
    {i} {x} (h : a.repr x i ≠ 0) :
    ∃ a' : Basis ι K V, ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' = frameCost v g b a +
        (log (g x) - (log (abv v (a.repr x i)) + log (g (a i)))) := by
  obtain ⟨a', he⟩ := exists_basis_det (x := update (⇑a) i x) a (by rwa [det_update])
  refine ⟨a', he, ?_⟩
  rw [frameCost_change v g a b a', frameCost_change v g a b a,
    frameCost_self, frameCost, he, det_update]
  have e :
      (∑ j, log (g (update (⇑a) i x j))) - (∑ j, log (g (a j))) =
        log (g x) - log (g (a i)) := by
    rw [← Finset.sum_sub_distrib, Fintype.sum_eq_single i, Function.update_self]
    intro j hj
    rw [Function.update_of_ne hj, sub_self]
  linear_combination e

namespace IsGauge

variable {g : V → ℝ} (hg : IsGauge v g)
include hg

/-- Pivoting with controlled cost. -/
theorem exists_exchange (b a : Basis ι K V) {x : V} (hx : x ≠ 0) :
    ∃ i, a.repr x i ≠ 0 ∧ ∃ a' : Basis ι K V,
      ⇑a' = update (⇑a) i x ∧
      frameCost v g b a' ≤ frameCost v g b a + arch v (log (finrank K V)) := by
  have : Nonempty ι := by
    by_contra! h
    exact hx (by simpa using (a.sum_repr x).symm)
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => abv v (a.repr x i) * g (a i))
  have h := hg.le_of_basis a (mul_nonneg ((abv v).nonneg _) (hg.nonneg _)) hi
  have hd : a.repr x i ≠ 0 := by
    intro he
    rw [he, map_zero, zero_mul, mul_zero] at h
    exact (hg.pos hx).not_ge h
  obtain ⟨a', he, e⟩ := frame_update v g b a hd
  refine ⟨i, hd, a', he, ?_⟩
  have hl := log_le_of_le_exp_mul (hg.pos hx) h
  rw [log_mul ((abv v).pos hd).ne' (hg.pos (a.ne_zero _)).ne'] at hl
  rw [e]
  linear_combination hl

end IsGauge

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_Operations
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quotient, dual and tensor gauges
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {v : P}

open Function (Surjective)

/-! ## Quotient -/

section

variable {p : V →ₗ[K] W} {g : V → ℝ}

theorem le_quotient (hp : Surjective p) {y : W} {c : ℝ}
    (h : ∀ x, p x = y → c ≤ g x) : c ≤ quotient g p y :=
  le_csInf (Set.Nonempty.image _ (hp y)) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

theorem le_mul_quotient (hp : Surjective p) {y : W} {c t : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, p x = y → t ≤ c * g x) : t ≤ c * quotient g p y := by
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨x, hx⟩ := hp y
    simpa using h x hx
  rw [← div_le_iff₀' hc]
  exact le_quotient hp (fun x hx => (div_le_iff₀' hc).mpr (h x hx))

theorem exists_lift_lt (hp : Surjective p) {y : W} {c : ℝ}
    (h : quotient g p y < c) : ∃ x, p x = y ∧ g x < c := by
  by_contra! hn
  exact h.not_ge (le_quotient hp hn)

namespace IsSeminorm

variable (hg : IsSeminorm v g)
include hg

theorem quotient_le (p : V →ₗ[K] W) (x) : _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.quotient g p (p x) ≤ g x :=
  csInf_le ⟨0, by rintro _ ⟨z, -, rfl⟩; exact hg.nonneg _⟩ ⟨x, rfl, rfl⟩

theorem quotient (hp : Surjective p) : IsSeminorm v (quotient g p) := by
  let q := Gauge.quotient g p
  have h0 (y) : 0 ≤ q y := le_quotient hp (fun _ _ => hg.nonneg _)
  show IsSeminorm v q
  refine ⟨h0, fun y z => ?_, fun a y => ?_, fun hv y z => ?_⟩
  · rw [← sub_le_iff_le_add]
    refine le_quotient hp ?_
    rintro x rfl
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_quotient hp ?_
    rintro w rfl
    rw [sub_le_iff_le_add', ← map_add]
    exact (hg.quotient_le p _).trans (hg.add_le ..)
  · have H (a : K) (y : W) : q (a • y) ≤ abv v a * q y := by
      apply le_mul_quotient hp ((abv v).nonneg _)
      rintro x rfl
      rw [← map_smul, ← hg.smul]
      exact hg.quotient_le ..
    apply le_antisymm (H ..)
    by_cases ha : a = 0
    · rw [ha, _root_.map_zero, zero_mul]; exact h0 _
    have h := H a⁻¹ (a • y)
    rw [inv_smul_smul₀ ha, map_inv₀, ← div_eq_inv_mul] at h
    exact (le_div_iff₀' ((abv v).pos ha)).mp h
  · by_contra h
    obtain ⟨h₁, h₂⟩ := max_lt_iff.mp (lt_of_not_ge h)
    obtain ⟨x, rfl, hx⟩ := exists_lift_lt hp h₁
    obtain ⟨w, rfl, hw⟩ := exists_lift_lt hp h₂
    exact (lt_irrefl _) (((hg.quotient_le p (x + w)).trans (hg.nonarch hv _ _)).trans_lt
      (by rw [map_add]; exact max_lt hx hw))

end IsSeminorm

theorem IsGauge.quotient (hg : IsGauge v g) (hp : Surjective p) :
    IsGauge v (quotient g p) := by
  refine ⟨hg.toIsSeminorm.quotient hp, fun f => ?_⟩
  obtain ⟨c, hc⟩ := hg.bound_exp (f.comp p)
  refine ⟨exp c, fun y => le_mul_quotient hp (exp_pos _).le ?_⟩
  rintro x rfl
  exact hc x

theorem Good.quotient {g : P → V → ℝ} (hg : Good g) (hp : Surjective p) :
    Good (fun v => quotient (g v) p) := by
  refine ⟨fun v => (hg.seminorm v).quotient hp, fun y => ?_, fun f => ?_⟩
  · obtain ⟨x, rfl⟩ := hp y
    obtain ⟨E, hE, h⟩ := hg.upper x
    exact ⟨E, hE, fun v => ((hg.seminorm v).quotient_le p _).trans (h v)⟩
  · obtain ⟨E, hE, h⟩ := hg.lower (f.comp p)
    refine ⟨E, hE, fun v y => le_mul_quotient hp (exp_pos _).le ?_⟩
    rintro x rfl
    exact h v x

end

/-! ## Dual -/

/-! ## Tensor seminorm -/

/-! ## Contractions -/

/-! ## Descent to a tensor of quotients -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_Exact
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cost and exact sequences

For induced gauges (restriction and quotient), the cost of the middle term
is at most the sum of costs, and conversely up to a dimension loss at infinity
(affecting only the archimedean places). The latter uses a pivot exchange argument.

Applications include the `Detect` lower bound and its stability under tensor product.

We also prove the cost formulas for tensor product, dual and copies.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

open Function (Exact Injective Surjective)

variable {U : Type*} [AddCommGroup U] [Module K U] {ι κ : Type*} {v : P}

section
variable {i : U →ₗ[K] V} {p : V →ₗ[K] W}

/-! ## Compatible determinants -/

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem exists_compatibleDet (hi : Injective i) (hp : Surjective p) (hip : Exact i p)
    (b : Basis ι K U) (c : Basis κ K W) : ∃ d, CompatibleDet i p b c d := by
  obtain ⟨s, hs⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨e, rfl, rfl⟩ := hip.splitInjectiveEquiv hp ⟨s,hs⟩
  refine ⟨(b.prod c).map e.symm, fun x y => ?_⟩
  rw [Basis.det_apply, Basis.det_apply, Basis.det_apply,
    ← Matrix.det_fromBlocks_zero₂₁ _ (b.toMatrix (fun j => (e (y j)).1))]
  congr 1
  ext (j|j) (k|k) <;> simp [Basis.toMatrix_apply, Basis.map_repr]

/-! ## Upper bound -/

variable {b : Basis ι K U} {c : Basis κ K W} {d : Basis (ι ⊕ κ) K V} {g : V → ℝ}

/-! ## Lower bound -/

private theorem IsGauge.adapt (hg : IsGauge v g) (hi : Injective i) (b : Basis ι K U)
    (d e : Basis (ι ⊕ κ) K V) (s : Finset ι) :
    ∃ A : Basis (ι ⊕ κ) K V, (∀ j ∈ s, A (.inl j) ∈ Set.range i) ∧
      frameCost v g d A ≤ frameCost v g d e + s.card * arch v (log (finrank K V)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨e, by simp, by simp⟩
  | insert j s hj ih =>
    obtain ⟨A, hA, hc⟩ := ih
    let f : U →ₗ[K] (s → K) := LinearMap.pi fun k => (A.coord (.inl k)).comp i
    have := b.equivFun.symm.finiteDimensional
    have hf : LinearMap.ker f ≠ ⊥ := by
      apply LinearMap.ker_ne_bot_of_finrank_lt
      rw [Module.finrank_pi, Fintype.card_coe, Module.finrank_eq_card_basis b]
      exact Finset.card_lt_univ_of_notMem hj
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
    obtain ⟨l, hl, a, ha, hca⟩ := hg.exists_exchange d A (x := i x) ((map_ne_zero_iff i hi).mpr hx0)
    refine ⟨a.reindex (Equiv.swap (.inl j) l), ?_, ?_⟩
    · intro k hk
      rw [Basis.reindex_apply, Equiv.symm_swap, ha]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [Equiv.swap_apply_left, Function.update_self]
        exact Set.mem_range_self _
      · have hkl : Sum.inl k ≠ l := by
          rintro rfl
          exact hl (congrFun (LinearMap.mem_ker.mp hx) ⟨k, hk⟩)
        have hkj : k ≠ j := fun he => hj (he ▸ hk)
        rw [Equiv.swap_apply_of_ne_of_ne (by simpa) hkl, Function.update_of_ne hkl]
        exact hA k hk
    · rw [frameCost_perm, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
      linear_combination hc + hca

theorem IsGauge.le_logDet_exact (hg : IsGauge v g)
    (h : CompatibleDet i p b c d) (hi : Injective i) (hp : Surjective p) :
    logDet v (fun x => g (i x)) b + logDet v (Gauge.quotient g p) c
      ≤ logDet v g d + finrank K U * arch v (log (finrank K V)) := by
  rw [← sub_le_iff_le_add, Module.finrank_eq_card_basis b]
  refine le_logDet fun e => sub_le_iff_le_add.mpr ?_
  obtain ⟨A, hA, he⟩ := hg.adapt hi b d e Finset.univ
  rw [Finset.card_univ] at he
  apply le_trans _ he
  choose x hx using fun j => hA j (Finset.mem_univ j)
  let y := fun j => A (.inr j)
  have hd := h x y
  rw [show Sum.elim (i ∘ x) y = ⇑A from funext <| Sum.forall.mpr ⟨hx, fun _ => rfl⟩] at hd
  have hn := (d.isUnit_det A).ne_zero
  rw [hd, mul_ne_zero_iff] at hn
  obtain ⟨a, rfl⟩ := exists_basis_det b hn.1
  obtain ⟨a', ha⟩ := exists_basis_det c hn.2
  have hq := hg.quotient hp
  apply (add_le_add ((hg.comp hi).logDet_le_frameCost b a) (hq.logDet_le_frameCost c a')).trans
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    show log (Gauge.quotient g p (a' j)) ≤ log (g (A (.inr j))) from
      Real.log_le_log (hq.pos (a'.ne_zero j)) (by rw [ha]; exact hg.quotient_le p _))
  unfold frameCost
  rw [hd, ← ha, map_mul, log_mul (det_pos ..).ne' (det_pos ..).ne', Fintype.sum_sum_type]
  simp only [hx]
  linear_combination hs

end

/-! ## Global estimates -/

namespace Good

variable [Laws P] [FiniteDimensional K V] {i : U →ₗ[K] V} {p : V →ₗ[K] W}
variable {g : P → V → ℝ} (hg : Good g)
include hg

theorem le_cost_exact (hi : Injective i) (hp : Surjective p) (hip : Exact i p) :
    cost (fun v x => g v (i x)) + cost (fun v => Gauge.quotient (g v) p)
      ≤ cost g + finrank K U * log (finrank K V) := by
  have := FiniteDimensional.of_injective i hi
  have := FiniteDimensional.of_surjective p hp
  obtain ⟨d, hd⟩ := exists_compatibleDet hi hp hip (Module.finBasis K U) (Module.finBasis K W)
  exact (((hg.comp hi).hasMean_logDet _).add ((hg.quotient hp).hasMean_logDet _)).le
    ((hg.hasMean_logDet d).add ((hasMean_arch _).const_mul _))
    (fun v => (hg.isGauge v).le_logDet_exact hd hi hp)

theorem le_cost_submodule_quotient (S : Submodule K V) :
    cost (fun v (x : S) => g v x) + cost (fun v => Gauge.quotient (g v) S.mkQ)
      ≤ cost g + finrank K S * log (finrank K V) :=
  hg.le_cost_exact (i := S.subtype) (p := S.mkQ) S.subtype_injective S.mkQ_surjective
    (LinearMap.exact_subtype_mkQ S)

end Good

/-! ## Detection -/

/-! ## Tensor detection -/

/-! ## Tensor and related cost formulas -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Places of a number field

Common API for all six papers.

* `Place K` consisting of either an `InfinitePlace K` or a `FinPlace K`
  (= a height-one prime); `PPlace K p` for the latter with fixed `p`.
* `Place.abv`, normalized so as to extend the usual absolute values on ℚ;
  `Place.weight` the corresponding weight in the absolute height (local
  degree over global degree).
* `Place.Completion` wraps the completion at `abv`. Use `algebraMap` for the
  embedding (`norm_algebraMap`).
-/

section
noncomputable section

-- APIs intended for uniform use over number fields


open NumberField IsDedekindDomain
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K]

variable {K}
variable {L : Type*} [Field L] [NumberField L]

variable {p : ℕ}

namespace Place

variable (v : Place K)

lemma deg_pos : 0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos

lemma weight_pos : 0 < v.weight := by
  rw [weight]
  have := v.deg_pos
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  positivity

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_NF
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauges over number fields

* `Place K` as a Gauge system.
* Interface (`MinkowskiLaws`) for adelic minima and counts.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical

universe u v

variable {K : Type u} [Field K] [NumberField K]

theorem mean_place (f : Place K → ℝ) :
    mean f = ∑ᶠ w, w.weight * f w := rfl

variable {V : Type v}

variable [AddCommGroup V] [Module K V]

variable (K)

theorem spanLoss_nonneg : 0 ≤ spanLoss K := le_max_left ..

theorem fieldLoss_ge : 100 ≤ fieldLoss K :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (spanLoss_nonneg _)

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Value
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fin_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qFinPlace_resPrime _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Place absolute values

* Relate normalized absolute values to Mathlib valuations; formula for the
  value on the residue characteristic.
* Characterize finite-place absolute values by ultrametricity and normalization.
* Pullback, uniqueness, integral elements, finite support.
-/

section
noncomputable section


open NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open IsDedekindDomain WithZero
open scoped NNReal
variable {p : ℕ}

namespace FinPlace

variable (v : FinPlace K)

lemma abv_eq_step {x : K} (hx : x ≠ 0) :
    v.abv x = v.step ^ log (v.valuation K x) := by
  rw [abv_eq_val, ← valToReal_exp, exp_log (by simpa)]

lemma abv_le_step_zpow_iff (x : K) (n : ℤ) :
    v.abv x ≤ v.step ^ n ↔ v.valuation K x ≤ exp n := by
  rw [abv_eq_val, ← valToReal_exp, v.valToReal_strictMono.le_iff_le]

lemma exists_abv_eq_step_zpow (n : ℤ) : ∃ x, v.abv x = v.step ^ n := by
  simp_rw [abv_eq_step_zpow_iff]
  exact v.valuation_surjective K _

lemma mem_pow_iff (x : 𝓞 K) (n : ℕ) :
    x ∈ v.asIdeal ^ n ↔ v.abv (x:K) ≤ v.step ^ (-(n:ℤ)) := by
  rw [abv_le_step_zpow_iff, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, v.intValuation_le_pow_iff_mem]

lemma isIntegral_iff (x : K) :
    IsIntegral ℤ x ↔ ∀ v : FinPlace K, v.abv x ≤ 1 := by
  refine ⟨fun h v => v.abv_le_one ⟨x,h⟩, ?_⟩
  intro h
  have hval : ∀ v : FinPlace K, v.valuation K x ≤ 1 := fun v => (v.abv_le_one_iff x).mp (h v)
  obtain ⟨y, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K x hval
  exact y.property

end FinPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Product
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.localMean_const _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fin_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.inf_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qFinPlace_resPrime _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.supNormAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sums over places

* `Place.product_formula` in additive form with weights (for absolute heights).
* `Emb.place` and counting embeddings.
* Invariance of weighted sums under extension of the field.
* Identifying weighted sums with the adelic mean.
-/

section
noncomputable section


open NumberField
open scoped Classical BigOperators

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open Function

namespace Place

lemma sum_weight_base (K : Type*) [Field K] [NumberField K] (b : Option Nat.Primes) :
    (∑ᶠ v : Place K, if v.base = b then v.weight else 0) = 1 := by
  simpa [Finset.expect_const] using (Emb.expect_place b (fun _ : Place K => 1)).symm

lemma sum_weight_inf (K : Type*) [Field K] [NumberField K] :
    (∑ v : InfinitePlace K, (inf v).weight) = 1 := by
  have hf : HasFiniteSupport (fun w : Place K => if w.base = none then w.weight else 0) :=
    (finite_base K none).subset fun w hw => of_not_not fun h => hw (ite_eq_right h)
  rw [← sum_weight_base K none, finsum_split hf]
  simp

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_NFLaws
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fin_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.inf_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qFinPlace_resPrime _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.supNormAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gauges and determinants over number fields: basics

* Height comparisons (also general systems).
* `Laws` for `Place K`.
* Gauges good off a finite set.
* Computing determinant norms via tests in the completion.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem Good.height_le_add [Laws P] {g : P → V → ℝ} {h : P → W → ℝ}
    (hg : Good g) (hh : Good h)
    {E : P → ℝ} (hE : Light E) {x : V} (hx : x ≠ 0) {y : W}
    (hle : ∀ v, g v x ≤ exp (E v) * h v y) :
    height g x ≤ height h y + mean E :=
  (hg.hasMean_height x).le ((hh.hasMean_height y).add hE.hasMean)
    (fun v => log_le_of_le_exp_mul (hg.pos v hx) (hle v))

/-! ## The mean -/

open Filter

variable [NumberField K]

theorem light_iff_eventually {f : Place K → ℝ} :
    Light f ↔ ∀ᶠ v in cofinite, f v = 0 := Iff.rfl

theorem Light.hasFiniteSupport {f : Place K → ℝ} (hf : Light f) :
    Function.HasFiniteSupport f := hf

theorem Light.hasSum {f : Place K → ℝ} (hf : Light f) :
    HasSum (fun v => v.weight * f v) (mean f) :=
  hasSum_finsum (hf.hasFiniteSupport.mul_right _)

instance instLawsPlace : Laws (Place K) where
  light_arch c := Place.finite_isInf.subset fun v hv =>
    of_not_not fun h => hv (arch_eq_zero h c)
  light_log x := Place.hasFiniteSupport_log x
  light_of_le {f g} hg h := light_iff_eventually.mpr
    ((light_iff_eventually.mp hg).mono fun v hv =>
      abs_nonpos_iff.mp ((h v).trans_eq (by rw [hv, abs_zero])))
  light_add hf hg := hf.hasFiniteSupport.add hg.hasFiniteSupport
  light_mul c {_} hf := hf.hasFiniteSupport.mul_right (fun _ => c)
  mean_arch c := by
    rw [mean_place]
    refine Eq.trans ?_ ((congrArg (· * c) (Place.sum_weight_base K none)).trans (one_mul _))
    rw [finsum_mul]
    apply finsum_congr
    intro v
    by_cases h : v.base = none
    · rw [ite_eq_left h, arch_eq h]
    · rw [ite_eq_right h, arch_eq_zero h, mul_zero, zero_mul]
  product_formula := Place.product_formula
  mean_mono hf hg h := hasSum_le
    (fun v => mul_le_mul_of_nonneg_left (h v) v.weight_pos.le) hf.hasSum hg.hasSum
  mean_add hf hg := by
    simp only [mean_place, mul_add]
    exact finsum_add_distrib (hf.hasFiniteSupport.mul_right _) (hg.hasFiniteSupport.mul_right _)
  mean_mul c {_} _ := by
    rw [mean_place, mean_place, mul_finsum]
    exact finsum_congr fun _ => mul_left_comm ..

theorem Light.eventually {f : Place K → ℝ} (hf : Light f) :
    ∀ᶠ v in cofinite, f v = 0 := hf

theorem exists_light_of_eventually {R : Place K → ℝ → Prop}
    (h : ∀ v, ∃ c, R v c) (he : ∀ᶠ v in cofinite, R v 0) :
    ∃ E, Light E ∧ ∀ v, R v (E v) := by
  choose c hc using h
  exact ⟨fun v => if R v 0 then 0 else c v, light_iff_eventually.mpr
    (he.mono fun v hv => ite_eq_left hv), fun v => by beta_reduce; split <;> [assumption; exact hc v]⟩

/-! ## The `Good` predicate via agreement at almost all places -/

theorem good_of_eventuallyEq {g h : Place K → V → ℝ}
    (hg : ∀ v, IsGauge v (g v)) (hh : Good h) (he : g =ᶠ[cofinite] h) : Good g where
  seminorm v := (hg v).toIsSeminorm
  upper x := by
    apply exists_light_of_eventually (R := fun v c => g v x ≤ exp c)
      (fun _ => ⟨_, le_exp_log _⟩)
    obtain ⟨E, hE, hbound⟩ := hh.upper x
    filter_upwards [he, hE.eventually] with v he' hE'
    rw [he', ← hE']
    exact hbound _
  lower f := by
    apply exists_light_of_eventually (R := fun v c => ∀ x, abv v (f x) ≤ exp c * g v x)
      (fun v => (hg v).bound_exp _)
    obtain ⟨E, hE, hbound⟩ := hh.lower f
    filter_upwards [he, hE.eventually] with v he' hE'
    rw [he', ← hE']
    exact hbound _

theorem Good.eventuallyEq [FiniteDimensional K V] {g h : Place K → V → ℝ}
    (hg : Good g) (hh : Good h) : g =ᶠ[cofinite] h := by
  obtain ⟨E, hE, he⟩ := hg.bound_map hh LinearMap.id
  obtain ⟨F, hF, hf⟩ := hh.bound_map hg LinearMap.id
  filter_upwards [hE.eventually, hF.eventually] with v he' hf'
  funext x
  exact le_antisymm (by simpa [hf'] using hf v x) (by simpa [he'] using he v x)

/-! ## Tests in the completion -/

variable {ι : Type*} {v : Place K}

theorem isSeminorm_completion (v : Place K) : IsSeminorm v (fun x : v.Completion => ‖x‖) where
  nonneg := norm_nonneg
  add_le := norm_add_le
  smul a x := by rw [Algebra.smul_def, norm_mul, Place.norm_algebraMap, abv_place]
  nonarch hv := by
    have := v.isUltrametricDist hv
    exact IsUltrametricDist.isNonarchimedean_norm

variable [Fintype ι] [DecidableEq ι]
variable {g : V → ℝ}

theorem denseRange_evalMatrix (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) :
    DenseRange (evalMatrix (κ := ι) f) := by
  have h₁ : Function.Surjective (evalMatrix f b * ·) :=
    fun M => ⟨_, Matrix.mul_nonsing_inv_cancel_left _ M (isUnit_iff_ne_zero.mpr hd)⟩
  have h₂ : DenseRange (fun M : Matrix ι ι K => M.map (algebraMap K v.Completion)) := by
    exact DenseRange.piMap (fun _ => DenseRange.piMap (fun _ => v.denseRange_algebraMap))
  have h := h₁.denseRange.comp h₂ (continuous_const.mul continuous_id)
  apply Dense.mono ?_ h
  rintro _ ⟨M, rfl⟩
  obtain ⟨x, rfl⟩ := b.toMatrixEquiv.surjective M
  exact ⟨x, (evalMatrix_mul b f x).symm⟩

/-- A rational basis with evaluations close to standard, in a convenient form. -/
theorem exists_basis_evalMatrix (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Basis ι K V, exp (-ε) < ‖(evalMatrix f a).det‖ ∧
      ∀ i j, ‖f i (a j)‖ ≤ exp (-w i) * exp (w j + ε) := by
  let U : Set (Matrix ι ι v.Completion) :=
    {M | exp (-ε) < ‖M.det‖ ∧ ∀ i j, ‖M i j‖ < exp (-w i) * exp (w j + ε)}
  have hop : IsOpen U := by
    simp only [U, Set.ofPred_and, Set.ofPred_forall]
    refine (isOpen_lt continuous_const continuous_id.matrix_det.norm).inter ?_
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_id.matrix_elem i j).norm continuous_const
  have hm : (1 : Matrix ι ι v.Completion) ∈ U := by
    refine ⟨by simpa, fun i j => ?_⟩
    by_cases hij : i = j
    · subst j
      rw [Matrix.one_apply_eq, norm_one, ← exp_add, neg_add_cancel_left, one_lt_exp_iff]
      exact hε
    · rw [Matrix.one_apply_ne hij, norm_zero]
      positivity
  obtain ⟨x, hxdet, hx⟩ := (denseRange_evalMatrix b f hd).exists_mem_open hop ⟨1, hm⟩
  have hb : b.det x ≠ 0 := by
    intro h
    rw [← det_evalMatrix_mul b, h, map_zero, mul_zero, norm_zero] at hxdet
    exact (exp_pos _).not_gt hxdet
  obtain ⟨a, rfl⟩ := exists_basis_det b hb
  exact ⟨a, hxdet, fun i j => (hx i j).le⟩

theorem le_logDet_weighted
    (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ)
    (h : ∀ x i, ‖f i x‖ ≤ exp (-w i) * g x) :
    log ‖(evalMatrix f b).det‖ + (∑ i, w i) -
      finrank K V * arch v (log (finrank K V)) ≤ logDet v g b :=
  tests_le_logDet (α := NormedField.toAbsoluteValue _)
    (isSeminorm_completion v) f w h b hd

theorem IsGauge.logDet_le_weighted (hg : IsGauge v g)
    (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ)
    (h : ∀ x (t : ℝ), 0 < t → (∀ i, ‖f i x‖ ≤ exp (-w i) * t) → g x ≤ t) :
    logDet v g b ≤ log ‖(evalMatrix f b).det‖ + (∑ i, w i) := by
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  let δ := ε / (1 + Fintype.card ι)
  have hδ : 0 < δ := by unfold δ; positivity
  have eδ : δ * (1 + Fintype.card ι) = ε := div_mul_cancel₀ ε (by positivity)
  obtain ⟨a, ha, hf⟩ := exists_basis_evalMatrix b f hd w hδ
  have hdet := (le_log_iff_exp_le ((exp_pos _).trans ha)).mpr ha.le
  rw [← det_evalMatrix_mul b f a, norm_mul, Place.norm_algebraMap, ← abv_place,
    log_mul (norm_ne_zero_iff.mpr hd) (det_pos ..).ne'] at hdet
  have hu := hg.logDet_le_of_basis a (fun i => w i + δ)
    (fun i => h _ _ (exp_pos _) (fun j => hf j i))
  rw [hg.logDet_change b a, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hu
  linear_combination hu + hdet + eδ

/-- Lower estimate and upper estimate (with a common log error `c` on the upper side). -/
theorem IsGauge.logDet_weighted (hg : IsGauge v g)
    (b : Basis ι K V) (f : ι → V →ₗ[K] v.Completion)
    (hd : (evalMatrix f b).det ≠ 0) (w : ι → ℝ) (c : ℝ)
    (hl : ∀ x i, ‖f i x‖ ≤ exp (-w i) * g x)
    (hu : ∀ x (t : ℝ), 0 < t → (∀ i, ‖f i x‖ ≤ exp (-w i) * t) → g x ≤ exp c * t) :
    logDet v g b - (log ‖(evalMatrix f b).det‖ + (∑ i, w i)) ∈
      Set.Icc (-(finrank K V * arch v (log (finrank K V)))) (finrank K V * c) := by
  constructor
  · linear_combination le_logDet_weighted b f hd w hl
  have h := (hg.scale (exp_pos (-c))).logDet_le_weighted b f hd w (by
    intro x t ht hx
    rw [exp_neg]
    exact (inv_mul_le_iff₀ (exp_pos _)).mpr (hu _ _ ht hx))
  rw [hg.logDet_scale] at h
  linear_combination h

/-! ## Existence of rounding budgets -/

universe u

theorem exists_roundBudget
    (s : Set (Place K)) (hs : s.Finite) :
    ∃ E, Light E ∧ (∀ v, 0 ≤ E v) ∧
      ∀ {X : Type u} (g : Place K → X → ℝ), (∀ v x, 0 ≤ g v x) →
        (∀ v ∉ s, ¬ v.IsInf → ∀ x, ∃ a : K, v.abv a = g v x) → Rounds g E := by
  let step : Place K → ℝ
    | .inf _ => 0
    | .fin w => log w.step
  let E := s.indicator step
  have hE : Light E := hs.subset (Set.support_indicator_subset ..)
  have hEn (v) : 0 ≤ E v := by
    by_cases hv : v ∈ s
    · rw [show E v = step v from Set.indicator_of_mem hv _]
      cases v with
      | inf => exact le_rfl
      | fin w => exact log_nonneg w.one_lt_step.le
    · simp [E, hv]
  refine ⟨E, hE, hEn, fun {_} g h0 hg => ⟨hE, hEn, fun v hv x => ?_⟩⟩
  by_cases hm : v ∈ s
  · rcases (h0 v x).eq_or_lt with e | e
    · exact ⟨0, by simp [← e]⟩
    cases v with
    | inf => exact (hv rfl).elim
    | fin w =>
      rw [show E _ = log w.step from Set.indicator_of_mem hm step, exp_log w.step_pos]
      obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow e w.one_lt_step
      obtain ⟨a, ha⟩ := w.exists_abv_eq_step_zpow (n+1)
      refine ⟨a, ?_⟩
      rw [Place.abv_fin, ha]
      refine ⟨h2.le, ?_⟩
      rw [zpow_add_one₀ w.step_pos.ne', mul_comm]
      exact mul_le_mul_of_nonneg_left h1 w.step_pos.le
  · obtain ⟨a, ha⟩ := hg v hm hv x
    exact ⟨a, by simp [ha, E, hm]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem sup_mem_value [Finite ι] (v : Place K) (x : ι → K) :
    ∃ a : K, v.abv a = sup v x := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0, by simp [sup]⟩
  | inr h =>
    obtain ⟨i, hi⟩ := Finite.exists_max (fun j => v.abv (x j))
    exact ⟨x i, le_antisymm (le_sup v x i) (sup_le (v.abv.nonneg _) hi)⟩

theorem Good.eventually_mem_value [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) :
    ∀ᶠ v in cofinite, ∀ x, ∃ a : K, v.abv a = g v x := by
  filter_upwards [hg.eventuallyEq (good_repr (Module.finBasis K V))] with v hv x
  rw [hv]
  exact sup_mem_value _ _

theorem Good.exists_rounds [FiniteDimensional K V]
    {g : Place K → V → ℝ} (hg : Good g) : ∃ E, Rounds g E := by
  obtain ⟨E, -, -, h⟩ := exists_roundBudget _ (eventually_cofinite.mp hg.eventually_mem_value)
  refine ⟨E, h g hg.nonneg (fun v hv _ => ?_)⟩
  exact of_not_not hv

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Geometry_MinimaBasic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Successive minima: attainment
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Module (Basis finrank)
open scoped Classical

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {S : Set V} {h : V → ℝ}

lemma mem_lowSpan {x : V} {t : ℝ} (hm : x ∈ S) (hx : h x ≤ t) :
    x ∈ lowSpan K S h t :=
  Submodule.subset_span ⟨hm, hx⟩

lemma lowSpan_le {t : ℝ} {U : Submodule K V}
    (hU : ∀ x ∈ S, h x ≤ t → x ∈ U) :
    lowSpan K S h t ≤ U :=
  Submodule.span_le.mpr fun _ hx => hU _ hx.1 hx.2

lemma lowSpan_mono : Monotone (lowSpan K S h) :=
  fun _ _ h => lowSpan_le fun _ hx hy => mem_lowSpan hx (hy.trans h)

namespace DiscreteCost

variable (d : DiscreteCost K S h)
include d

lemma exists_min {T : Set V} (hs : T ⊆ S) (hT : T.Nonempty) :
    ∃ x ∈ T, ∀ y ∈ T, h x ≤ h y := by
  obtain ⟨z, hz⟩ := hT
  have hf : (h '' {x ∈ T | h x ≤ h z}).Finite :=
    (d.finite (h z)).subset (Set.image_mono fun x hx => ⟨hs hx.1, hx.2⟩)
  obtain ⟨t, ⟨x, ⟨hx, hxz⟩, rfl⟩, hmin⟩ :=
    Set.exists_min_image _ id hf ⟨_, z, ⟨hz, le_rfl⟩, rfl⟩
  refine ⟨x, hx, fun y hy => ?_⟩
  rcases le_total (h y) (h z) with hyz | hyz
  · exact hmin (h y) ⟨y, ⟨hy, hyz⟩, rfl⟩
  · exact hxz.trans hyz

variable [FiniteDimensional K V]

private lemma greedy {n : ℕ} (hn : n ≤ finrank K V) :
    ∃ b : Fin n → V, LinearIndependent K b ∧
      ∀ i, b i ∈ S ∧
        IsLeast {t | i.val < finrank K (lowSpan K S h t)} (h (b i)) ∧
        ∀ x ∈ S, x ∉ Submodule.span K (Set.range b) → h (b i) ≤ h x := by
  induction n with
  | zero => exact ⟨0, linearIndependent_empty_type, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨b, hb, gb⟩ := ih (Nat.le_of_succ_le hn)
    let U := Submodule.span K (Set.range b)
    have hd : finrank K U = n := (finrank_span_eq_card hb).trans (Fintype.card_fin _)
    have : (S \ U).Nonempty := by
      apply Set.sdiff_nonempty.mpr
      intro hs
      have le := Submodule.span_le.mpr hs
      have q := Submodule.finrank_mono le
      rw [d.span, finrank_top, hd] at q
      exact (not_lt_of_ge q) hn
    obtain ⟨x, ⟨xs, xu⟩, hx⟩ := d.exists_min Set.sdiff_subset this
    have hli := linearIndependent_finSnoc.mpr ⟨hb, xu⟩
    let V' := Submodule.span K (Set.range (Fin.snoc b x))
    have sub : U ≤ V' := Submodule.span_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨i.castSucc, Fin.snoc_castSucc ..⟩)
    refine ⟨_, hli, ?_⟩
    refine Fin.lastCases ?_ ?_
    · rw [Fin.snoc_last]
      refine ⟨xs, ⟨?_, ?_⟩, fun y ys yu => hx y ⟨ys, fun h => yu (sub h)⟩⟩
      · have le : V' ≤ lowSpan K S h (h x) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨i, rfl⟩
          induction i using Fin.lastCases with
          | last =>
            rw [Fin.snoc_last]
            exact mem_lowSpan xs le_rfl
          | cast i =>
            rw [Fin.snoc_castSucc]
            exact mem_lowSpan (gb i).1 ((gb i).2.2 x xs xu)
        exact (show n.succ = _ from ((finrank_span_eq_card hli).trans
          (Fintype.card_fin _)).symm).le.trans (Submodule.finrank_mono le)
      · intro t ht
        by_contra! htx
        have le : lowSpan K S h t ≤ U := lowSpan_le fun y ys hy =>
          by_contra fun yu => (not_le_of_gt htx) ((hx y ⟨ys, yu⟩).trans hy)
        exact (not_lt_of_ge ((Submodule.finrank_mono le).trans hd.le)) ht
    · intro i
      rw [Fin.snoc_castSucc]
      exact ⟨(gb i).1, (gb i).2.1, fun y ys yu => (gb i).2.2 y ys (fun h => yu (sub h))⟩

/-- The minima are attained as the costs of a basis in `S`. -/
theorem exists_basis {n : ℕ} (hn : finrank K V = n) :
    ∃ b : Basis (Fin n) K V,
      (∀ i, b i ∈ S) ∧ ∀ i, h (b i) = minimum K S h i := by
  subst n
  obtain ⟨b, hb, gb⟩ := d.greedy le_rfl
  refine ⟨Basis.mk hb
    (hb.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge, ?_⟩
  rw [Basis.coe_mk]
  exact ⟨fun i => (gb i).1, fun i => (gb i).2.1.csInf_eq.symm⟩

lemma minimum_le_iff {i : ℕ} (hi : i < finrank K V) {t : ℝ} :
    minimum K S h i ≤ t ↔ i < finrank K (lowSpan K S h t) := by
  obtain ⟨b, _, gb⟩ := d.greedy le_rfl
  have hl := (gb ⟨i, hi⟩).2.1
  rw [show minimum K S h i = _ from hl.csInf_eq]
  exact ⟨fun ht => lt_of_lt_of_le hl.1 (Submodule.finrank_mono (lowSpan_mono ht)),
    fun ht => hl.2 ht⟩

lemma lt_finrank (i : ℕ) (hi : i < finrank K V) :
    i < finrank K (lowSpan K S h (minimum K S h i)) :=
  (d.minimum_le_iff hi).mp le_rfl

lemma minimum_le {i : ℕ} {t : ℝ} (ht : i < finrank K (lowSpan K S h t)) :
    minimum K S h i ≤ t :=
  (d.minimum_le_iff (ht.trans_le (Submodule.finrank_le _))).mpr ht

lemma range_filter (t : ℝ) :
    (Finset.range (finrank K V)).filter (fun i => minimum K S h i ≤ t) =
      Finset.range (finrank K (lowSpan K S h t)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨hi, ht⟩ => (d.minimum_le_iff hi).mp ht,
    fun ht => ⟨ht.trans_le (Submodule.finrank_le _), d.minimum_le ht⟩⟩

/-- Span of low vectors in a minimum basis. -/
theorem lowSpan_eq {n : ℕ} (b : Basis (Fin n) K V) (hb : ∀ i, b i ∈ S)
    (hc : ∀ i, h (b i) = minimum K S h i) (t : ℝ) :
    lowSpan K S h t = Submodule.span K
      (b '' {i : Fin n | minimum K S h i ≤ t}) := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact mem_lowSpan (hb i) ((hc i).trans_le hi)
  have hn := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin _)
  have hle := (lowSpan K S h t).finrank_le.trans_eq hn
  have : {i : Fin n | minimum K S h i ≤ t} = Set.range (Fin.castLE hle) := by
    rw [Fin.range_castLE]
    exact Set.ext fun i => d.minimum_le_iff (hn.symm ▸ i.isLt)
  rw [this, ← Set.range_comp, finrank_span_eq_card
    (b.linearIndependent.comp _ (Fin.castLE_injective hle)), Fintype.card_fin]

lemma minimum_le_of_repr {n : ℕ} (b : Basis (Fin n) K V) (hb : ∀ i, b i ∈ S)
    (hc : ∀ i, h (b i) = minimum K S h i)
    {x : V} (hx : x ∈ S) {i : Fin n} (hne : b.repr x i ≠ 0) :
    minimum K S h i ≤ h x := by
  have hmem : x ∈ lowSpan K S h (h x) := mem_lowSpan hx le_rfl
  rw [d.lowSpan_eq b hb hc, b.mem_span_image] at hmem
  exact hmem (Finsupp.mem_support_iff.mpr hne)

/-- Compare two costs via inclusion on low spans at a single price. -/
theorem minimum_compare
    {T : Set V} {k : V → ℝ} (d' : DiscreteCost K T k)
    {i : ℕ} (hi : i < finrank K V) {t : ℝ}
    (hsub : lowSpan K T k (minimum K T k i) ≤ lowSpan K S h t) :
    minimum K S h i ≤ t :=
  d.minimum_le ((d'.lt_finrank i hi).trans_le (Submodule.finrank_mono hsub))

lemma minimum_le_add
    {k : V → ℝ} (d' : DiscreteCost K S k) {C : ℝ}
    (hC : ∀ x ∈ S, x ≠ 0 → h x ≤ k x + C)
    {i : ℕ} (hi : i < finrank K V) :
    minimum K S h i ≤ minimum K S k i + C := by
  refine d.minimum_compare d' hi (lowSpan_le fun x hx ht => ?_)
  by_cases hz : x = 0
  · exact hz.symm ▸ Submodule.zero_mem _
  exact mem_lowSpan hx ((hC x hx hz).trans (by gcongr))

lemma exists_eq {i : ℕ} (hi : i < finrank K V) :
    ∃ x ∈ S, x ≠ 0 ∧ h x = minimum K S h i := by
  obtain ⟨b, hb, hc⟩ := d.exists_basis rfl
  exact ⟨b ⟨i, hi⟩, hb _, b.ne_zero _, hc _⟩

lemma minimum_zero_le {x : V} (hx : x ∈ S) (hne : x ≠ 0) :
    minimum K S h 0 ≤ h x := by
  apply d.minimum_le
  refine Submodule.one_le_finrank_iff.mpr (fun he => hne ?_)
  have hx' : x ∈ lowSpan K S h (h x) := mem_lowSpan hx le_rfl
  simpa [he] using hx'

end DiscreteCost
end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Geometry_Count
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real
open Module (Basis finrank)
open scoped Classical

open Function

universe u

namespace Parity

variable {V : Type u} [AddCommGroup V]

theorem Bound.ncard_le {B : Set V} {r} (h : Bound B r) {s : Set V} (hs : s.Finite)
    (hB : ∀ x ∈ s, ∀ y ∈ s, x - y ∈ B) : s.ncard ≤ r := by
  let := hs.fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact h _ _ Subtype.val_injective fun x y => hB x x.prop y y.prop

theorem Bound.mono {B : Set V} {r s : ℝ} (h : Bound B r) (hrs : r ≤ s) : Bound B s :=
  fun _ _ f hf hB => (h _ f hf hB).trans hrs

variable [Module.IsTorsionFree ℤ V]

theorem Bound.split {B B' : Set V} (hB : B.Finite)
    (hstep : ∀ x ∈ Submodule.span ℤ B, x + x ∈ B → x ∈ B')
    {r : ℝ} (h : Bound B' r) :
    Bound B (2 ^ finrank ℤ (Submodule.span ℤ B) * r) := by
  let M := Submodule.span ℤ B
  have : Module.Finite ℤ M := Module.Finite.span_of_finite ℤ hB
  have : Module.Free ℤ M := by infer_instance
  let := Fintype.ofFinite (ModN M 2)
  intro X _ f hf hd
  -- choose a center-or-zero
  have : ∃ v, ∀ x, f x - v ∈ B := by
    cases isEmpty_or_nonempty X
    · exact ⟨0, isEmptyElim⟩
    · exact ⟨f Classical.ofNonempty, fun x => hd x _⟩
  obtain ⟨v, hv⟩ := this
  let g (x) : M := ⟨_, Submodule.subset_span (hv x)⟩
  let color (x) := ModN.mkQ 2 (g x)
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv color), Fintype.card_sigma, Nat.cast_sum]
  have he : ∑ _c : ModN M 2, r = 2 ^ finrank ℤ M * r := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      ModN.natCard_eq]; norm_cast
  refine le_trans (Finset.sum_le_sum (fun c _ => ?_)) he.le
  obtain ⟨d, rfl⟩ := (show Function.Surjective (ModN.mkQ (G := ↥M) 2) from
    Submodule.mkQ_surjective _) c
  let Y := {x // color x = ModN.mkQ 2 d}
  have lift (x : Y) : ∃ z : M, (z : V) + z = f x - v - d := by
    obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).mp x.prop
    have hz' : z + z = g x - d := by simpa [two_smul] using hz
    exact ⟨z, congrArg Subtype.val hz'⟩
  choose z hz using lift
  have e (x y : Y) : (z x : V) - z y + ((z x : V) - z y) = f x - f y := by
    rw [sub_add_sub_comm, hz, hz]; abel
  refine h _ (fun x => z x) ?_ (fun x y =>
    hstep _ (M.sub_mem (z x).prop (z y).prop) (by rw [e]; exact hd _ _))
  intro x y hxy
  beta_reduce at hxy
  exact Subtype.ext (hf (sub_eq_zero.mp (by rw [← e, hxy, sub_self, add_zero])))

theorem bound_zero {B : Set V} (hB : B.Finite) (h : finrank ℤ (Submodule.span ℤ B) = 0) :
    Bound B 1 := by
  have := Module.Finite.span_of_finite ℤ hB
  rw [Submodule.finrank_eq_zero] at h
  intro X _ f hf hd
  have : Subsingleton X := ⟨fun x y => by
    have he : f x - f y ∈ Submodule.span ℤ B := Submodule.subset_span (hd x y)
    rw [h] at he
    exact hf (sub_eq_zero.mp he)⟩
  exact_mod_cast Fintype.card_le_one_iff_subsingleton.mpr this

variable {ι : Type*}

private theorem prod_max (s : Finset ι) (q : ι → ℝ) :
    2 ^ (s.filter (fun i => 1 ≤ q i)).card * ∏ i ∈ s, max 1 (q i) ≤
      ∏ i ∈ s, max 1 (2 * q i) := by
  rw [← Finset.prod_const, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun i _ => by split <;> positivity) (fun i _ => ?_)
  split
  next h => rw [max_eq_right h]; exact le_max_right ..
  next h => rw [max_eq_left (le_of_not_ge h), one_mul]; exact le_max_left ..

/-- Iterated splitting. Think `q t i` = radius at scale t / i-th successive
minimum. The scales can be logarithmic, etc. -/
theorem count {T : Type*} (s : Finset ι) (d : ℕ)
    (B : T → Set V) (q : T → ι → ℝ) (half : T → T)
    (hq : ∀ t i, 2 * q (half t) i = q t i)
    (hB : ∀ t, (B t).Finite)
    (hstep : ∀ t, ∀ x ∈ Submodule.span ℤ (B t), x + x ∈ B t → x ∈ B (half t))
    (hd : ∀ t, finrank ℤ (Submodule.span ℤ (B t)) ≤
      (s.filter (fun i => 1 ≤ q t i)).card * d)
    (t : T) :
    Bound (B t) ((∏ i ∈ s, max 1 (2 * q t i)) ^ d) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ i ∈ s, q t i < 2 ^ n := by
    obtain ⟨b, hb⟩ := (s.finite_toSet.image (q t)).bddAbove
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b (by norm_num : (1:ℝ) < 2)
    exact ⟨n, fun i hi => (hb ⟨i, hi, rfl⟩).trans_lt hn⟩
  induction n generalizing t with
  | zero =>
    simp only [pow_zero] at hn
    have h := hd t
    rw [Finset.filter_false_of_mem (fun i hi => (hn i hi).not_ge), Finset.card_empty, zero_mul] at h
    exact (bound_zero (hB t) (Nat.eq_zero_of_le_zero h)).mono
      (one_le_pow₀ (Finset.one_le_prod (fun _ _ => le_max_left ..)))
  | succ n ih =>
    specialize ih (half t) (fun i hi => by
      have h := hn i hi
      rw [← hq, pow_succ] at h
      linarith)
    simp_rw [hq] at ih
    refine (ih.split (hB t) (hstep t)).mono ?_
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hd t))
      (pow_nonneg (Finset.prod_nonneg (fun _ _ => by positivity)) _)).trans ?_
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity)
      (Finset.prod_nonneg (fun _ _ => by positivity))) (prod_max ..) _

end Parity

/-- Independent choice in basis directions. -/
theorem prod_le_card_of_basis {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    {S : Set V} (hS : S.Finite) (b : Basis ι K V) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (u : ι → Finset K) (hu : ∀ i, q i ≤ (u i).card)
    (h : ∀ a : ι → K, (∀ i, a i ∈ u i) → (∑ i, a i • b i) ∈ S) :
    ∏ i, q i ≤ S.ncard := by
  refine (Finset.prod_le_prod (fun i _ => hq i) (fun i _ => hu i)).trans ?_
  rw [← Nat.cast_prod, Nat.cast_le, ← Fintype.card_piFinset, Set.ncard_eq_toFinset_card S hS]
  exact Finset.card_le_card_of_injOn b.equivFun.symm
    (fun a ha => hS.mem_toFinset.mpr (by
      rw [Basis.equivFun_symm_apply]; exact h a (Fintype.mem_piFinset.mp ha)))
    b.equivFun.symm.injective.injOn

/-! ## Lattice counts -/

/-! ## Coordinate case -/

open MeasureTheory Fintype

/-! ## Mahler compactness -/

open Matrix

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Approx
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.place_abv _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fin_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.inf_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qFinPlace_resPrime _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.supNormAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Approximation, fractional ideals and completions

* Weak and strong (all finite places) approximation.
* Finite-place value groups in the completions.
* Fractional ideals via their box radii: membership, factorization,
  absolute norm.
* Maps on completions and relative degrees.
-/

section
noncomputable section


open NumberField Function Filter
open IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

namespace Place

private lemma denseRange_finite [Finite ι] {v : ι → Place K} (hv : Injective v) :
    DenseRange (algebraMap K ((i : ι) → (v i).Completion)) := by
  have h := AbsoluteValue.denseRange_algebraMap_pi (fun i => (v i).isNontrivial)
    (fun _ _ hij he => hij (hv ((isEquiv_iff_eq _ _).mp he)))
  let f (i) := (algebraMap K (v i).Completion).comp (WithAbs.equiv (v i).abv).toRingHom
  have hc i : Continuous (f i) :=
    ((v i).isometry_comp_withAbs _ (v i).norm_algebraMap).continuous
  have hd i : DenseRange (f i) := by
    apply (v i).denseRange_algebraMap.mono
    rintro _ ⟨x,rfl⟩
    exact ⟨WithAbs.toAbs _ x, rfl⟩
  exact (DenseRange.piMap hd).comp h (.piMap hc)

lemma denseRange_algebraMap_pi {v : ι → Place K} (hv : Injective v) :
    DenseRange (algebraMap K ((i : ι) → (v i).Completion)) := by
  intro y
  rw [mem_closure_iff]
  intro s hs hy
  obtain ⟨I,u,h,hle⟩ := isOpen_pi_iff.mp hs y hy
  have ho : IsOpen (Set.univ.pi fun i : I => u i) :=
    isOpen_set_pi Set.finite_univ (fun i _ => (h i i.property).1)
  obtain ⟨x,hx⟩ := (denseRange_finite (v := fun i : I => v i)
    (hv.comp Subtype.val_injective)).exists_mem_open ho
    ⟨fun i => y i, fun i _ => (h i i.property).2⟩
  exact ⟨_, hle (fun i hi => hx (i := ⟨i,hi⟩) trivial), x, rfl⟩

lemma weak_approx {v : ι → Place K} (hv : Injective v) {s : Set ι} (hs : s.Finite)
    (a : (i : ι) → (v i).Completion) {ε : ι → ℝ} (hε : ∀ i ∈ s, 0 < ε i) :
    ∃ x : K, ∀ i ∈ s, ‖algebraMap K _ x - a i‖ < ε i := by
  have ho : IsOpen (s.pi fun i => Metric.ball (a i) (ε i)) :=
    isOpen_set_pi hs (fun _ _ => Metric.isOpen_ball)
  obtain ⟨x,hx⟩ := (denseRange_algebraMap_pi hv).exists_mem_open ho
    ⟨a, fun i hi => Metric.mem_ball_self (hε i hi)⟩
  refine ⟨x, fun i hi => ?_⟩
  rw [← dist_eq_norm]
  exact hx i hi

end Place

namespace FinPlace

lemma exists_small_step (v : FinPlace K) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, v.step ^ (-(n:ℤ)) < r := by
  simp_rw [zpow_neg, zpow_natCast, ← inv_pow]
  exact exists_pow_lt_of_lt_one hr (inv_lt_one_of_one_lt₀ v.one_lt_step)

lemma crt {s : Set (FinPlace K)} (hs : s.Finite)
    (a : FinPlace K → 𝓞 K) {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v) :
    ∃ b : 𝓞 K, ∀ v ∈ s, v.abv ((b:K) - a v) < ε v := by
  choose! n hn using (fun v hv => exists_small_step v (hε v hv))
  obtain ⟨b,hb⟩ := exists_forall_sub_mem_ideal (s := hs.toFinset)
    (fun v => v.asIdeal) n (fun v _ => v.prime)
    (fun _ _ _ _ h e => h (HeightOneSpectrum.ext e)) (fun v => a v)
  refine ⟨b, fun v hv => ?_⟩
  exact ((v.mem_pow_iff _ _).mp (hb v (hs.mem_toFinset.mpr hv))).trans_lt (hn v hv)

lemma integral_cutoff {s : Set (FinPlace K)} (hs : s.Finite)
    {ε : FinPlace K → ℝ} (hε : ∀ v ∈ s, 0 < ε v)
    {R : FinPlace K → ℝ} (hR : ∀ v, 0 < R v) (hR' : ∀ᶠ v in cofinite, 1 ≤ R v) :
    ∃ b : 𝓞 K, (∀ v ∈ s, v.abv ((b:K) - 1) < ε v) ∧
      ∀ v ∉ s, v.abv (b:K) ≤ R v := by
  let e v := if v ∈ s then ε v else R v
  obtain ⟨b,hb⟩ := crt (hs.union (eventually_cofinite.mp hR'))
    (fun v => if v ∈ s then 1 else 0) (ε := e)
    (by intro v _; dsimp [e]; split; exact hε v ‹_›; exact hR v)
  refine ⟨b, fun v hv => ?_, fun v hv => ?_⟩
  · simpa [e, hv] using hb v (Or.inl hv)
  · by_cases h : 1 ≤ R v
    · exact (v.abv_le_one b).trans h
    simpa [e, hv] using (hb v (Or.inr h)).le

/-- Approximate at every finite place. The targets are integral and the radii
are at least one at all but finitely many places. -/
lemma strong_approx (a : (v : FinPlace K) → v.place.Completion)
    (ha : ∀ᶠ v in cofinite, ‖a v‖ ≤ 1)
    {R : FinPlace K → ℝ} (hR : ∀ v, 0 < R v) (hR' : ∀ᶠ v in cofinite, 1 ≤ R v) :
    ∃ x : K, ∀ v, ‖algebraMap K _ x - a v‖ ≤ R v := by
  let s := {v | ¬(‖a v‖ ≤ 1 ∧ 1 ≤ R v)}
  have hs : s.Finite := eventually_cofinite.mp (ha.and hR')
  obtain ⟨x,hx⟩ := Place.weak_approx (v := fun v => v.place)
    (fun _ _ => Place.fin.inj) hs a (ε := R) (fun v _ => hR v)
  let d v := R v / max 1 (v.abv x)
  have hd (v) : 0 < d v := div_pos (hR v) (zero_lt_one.trans_le (le_max_left _ _))
  have hd' : ∀ᶠ v in cofinite, 1 ≤ d v := by
    filter_upwards [Place.eventually_iff_fin.mp (Place.eventually_le_one x), hR'] with v hv hv'
    simpa [d, max_eq_left (show v.abv x ≤ 1 from hv)]
  obtain ⟨b,hb,hb'⟩ := integral_cutoff hs (ε := d) (fun v _ => hd v) hd hd'
  refine ⟨b * x, fun v => ?_⟩
  have h {y} (hy : v.abv y ≤ d v) :
      ‖algebraMap K v.place.Completion (y*x)‖ ≤ R v := by
    rw [Place.norm_algebraMap, map_mul]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 _) (v.abv.nonneg _)).trans
      ((le_div_iff₀ (zero_lt_one.trans_le (le_max_left _ _))).mp hy)
  by_cases hv : v ∈ s
  · rw [show (b:K)*x = ((b:K)-1)*x+x by ring, map_add, add_sub_assoc]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h (hb v hv).le) (hx v hv).le)
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (h (hb' v hv)) ?_)
    simp only [s, Set.mem_ofPred_eq, not_not] at hv
    rw [norm_neg]
    exact hv.1.trans hv.2

end FinPlace

/-! ### Fractional ideals and radii -/

open FractionalIdeal

variable {I J : FracIdeal K}

namespace FinPlace

variable (v : FinPlace K)

lemma radius_eq (hI : I ≠ 0) : v.radius I = v.step ^ (- count K v I) :=
  ite_eq_right hI

lemma radius_pos (hI : I ≠ 0) : 0 < v.radius I := by
  rw [radius_eq v hI]
  exact zpow_pos v.step_pos _

lemma radius_nonneg (I : FracIdeal K) : 0 ≤ v.radius I := by
  rcases eq_or_ne I 0 with rfl | h
  · simp
  exact (v.radius_pos h).le

lemma radius_mono : Monotone v.radius := by
  intro I J h
  rcases eq_or_ne I 0 with rfl | hI
  · rw [map_zero]
    exact v.radius_nonneg J
  have hJ : J ≠ 0 := by
    rintro rfl
    exact hI (h.antisymm I.zero_le)
  rw [radius_eq v hI, radius_eq v hJ, zpow_le_zpow_iff_right₀ v.one_lt_step, neg_le_neg_iff]
  exact count_mono K v hI h

lemma radius_span_algebraMap (z : 𝓞 K) :
    v.radius (spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K z)) = v.abv (algebraMap (𝓞 K) K z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hz' : algebraMap (𝓞 K) K z ≠ 0 := by simpa
  rw [radius_eq v (spanSingleton_ne_zero_iff.mpr hz'), ← coeIdeal_span_singleton,
    count_coe K v (by simpa), abv_eq_val, HeightOneSpectrum.valuation_of_algebraMap,
    v.intValuation_if_neg hz, valToReal_exp]

@[simp] lemma radius_span (x : K) :
    v.radius (spanSingleton (𝓞 K)⁰ x) = v.abv x := by
  obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb' : algebraMap (𝓞 K) K b ≠ 0 := by simpa using hb
  rw [div_eq_iff hb'] at e
  apply mul_right_cancel₀ (v.abv.pos hb').ne'
  rw [← map_mul v.abv, ← radius_span_algebraMap v b, ← map_mul,
    spanSingleton_mul_spanSingleton, ← e, radius_span_algebraMap]

lemma abv_le_radius {x : K} (hx : x ∈ I) : v.abv x ≤ v.radius I := by
  rw [← radius_span]
  exact v.radius_mono (spanSingleton_le_iff_mem.mpr hx)

lemma le_iff_radius_le : I ≤ J ↔ ∀ v : FinPlace K, v.radius I ≤ v.radius J := by
  refine ⟨fun h v => v.radius_mono h, fun h => ?_⟩
  rcases eq_or_ne I 0 with rfl | hI
  · exact J.zero_le
  have hJ : J ≠ 0 := by
    rintro rfl
    let w : FinPlace K := (Classical.ofNonempty : PPlace K 2).val
    exact (w.radius_pos hI).not_ge (by simpa using h w)
  suffices hle : I * J⁻¹ ≤ 1 by
    simpa [mul_assoc, inv_mul_cancel₀ hJ] using mul_le_mul_of_nonneg_right hle J.zero_le
  intro x hx
  have hi : IsIntegral ℤ x := (isIntegral_iff x).mpr (fun v => (v.abv_le_radius hx).trans (by
    rw [map_mul, map_inv₀, ← div_eq_mul_inv, div_le_one (v.radius_pos hJ)]
    exact h v))
  exact (mem_one_iff _).mpr ⟨⟨x,hi⟩,rfl⟩

lemma mem_iff_le_radius {x : K} : x ∈ I ↔ ∀ v : FinPlace K, v.abv x ≤ v.radius I := by
  rw [← spanSingleton_le_iff_mem, le_iff_radius_le]
  simp

lemma absNorm_eq_finprod (hI : I ≠ 0) :
    (absNorm I : ℝ) = ∏ᶠ w : FinPlace K, (w.radius I)⁻¹ ^ w.deg := by
  let f (w : FinPlace K) := (w.asIdeal : FracIdeal K) ^ count K w I
  have hf : HasFiniteMulSupport f := by
    apply (eventually_cofinite (p := fun w => f w = 1)).mp
    filter_upwards [finite_factors I] with w hw
    simp [f,hw]
  have h : ∏ᶠ w, f w = I := finprod_heightOneSpectrum_factorization' K hI
  let g : FracIdeal K →*₀ ℝ := (Rat.castHom ℝ).toMonoidWithZeroHom.comp absNorm
  change g I = _
  conv => lhs; rw [← h, map_finprod g hf]
  refine finprod_congr fun w => ?_
  change (absNorm ((w.asIdeal : FracIdeal K) ^ count K w I) : ℝ) = _
  rw [map_zpow₀, coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast, ← w.step_pow_deg,
    radius_eq w hI, zpow_neg, inv_inv, ← zpow_natCast, ← zpow_mul, mul_comm _ (count ..),
    zpow_mul, zpow_natCast]

lemma log_absNorm (hI : I ≠ 0) :
    Real.log (absNorm I) = ∑ᶠ w : FinPlace K, -(w.deg * Real.log (w.radius I)) := by
  rw [absNorm_eq_finprod hI,
    Real.log_finprod (fun w => pow_pos (inv_pos.mpr (w.radius_pos hI)) _)]
  exact finsum_congr (fun _ => by rw [Real.log_pow, Real.log_inv, mul_neg])

lemma le_floorLog_iff (r : ℝ) (n : ℤ) :
    n ≤ v.floorLog r ↔ v.step ^ n ≤ Real.exp r := by
  rw [floorLog, Int.le_floor, le_div_iff₀ (Real.log_pos v.one_lt_step),
    ← Real.log_le_iff_le_exp (zpow_pos v.step_pos _), Real.log_zpow]

lemma step_floorLog_le (r : ℝ) : v.step ^ (v.floorLog r) ≤ Real.exp r :=
  (v.le_floorLog_iff ..).mp le_rfl

lemma le_step_floorLog_iff (r : ℝ) (x : K) :
    v.abv x ≤ v.step ^ (v.floorLog r) ↔ v.abv x ≤ Real.exp r := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.exp_nonneg, (zpow_pos v.step_pos (v.floorLog r)).le]
  rw [v.abv_eq_step hx, zpow_le_zpow_iff_right₀ v.one_lt_step, le_floorLog_iff]

lemma step_floorLog_eq {r : ℝ} (h : ∃ x, v.abv x = Real.exp r) :
    v.step ^ (v.floorLog r) = Real.exp r := by
  obtain ⟨x,hx⟩ := h
  exact (v.step_floorLog_le r).antisymm (hx.ge.trans ((v.le_step_floorLog_iff r x).mpr hx.le))

lemma idealOfBox_ne_zero (R : FinPlace K → ℝ) : idealOfBox R ≠ 0 :=
  finprod_ne_zero (fun w => zpow_ne_zero _ (coeIdeal_ne_zero.mpr w.ne_bot))

variable {R : FinPlace K → ℝ}

lemma count_idealOfBox (hR : HasFiniteSupport R) :
    count K v (idealOfBox R) = - v.floorLog (R v) := by
  refine count_finprod K v (fun w : FinPlace K => - w.floorLog (R w)) ?_
  have h : ∀ᶠ w in cofinite, R w = 0 := eventually_cofinite.mpr hR
  filter_upwards [h] with w hw using (by rw [hw, floorLog_zero, neg_zero])

lemma radius_idealOfBox (hR : HasFiniteSupport R) :
    v.radius (idealOfBox R) = v.step ^ v.floorLog (R v) := by
  rw [radius_eq v (idealOfBox_ne_zero R), count_idealOfBox v hR, neg_neg]

lemma mem_idealOfBox (hR : HasFiniteSupport R) (x : K) :
    x ∈ idealOfBox R ↔ ∀ v : FinPlace K, v.abv x ≤ Real.exp (R v) := by
  simp_rw [mem_iff_le_radius, radius_idealOfBox _ hR, le_step_floorLog_iff]

lemma exists_fracIdeal (hR : HasFiniteSupport R)
    (hex : ∀ w : FinPlace K, ∃ x, w.abv x = Real.exp (R w)) :
    ∃ I : (FracIdeal K)ˣ,
      (∀ x ∈ I.val, ∀ w : FinPlace K, w.abv x ≤ Real.exp (R w)) ∧
      Real.log (absNorm I.val) = ∑ᶠ w : FinPlace K, -(w.deg * R w) := by
  refine ⟨Units.mk0 (idealOfBox R) (idealOfBox_ne_zero R), fun x => (mem_idealOfBox hR x).mp, ?_⟩
  change Real.log (absNorm (idealOfBox R)) = _
  rw [log_absNorm (idealOfBox_ne_zero R)]
  refine finsum_congr fun w => ?_
  rw [radius_idealOfBox w hR, w.step_floorLog_eq (hex w), Real.log_exp]

end FinPlace

/-! ### Maps on completions -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_Minkowski
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fin_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.inf_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qFinPlace_resPrime _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.supNormAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Minkowski bounds over a number field

We work directly over the field (the target centers in the field itself).
A log-radius will be assumed exact at finite places, not falling strictly
between two values. The homogeneous problem is Minkowski's theorem on a
convex body in a fractional ideal. Multiplying one such small element by
a bounded basis gives the inhomogeneous and counting versions.

For an adelic gauge, we deduce the following (the assembly node `MinkowskiLaws`):
* A representative of each line with good control at every place, and discreteness
  of costs.
* Asymptotic lower bound for counts in terms of the cost: induct by quotienting
  by a line. This uses inhomogeneous scalar counting in fibers. It avoids any
  calculation of a high-rank adelic volume.
* Upper bound by successive minima by parity splitting (as in real GoN).
* Lower bound by successive minima by combining independent vectors.
* Sum of minima estimate by comparing the asymptotic counts.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical

open Filter NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem finrank_pos : (0 : ℝ) < finrank ℚ K :=
  Nat.cast_pos.mpr Module.finrank_pos

theorem finrank_mul_mean {R : Place K → ℝ} (hR : Light R) :
    finrank ℚ K * mean R = (∑ w : InfinitePlace K, w.mult * R (.inf w)) +
      ∑ᶠ w : FinPlace K, w.deg * R (.fin w) := by
  have : finrank ℚ K * mean R = ∑ᶠ v : Place K, v.deg * R v := by
    rw [mean_place, mul_finsum]
    refine finsum_congr fun v => ?_
    rw [Place.weight, ← mul_assoc, mul_div_cancel₀ _ finrank_pos.ne']
  exact this.trans (Place.finsum_split (hR.hasFiniteSupport.mul_right _))

open mixedEmbedding MeasureTheory
open scoped NNReal ENNReal

private theorem minkowskiBound_le (I : (FracIdeal K)ˣ) :
    (minkowskiBound K I).toReal ≤
      exp (log (FractionalIdeal.absNorm I.val) +
        |log (discr K)| + finrank ℚ K) := by
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_latticeBasis]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)),
    exp_add, exp_add, mixedEmbedding.finrank]
  refine mul_le_mul (mul_le_mul (le_exp_log _) ?_ (by positivity) (by positivity))
    ?_ (by positivity) (by positivity)
  · refine (mul_le_of_le_one_left (sqrt_nonneg _)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_
    refine (le_exp_log _).trans (exp_le_exp.mpr ?_)
    rw [log_sqrt (abs_nonneg _), log_abs]
    linarith [le_abs_self (log (discr K)), abs_nonneg (log (discr K))]
  · rw [← mul_one (finrank ℚ K : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ zero_le_two (by linarith [add_one_le_exp (1:ℝ)]) _

private theorem exp_le_volume (f : InfinitePlace K → ℝ) :
    exp (∑ w, w.mult * f w) ≤
      (volume (convexBodyLT K fun w => (exp (f w)).toNNReal)).toReal := by
  rw [convexBodyLT_volume, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    NNReal.coe_prod]
  simp_rw [NNReal.coe_pow, Real.coe_toNNReal _ (exp_pos _).le, exp_sum, exp_nat_mul]
  exact le_mul_of_one_le_left (by positivity) (one_le_convexBodyLTFactor _)

theorem exists_small_scalar {R : Place K → ℝ} (hR : Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (hm : |log (discr K)| / finrank ℚ K + 1 < mean R) :
    ∃ a : K, a ≠ 0 ∧ ∀ v, v.abv a ≤ exp (R v) := by
  obtain ⟨I, hI, hlog⟩ := FinPlace.exists_fracIdeal (R := fun v => R (.fin v))
    (Place.eventually_iff_fin.mp hR.eventually)
    (fun v => hf (.fin v) (by simp))
  have h : (minkowskiBound K I).toReal <
      (volume (convexBodyLT K fun w => (exp (R (.inf w))).toNNReal)).toReal := by
    refine lt_of_lt_of_le ?_ (exp_le_volume (fun w => R (.inf w)))
    refine (minkowskiBound_le I).trans_lt (exp_lt_exp.mpr ?_)
    rw [hlog, finsum_neg_distrib]
    have hpos := finrank_pos (K := K)
    linear_combination ↑(finrank ℚ K) * hm + finrank_mul_mean hR -
      mul_div_cancel₀ |log (discr K)| hpos.ne'
  obtain ⟨x, hx, hx0, hx'⟩ := exists_ne_zero_mem_ideal_lt K I
    (lt_of_not_ge (fun he => h.not_ge (ENNReal.toReal_mono (minkowskiBound_lt_top K I).ne he)))
  refine ⟨x, hx0, ?_⟩
  rintro (w | w)
  · exact le_trans (hx' w).le (Real.coe_toNNReal _ (exp_pos _).le).le
  · exact hI x hx w

variable (K) in
theorem exists_basis_spanLoss :
    ∃ b : Basis (Fin (finrank ℚ K)) ℚ K, (∀ i, IsIntegral ℤ (b i)) ∧
      ∀ w : InfinitePlace K, (∑ i, w (b i)) ≤ exp (spanLoss K + 1) := by
  have h := lt_add_one (spanLoss K)
  rw [spanLoss] at h
  refine Exists.elim (exists_lt_of_csInf_lt ?_ ((max_lt_iff.mp h).2))
    (fun t ⟨⟨_, b, hb, h'⟩, ht⟩ => ⟨b, hb, fun w => (h' w).trans (exp_le_exp.mpr ht.le)⟩)
  let e := (integralBasis K).indexEquiv (Module.finBasis ℚ K)
  let b := (integralBasis K).reindex e
  obtain ⟨c, hc⟩ := exists_exp_upper (fun w : InfinitePlace K => ∑ i, w (b i))
  refine ⟨max 0 c, le_max_left .., b, fun i => ?_,
    fun w => (hc w).trans (exp_le_exp.mpr (le_max_right ..))⟩
  rw [show b i = integralBasis K (e.symm i) from Basis.reindex_apply .., integralBasis_apply]
  exact (RingOfIntegers.basis K (e.symm i)).prop

theorem weak_approx_inf (c : InfinitePlace K → K) (r : InfinitePlace K → ℝ)
    (hr : ∀ w, 0 < r w) : ∃ x : K, ∀ w : InfinitePlace K, w (x - c w) < r w := by
  obtain ⟨x, hx⟩ := Place.weak_approx Place.inf_injective Set.finite_univ
    (fun w => algebraMap K _ (c w)) (ε := r) (fun w _ => hr w)
  refine ⟨x, fun w => ?_⟩
  have h := hx w trivial
  rwa [← map_sub, Place.norm_algebraMap] at h

private theorem floor_shift (q : ℚ) {t : ℝ} (ht : 1 ≤ t) (n : Fin (⌊t⌋₊+1)) :
    ‖((⌊q⌋+n : ℤ) : ℚ) - q‖ ≤ t := by
  change |((_ : ℚ) : ℝ)| ≤ _
  push_cast
  have hl : (⌊q⌋ : ℝ) ≤ q := by exact_mod_cast Int.floor_le q
  have hu : (q : ℝ) < ⌊q⌋ + 1 := by exact_mod_cast Int.lt_floor_add_one q
  have hn : (n : ℝ) ≤ t :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ n.isLt)).trans (Nat.floor_le (by linarith))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem many_integral_near_inf (c : InfinitePlace K → K) {t : ℝ} (ht : 0 ≤ t) :
    ∃ s : Finset K, exp (finrank ℚ K * t) < s.card ∧
      ∀ x ∈ s, IsIntegral ℤ x ∧ ∀ w : InfinitePlace K, w (x - c w) ≤ exp (t + spanLoss K + 2) := by
  obtain ⟨b, hb, hw⟩ := exists_basis_spanLoss K
  obtain ⟨y, hy⟩ := weak_approx_inf c (fun _ => 1) (fun _ => one_pos)
  let Grid := Fin (finrank ℚ K) → Fin (⌊exp t⌋₊+1)
  let z (n : Grid) (i) : ℤ := ⌊b.repr y i⌋ + (n i)
  let x (n : Grid) := ∑ i, (z n i : ℚ) • b i
  have repr (n : Grid) (i) : b.repr (x n) i = z n i :=
    congrFun (b.repr_sum_self _) i
  have inj : Function.Injective x := by
    intro n m e
    funext i
    have : (z n i : ℚ) = z m i := by rw [← repr, e, repr]
    apply Fin.ext
    simpa [z] using this
  refine ⟨Finset.univ.image x, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, exp_nat_mul]
    push_cast
    exact pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (exp_pos _).le Module.finrank_pos.ne'
  rintro _ hx
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
  constructor
  · apply IsIntegral.sum
    intro i _
    rw [Rat.smul_def, Rat.cast_intCast]
    exact (isIntegral_algebraMap).mul (hb i)
  intro w
  have h : w (x n - y) ≤ exp (t + (spanLoss K + 1)) := by
    rw [exp_add, ← b.sum_repr (x n - y)]
    refine le_trans (b := ∑ i, w _) (w.1.sum_le ..) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw w) (exp_pos _).le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Rat.smul_def, map_mul, InfinitePlace.map_ratCast, map_sub, Finsupp.sub_apply, repr]
    exact mul_le_mul_of_nonneg_right
      (floor_shift _ (one_le_exp ht) (n i)) (w.1.nonneg _)
  rw [← sub_add_sub_cancel (x n) y,
    show t + spanLoss K + 2 = t + (spanLoss K + 1) + 1 by ring, exp_add]
  refine le_trans (b := w (x n - y) + w (y - c w)) (w.1.add_le ..) ?_
  have h1 := one_le_exp (show 0 ≤ t + (spanLoss K + 1) by linarith [spanLoss_nonneg K])
  linear_combination h + (hy w).le + h1 + exp (t + (spanLoss K + 1)) * add_one_le_exp 1

theorem cover_fin {R : Place K → ℝ} (hR : Light R)
    (c : Place K → K) (hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1) :
    ∃ x : K, ∀ v, ¬ v.IsInf → v.abv (x - c v) ≤ exp (R v) := by
  have hc' : ∀ᶠ w : FinPlace K in cofinite,
      ‖algebraMap K w.place.Completion (c w.place)‖ ≤ 1 := by
    simp_rw [Place.norm_algebraMap]
    exact Place.eventually_iff_fin.mp hc
  obtain ⟨x, hx⟩ := FinPlace.strong_approx _ hc'
    (fun w => exp_pos (R (.fin w)))
    ((Place.eventually_iff_fin.mp hR.eventually).mono (fun w hw => one_le_exp hw.ge))
  refine ⟨x, ?_⟩
  rintro (w | w) h
  · exact (h rfl).elim
  · simpa only [← map_sub, Place.norm_algebraMap] using hx w

theorem cover_many {R : Place K → ℝ} (hR : Light R)
    (hf : ∀ v : Place K, ¬ v.IsInf → ∃ a : K, v.abv a = exp (R v))
    (c : Place K → K) (hc : ∀ᶠ v : Place K in cofinite, v.abv (c v) ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hm : t + fieldLoss K - 50 ≤ mean R) :
    ∃ s : Finset K, exp (finrank ℚ K * t) < s.card ∧
      ∀ x ∈ s, ∀ v, v.abv (x - c v) ≤ exp (R v) := by
  let C := t + spanLoss K + 2
  have h := hR.hasMean.sub (hasMean_arch C)
  obtain ⟨a, ha0, ha⟩ := exists_small_scalar h.light
    (fun v hv => by rw [arch_eq_zero hv, sub_zero]; exact hf v hv)
    (by rw [h.eq]; unfold fieldLoss at hm; unfold C; linarith)
  obtain ⟨y, hy⟩ := cover_fin hR c hc
  obtain ⟨s, hcard, hs⟩ := many_integral_near_inf (fun w => (c (.inf w) - y) / a) ht
  have inj : Function.Injective (fun z => y + a * z) :=
    fun _ _ e => mul_left_cancel₀ ha0 (add_left_cancel e)
  refine ⟨s.image (fun z => y + a * z), by rw [Finset.card_image_of_injective _ inj]; exact hcard,
    fun x hx v => ?_⟩
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  specialize ha v
  match v with
  | .inf w =>
    rw [arch_eq (show (Place.inf w).IsInf from rfl)] at ha
    have he (b : K) : y + a*z - b = a * (z - (b-y)/a) := by
      rw [mul_sub, mul_div_cancel₀ _ ha0]; abel
    rw [he, map_mul]
    refine (mul_le_mul ha ((hs z hz).2 w) (w.1.nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, sub_add_cancel]
  | .fin w =>
    have hw : ¬ (Place.fin w).IsInf := by simp
    rw [arch_eq_zero hw, sub_zero] at ha
    rw [add_sub_right_comm]
    refine (w.isNonarchimedean ..).trans (max_le (hy _ hw) ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_right (w.abv.nonneg _)
      ((FinPlace.isIntegral_iff z).mp (hs z hz).1 w)).trans ha

/-! ## Finiteness -/

theorem finite_box {R : Place K → ℝ} (hR : Light R) :
    {x : K | ∀ v, v.abv x ≤ exp (R v)}.Finite := by
  have hf : Function.HasFiniteSupport (fun v : FinPlace K => -R (.fin v)) :=
    Place.eventually_iff_fin.mp hR.neg.eventually
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (FractionalIdeal.coeToSubmodule_ne_bot.mpr
      (FinPlace.idealOfBox_ne_zero (fun v => -R (.fin v))))
  obtain ⟨C, hC⟩ := exists_exp_upper
    (fun w : InfinitePlace K => w a * exp (R (.inf w)))
  refine (Embeddings.finite_of_norm_le K ℂ (exp C)).of_injOn ?_ (mul_right_injective₀ ha0).injOn
  intro x hx
  refine ⟨(FinPlace.isIntegral_iff _).mpr (fun v => ?_), fun φ => ?_⟩
  · rw [map_mul]
    refine (mul_le_mul ((FinPlace.mem_idealOfBox hf _).mp ha v) (hx (.fin v))
      (v.abv.nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add, neg_add_cancel, exp_zero]
  · rw [map_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hx (.inf (.mk φ))) (norm_nonneg _)).trans (hC (.mk φ))

variable {V : Type*}
variable {g : Place K → V → ℝ} {E : Place K → ℝ}

theorem ball_mono : Monotone (ball g) :=
  fun _ _ h _ hx v => (hx v).trans (exp_le_exp.mpr (arch_mono v h))

theorem Rounds.mean_nonneg (h : Rounds g E) : 0 ≤ mean E :=
  hasMean_zero.le h.light.hasMean h.nonneg

variable [AddCommGroup V] [Module K V]

theorem Good.zero_mem_ball (hg : Good g) (t) : (0 : V) ∈ ball g t :=
  fun v => (hg.map_zero v).trans_le (exp_pos _).le

theorem Good.height_le_of_mem (hg : Good g) {x : V} {t : ℝ}
    (hx : x ∈ ball g t) (hne : x ≠ 0) : height g x ≤ t :=
  (hg.height_le hne (light_arch t) hx).trans_eq (mean_arch _)

theorem Good.finite [FiniteDimensional K V] (hg : Good g) (t : ℝ) :
    (ball g t).Finite := by
  let b := Module.finBasis K V
  obtain ⟨E, hE, hl⟩ := hg.lower_finite b.coord
  refine (Set.Finite.pi' (fun _ => finite_box (hE.add (light_arch t)))).of_injOn
    ?_ b.equivFun.injective.injOn
  intro x hx i v
  rw [exp_add]
  exact (hl v x i).trans (mul_le_mul_of_nonneg_left (hx v) (exp_pos _).le)

theorem Good.card_pos [FiniteDimensional K V] (hg : Good g) (t : ℝ) :
    (0 : ℝ) < (ball g t).ncard :=
  Nat.cast_pos.mpr ((Set.ncard_pos (hg.finite t)).mpr ⟨_, hg.zero_mem_ball _⟩)

/-! ## Many scalar multiples -/

theorem Good.cover_smul (hg : Good g) (hE : Rounds g E) {x : V} (hx : x ≠ 0)
    {t : ℝ} (ht : height g x + baseLoss E ≤ t)
    (c : Place K → K) (hc : Function.HasFiniteSupport c) :
    ∃ s : Finset K, exp (finrank ℚ K * (t - height g x - baseLoss E)) < s.card ∧
      ∀ a ∈ s, ∀ v, g v ((a - c v) • x) ≤ exp (arch v (t - 1)) := by
  have h (v) : ∃ r, log (g v x) ≤ r ∧ r ≤ log (g v x) + E v ∧
      (¬ v.IsInf → ∃ a, v.abv a = exp r) := by
    by_cases hv : v.IsInf
    · exact ⟨_, le_rfl, le_add_of_nonneg_right (hE.nonneg v), fun hf => absurd hv hf⟩
    obtain ⟨a, ha, ha'⟩ := hE.up v hv x
    have ha0 := (hg.pos v hx).trans_le ha
    exact ⟨_, log_le_log (hg.pos v hx) ha,
      log_le_of_le_exp_mul ha0 ha', fun _ => ⟨a, (exp_log ha0).symm⟩⟩
  choose r rl ru rf using h
  have hr : Light r := by
    rw [light_iff_eventually]
    filter_upwards [(hg.light_log x).eventually, hE.light.eventually] with v h₁ h₂
    linarith [rl v, ru v]
  have hR := (hasMean_arch (t - 1)).sub hr.hasMean
  have hr' := hr.hasMean.le ((hg.hasMean_height x).add hE.light.hasMean) ru
  obtain ⟨s, hcard, hs⟩ := cover_many hR.light
    (fun v hv => by
      obtain ⟨a, ha⟩ := rf v hv
      exact ⟨a⁻¹, by rw [map_inv₀, ha, arch_eq_zero hv, zero_sub, exp_neg]⟩)
    c ((show ∀ᶠ v in cofinite, c v = 0 from hc).mono (fun v hv => by simp [hv]))
    (show 0 ≤ t - height g x - baseLoss E by linarith)
    (by rw [hR.eq, baseLoss]; linarith)
  refine ⟨s, hcard, fun a ha v => ?_⟩
  rw [hg.smul]
  refine (mul_le_mul (hs a ha v)
    ((log_le_iff_le_exp (hg.pos v hx)).mp (rl v))
    (hg.nonneg v _) (exp_pos _).le).trans ?_
  rw [← exp_add, sub_add_cancel]

theorem Good.represent (hg : Good g) (hE : Rounds g E) (x : V) :
    ∃ a : K, a ≠ 0 ∧ a • x ∈ ball g (height g x + fieldLoss K + mean E) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, one_ne_zero, by rw [smul_zero]; exact hg.zero_mem_ball _⟩
  obtain ⟨s, hcard, hs⟩ := hg.cover_smul hE hx le_rfl _ (Function.hasFiniteSupport_zero)
  rw [add_sub_cancel_left, sub_self, mul_zero, exp_zero, Nat.one_lt_cast] at hcard
  obtain ⟨a, ha, hne⟩ := (Finset.one_lt_card_iff_nontrivial.mp hcard).exists_ne 0
  refine ⟨a, hne, ball_mono (a := height g x + baseLoss E - 1)
    (by unfold baseLoss; linarith) (fun v => ?_)⟩
  simpa using hs a ha v

theorem Good.discrete [FiniteDimensional K V] (hg : Good g) :
    DiscreteCost K Set.univ (height g) where
  span := Submodule.span_univ
  finite t := by
    obtain ⟨E, hE⟩ := hg.exists_rounds
    refine ((hg.finite (t + fieldLoss K + mean E)).image (height g)).subset ?_
    rintro _ ⟨x, ⟨_, hx⟩, rfl⟩
    obtain ⟨a, ha, ha'⟩ := hg.represent hE x
    exact ⟨_, ball_mono (by gcongr) ha', hg.height_smul ha x⟩

/-! ## Counting in fibers -/

theorem exists_step_gap (w : FinPlace K) {r : ℝ} (hr : 0 < r) :
    ∃ t : ℝ, r < t ∧ ∀ a, w.abv a < t → w.abv a ≤ r := by
  obtain ⟨i, hl, hu⟩ := exists_mem_Ico_zpow hr w.one_lt_step
  refine ⟨_, hu, fun a ha => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa using hr.le
  rw [w.abv_eq_step ha0, zpow_lt_zpow_iff_right₀ w.one_lt_step, Int.lt_add_one_iff] at ha
  rw [w.abv_eq_step ha0]
  exact (zpow_right_mono₀ w.one_lt_step.le ha).trans hl

omit [NumberField K] in
theorem sub_of_mkQ_eq {x y z : V} (e : (K ∙ x).mkQ y = (K ∙ x).mkQ z) :
    ∃ a : K, a • x = y - z :=
  Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero (K ∙ x)).mp (by
    rw [← Submodule.mkQ_apply, map_sub, e, sub_self]))

theorem IsGauge.lift_eq_of_nonarch {x : V} {v : Place K} {f : V → ℝ} (hf : IsGauge v f)
    (hv : ¬ v.IsInf) (hx : x ≠ 0) (y : V ⧸ (K ∙ x)) :
    ∃ z, (K ∙ x).mkQ z = y ∧ f z = Gauge.quotient f (K ∙ x).mkQ y := by
  match v with
  | .inf _ => exact (hv rfl).elim
  | .fin w =>
    have hp := (K ∙ x).mkQ_surjective
    have hq := hf.quotient hp
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by rw [map_zero], by rw [hf.map_zero, hq.map_zero]⟩
    have hx' := hf.pos hx
    obtain ⟨t, ht, h⟩ := exists_step_gap w (div_pos (hq.pos hy) hx')
    obtain ⟨z, e, hzt⟩ := exists_lift_lt hp ((div_lt_iff₀ hx').mp ht)
    refine ⟨z, e, le_antisymm ?_ (by rw [← e]; exact hf.quotient_le ..)⟩
    by_contra! hz
    obtain ⟨u, e', hu⟩ := exists_lift_lt hp hz
    obtain ⟨a, ha⟩ := sub_of_mkQ_eq (e.trans e'.symm)
    have eaz : w.abv a * f x = f z := by
      rw [show w.abv a * f x = f (a • x) from (hf.smul ..).symm, ha, sub_eq_add_neg]
      refine le_antisymm ((hf.nonarch hv ..).trans
        (max_le le_rfl ((hf.map_neg _).trans_le hu.le))) ?_
      exact (le_max_iff.mp ((show f z = f (z + -u + u) by rw [neg_add_cancel_right]).trans_le
        (hf.nonarch hv ..))).resolve_right hu.not_ge
    have hle := (le_div_iff₀ hx').mp (h a ((mul_lt_mul_iff_left₀ hx').mp (eaz.trans_lt hzt)))
    exact hz.not_ge (eaz.symm.trans_le hle)

theorem Rounds.quotient_line (hE : Rounds g E) (hg : Good g) {x : V} (hx : x ≠ 0) :
    Rounds (fun v => quotient (g v) (K ∙ x).mkQ) E where
  light := hE.light
  nonneg := hE.nonneg
  up v hv y := by
    obtain ⟨z, -, e⟩ := (hg.isGauge v).lift_eq_of_nonarch hv hx y
    rw [← e]; exact hE.up v hv z

theorem Good.fiber_many (hg : Good g) (hE : Rounds g E) {x : V} (hx : x ≠ 0)
    {t : ℝ} (ht : height g x + baseLoss E ≤ t) {s r : ℝ} (hr : exp s + exp t ≤ exp r)
    {y : V ⧸ (K ∙ x)} (hy : y ∈ ball (fun v => Gauge.quotient (g v) (K ∙ x).mkQ) s) :
    ∃ u : Finset V, exp (finrank ℚ K * (t - height g x - baseLoss E)) ≤ u.card ∧
      ∀ z ∈ u, z ∈ ball g r ∧ (K ∙ x).mkQ z = y := by
  have hp := (K ∙ x).mkQ_surjective
  obtain ⟨z, hz⟩ := hp y
  let B (v : Place K) := exp (arch v s) + arch v (exp t / 2)
  have lift (v) : ∃ w, (K ∙ x).mkQ w = y ∧ g v w ≤ B v := by
    by_cases hv : IsArch v
    · obtain ⟨w, hw, h⟩ := exists_lift_lt hp (c := B v)
        ((hy v).trans_lt (lt_add_of_pos_right _ (by rw [arch_eq hv]; positivity)))
      exact ⟨w, hw, h.le⟩
    · obtain ⟨w, hw, e⟩ := (hg.isGauge v).lift_eq_of_nonarch hv hx y
      exact ⟨w, hw, e.trans_le ((hy v).trans (by simp [B, arch_eq_zero hv]))⟩
  choose a ha using (show ∀ v, ∃ a : K, g v (z + a • x) ≤ B v by
    intro v
    obtain ⟨w, hw, h⟩ := lift v
    obtain ⟨a, e⟩ := sub_of_mkQ_eq (hw.trans hz.symm)
    exact ⟨a, by rw [e, add_sub_cancel]; exact h⟩)
  let c (v) := if g v z ≤ B v then 0 else a v
  have hc (v) : g v (z + c v • x) ≤ B v := by
    unfold c; split
    · rwa [zero_smul, add_zero]
    · exact ha v
  have hcf : ∀ᶠ v in cofinite, c v = 0 := by
    obtain ⟨F, hF, h⟩ := hg.upper z
    filter_upwards [hF.eventually, (light_arch s).eventually,
      (light_arch (exp t / 2)).eventually] with v h1 h2 h3
    exact ite_eq_left ((h v).trans (by simp [B, h1, h2, h3]))
  obtain ⟨u, hcard, hu⟩ := hg.cover_smul hE hx ht c hcf
  have inj : Function.Injective (fun b : K => z + b • x) :=
    fun _ _ h => smul_left_injective K hx (add_left_cancel h)
  refine ⟨u.image (fun b => z + b • x), by
    rw [Finset.card_image_of_injective _ inj]; exact hcard.le, ?_⟩
  intro w hw
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨fun v => ?_, ?_⟩
  · rw [show z + b • x = z + c v • x + (b - c v) • x by
      rw [sub_smul]; abel]
    by_cases hv : IsArch v
    · refine ((hg.seminorm v).add_le ..).trans
        ((add_le_add (hc v) (hu b hb v)).trans ?_)
      have hhalf : exp (t - 1) ≤ exp t / 2 := by
        rw [exp_sub]
        gcongr
        linarith [add_one_le_exp (1:ℝ)]
      simp only [B, arch_eq hv]
      linarith only [hr, hhalf]
    · exact ((hg.seminorm v).nonarch hv ..).trans
        ((max_le_max (hc v) (hu b hb v)).trans (by simp [B, arch_eq_zero hv]))
  · have : (K ∙ x).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.mem_span_singleton_self _)
    rw [map_add, map_smul, this, smul_zero, add_zero, hz]

/-! ## Asymptotic lower count -/

private theorem card_lower {X Y : Type*} [DecidableEq Y] {s : Set X} {u : Set Y}
    (hs : s.Finite) (hu : u.Finite) (f : X → Y) {C : ℝ}
    (h : ∀ y ∈ u, ∃ w : Finset X, C ≤ w.card ∧ ∀ x ∈ w, x ∈ s ∧ f x = y) :
    u.ncard * C ≤ s.ncard := by
  rw [Set.ncard_eq_toFinset_card s hs, Set.ncard_eq_toFinset_card u hu]
  calc
    _ = ∑ _ ∈ hu.toFinset, C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ hu.toFinset, ({x ∈ hs.toFinset | f x = y}.card : ℝ) := by
      refine Finset.sum_le_sum (fun y hy => ?_)
      obtain ⟨w, hw, hw'⟩ := h y (hu.mem_toFinset.mp hy)
      exact hw.trans (Nat.cast_le.mpr (Finset.card_le_card (fun x hx =>
        Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr (hw' x hx).1, (hw' x hx).2⟩)))
    _ ≤ _ := by
      rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter]
      exact Nat.cast_le.mpr (Finset.card_filter_le ..)

variable [FiniteDimensional K V]

theorem Good.logCount_nonneg (hg : Good g) (t : ℝ) : 0 ≤ logCount g t :=
  div_nonneg (log_nonneg (by exact_mod_cast Nat.cast_pos.mp (hg.card_pos t))) finrank_pos.le

theorem Good.logCount_le_iff (hg : Good g) (t r : ℝ) :
    logCount g t ≤ r ↔ (ball g t).ncard ≤ exp (finrank ℚ K * r) := by
  rw [logCount, div_le_iff₀' finrank_pos, log_le_iff_le_exp (hg.card_pos t)]

theorem Good.le_logCount_iff (hg : Good g) (t r : ℝ) :
    r ≤ logCount g t ↔ exp (finrank ℚ K * r) ≤ (ball g t).ncard := by
  rw [logCount, le_div_iff₀' finrank_pos, le_log_iff_exp_le (hg.card_pos t)]

theorem Good.fiber_count (hg : Good g) (hE : Rounds g E) {x : V} (hx : x ≠ 0)
    {t : ℝ} (ht : height g x + baseLoss E ≤ t) {s r : ℝ} (hr : exp s + exp t ≤ exp r) :
    logCount (fun v => Gauge.quotient (g v) (K ∙ x).mkQ) s +
      (t - height g x - baseLoss E) ≤ logCount g r := by
  have hq := hg.quotient (K ∙ x).mkQ_surjective
  rw [hg.le_logCount_iff, mul_add, exp_add]
  exact (mul_le_mul_of_nonneg_right ((hq.le_logCount_iff s _).mp le_rfl)
    (exp_pos _).le).trans (card_lower (hg.finite r) (hq.finite s) (K ∙ x).mkQ
      (fun _ => hg.fiber_many hE hx ht hr))

theorem Good.eventually_le_logCount (hg : Good g) (hE : Rounds g E)
    {N : ℝ} (hN : finrank K V ≤ N) :
    ∀ᶠ t in atTop,
      finrank K V * (t - baseLoss E - log N) - cost g ≤
        logCount g (t + log (finrank K V + 1)) := by
  induction hr : finrank K V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    cases subsingleton_or_nontrivial V
    · refine Eventually.of_forall fun t => ?_
      rw [cost_subsingleton, ← hr, Module.finrank_zero_of_subsingleton,
        Nat.cast_zero, zero_mul, sub_zero]
      exact hg.logCount_nonneg _
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have hq := hg.quotient (K ∙ x).mkQ_surjective
    have hE' := hE.quotient_line hg hx
    have h1 : finrank K (K ∙ x) = 1 := finrank_span_singleton hx
    have hn := (K ∙ x).finrank_quotient_add_finrank
    rw [h1] at hn
    have hN' : finrank K (V ⧸ (K ∙ x)) ≤ N :=
      le_trans (Nat.cast_le.mpr (by omega)) hN
    have ih' := ih _ (show finrank K (V ⧸ (K ∙ x)) < n by omega) hq hE' hN' rfl
    filter_upwards [ih', eventually_ge_atTop (height g x + baseLoss E)] with t hi ht
    let z : K ∙ x := ⟨x, Submodule.mem_span_singleton_self x⟩
    have hc := hg.le_cost_submodule_quotient (K ∙ x)
    rw [(hg.submodule _).cost_line h1 (show z ≠ 0 from fun h => hx (congrArg Subtype.val h)),
      h1, Nat.cast_one, one_mul] at hc
    change height g x + _ ≤ _ at hc
    rw [← hr, ← hn, Nat.cast_add, Nat.cast_one]
    refine le_trans ?_ (hg.fiber_count hE hx ht (s := t + log (finrank K (V ⧸ (K ∙ x)) + 1))
      (by rw [exp_add, exp_add, exp_log (by positivity), exp_log (by positivity), mul_add _ _ 1,
        mul_one]; ring_nf; exact le_rfl))
    linear_combination hi + hc + log_le_log (Nat.cast_pos.mpr (by omega)) hN

/-! ## Parity upper bound -/

theorem finrank_span_int {S : Set V} (hS : S.Finite)
    (W : Submodule K V) (h : S ⊆ W) :
    finrank ℤ (Submodule.span ℤ S) ≤ finrank K W * finrank ℚ K := by
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans K
  have := Module.Finite.span_of_finite ℤ hS
  let b := Module.finBasis ℤ (Submodule.span ℤ S)
  let f : Submodule.span ℤ S →ₗ[ℤ] W :=
    Submodule.inclusion (p' := W.restrictScalars ℤ) (Submodule.span_le.mpr h)
  have hf := b.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective _))
  let := Module.compHom W (algebraMap ℚ K)
  have : Module.Finite ℚ W := Module.Finite.trans K _
  rw [mul_comm, Module.finrank_mul_finrank, ← Fintype.card_fin (finrank ℤ _)]
  exact ((LinearIndependent.iff_fractionRing ℤ ℚ).mp hf).fintype_card_le_finrank

theorem Good.finrank_ball (hg : Good g) (t) :
    finrank ℤ (Submodule.span ℤ (ball g t)) ≤
      finrank K (lowSpan K Set.univ (height g) t) * finrank ℚ K := by
  refine finrank_span_int (hg.finite t) _ (fun x hx => ?_)
  rcases eq_or_ne x 0 with rfl | h
  · exact Submodule.zero_mem _
  exact mem_lowSpan (Set.mem_univ _) (hg.height_le_of_mem hx h)

omit [FiniteDimensional K V] in
theorem Good.half (hg : Good g) (t) (x)
    (hx : x ∈ Submodule.span ℤ (ball g t)) (h : x + x ∈ ball g t) :
    x ∈ ball g (t - log 2) := by
  intro v
  by_cases hv : IsArch v
  · have h' := h v
    have h2 : abv v 2 = 2 := by
      match v with
      | .inf w =>
        change w 2 = _
        rw [← Rat.cast_ofNat, w.map_ratCast]; change |((2:ℚ):ℝ)| = 2; norm_num
      | .fin w => simp at hv
    rw [← two_smul K, hg.smul, h2, arch_eq hv] at h'
    rw [arch_eq hv, exp_sub, exp_log (by norm_num)]
    exact (le_div_iff₀' zero_lt_two).mpr h'
  · let S : AddSubgroup V :=
      { carrier := {x | g v x ≤ 1}
        zero_mem' := (hg.map_zero v).trans_le zero_le_one
        add_mem' := fun ha hb => ((hg.seminorm v).nonarch hv ..).trans (max_le ha hb)
        neg_mem' := fun ha => ((hg.seminorm v).map_neg _).trans_le ha }
    rw [arch_eq_zero hv, exp_zero]
    have hs : Submodule.span ℤ (ball g t) ≤ S.toIntSubmodule :=
      Submodule.span_le.mpr fun y hy =>
        (hy v).trans (by rw [arch_eq_zero hv, exp_zero])
    exact hs hx

theorem Good.bound (hg : Good g) (t) :
    ∀ (Y : Set V), Y.Finite → (∀ x ∈ Y, ∀ y ∈ Y, x - y ∈ ball g t) →
      Y.ncard ≤ exp (finrank ℚ K * profile g (t + log 2)) := by
  have : Module.IsTorsionFree ℤ V := Module.IsTorsionFree.trans K
  have hsplit := Parity.count (Finset.range (finrank K V)) (finrank ℚ K) (ball g)
    (fun s i => exp (s - minHeight g i)) (· - log 2)
    (fun s i => by
      rw [sub_right_comm, exp_sub, exp_log (by norm_num), mul_div_cancel₀ _ two_ne_zero])
    hg.finite hg.half (fun s => by
      simp only [one_le_exp_iff, sub_nonneg]
      rw [minHeight, hg.discrete.range_filter, Finset.card_range]
      exact hg.finrank_ball s) t
  intro Y hY h
  rw [exp_nat_mul, profile, exp_sum]
  refine (hsplit.ncard_le hY h).trans_eq (congrArg (· ^ finrank ℚ K)
    (Finset.prod_congr rfl (fun i _ => ?_)))
  rw [exp_monotone.map_max, exp_zero, add_comm t, add_sub_assoc, exp_add, exp_log (by norm_num)]

omit [FiniteDimensional K V] in
theorem profile_le {s t r : ℝ} (hr : 0 ≤ r) (h : s ≤ t + r) :
    profile g s ≤ profile g t + finrank K V * r := by
  have e : ∑ _ ∈ Finset.range (finrank K V), r = finrank K V * r := by simp
  rw [profile, profile, ← e, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => max_le
    (add_nonneg (le_max_left ..) hr)
    (le_trans (by linarith) (add_le_add_left (le_max_right ..) r))

theorem Good.logCount_le (hg : Good g) (t) :
    logCount g t ≤ profile g t + finrank K V * 2 := by
  have hlog : log 2 ≤ 1 := (log_le_iff_le_exp zero_lt_two).mpr (by linarith [add_one_le_exp (1:ℝ)])
  refine le_trans ?_ (profile_le (s := t + log 2 + log 2) zero_le_two (by linarith))
  refine (hg.logCount_le_iff ..).mpr (hg.bound _ _ (hg.finite t) ?_)
  intro x hx y hy v
  by_cases hv : IsArch v
  · refine ((hg.seminorm v).sub_le ..).trans ((add_le_add (hx v) (hy v)).trans ?_)
    rw [arch_eq hv, arch_eq hv, exp_add, exp_log (by norm_num), mul_two]
  · rw [sub_eq_add_neg, arch_eq_zero hv, ← arch_eq_zero hv t]
    exact ((hg.seminorm v).nonarch hv ..).trans
      (max_le (hx v) (((hg.seminorm v).map_neg y).trans_le (hy v)))

/-! ## Counting for all radii -/

theorem Good.le_logCount (hg : Good g) (hE : Rounds g E) (t : ℝ) :
    profile g t ≤ logCount g (t + loss (finrank K V) E) := by
  obtain ⟨b, -, he⟩ := hg.discrete.exists_basis rfl
  have h (i : Fin (finrank K V)) : ∃ u : Finset K,
      exp (finrank ℚ K * max 0 (t - minHeight g i)) ≤ u.card ∧
      ∀ a ∈ u, a • b i ∈ ball g (t + baseLoss E - 1) := by
    rw [show minHeight g i = _ from (he i).symm]
    rcases le_total t (height g (b i)) with hi | hi
    · rw [max_eq_left (sub_nonpos.mpr hi)]
      exact ⟨{0}, by simp, by simpa using hg.zero_mem_ball _⟩
    obtain ⟨u, hu, hu'⟩ := hg.cover_smul hE (b.ne_zero i)
      (t := t + baseLoss E) (by gcongr) _ Function.hasFiniteSupport_zero
    rw [add_sub_right_comm, add_sub_cancel_right] at hu
    rw [max_eq_right (sub_nonneg.mpr hi)]
    exact ⟨u, hu.le, fun a ha v => by simpa using hu' a ha v⟩
  choose u hu hu' using h
  rw [hg.le_logCount_iff, profile, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, exp_sum]
  refine prod_le_card_of_basis (hg.finite _) b (fun _ => (exp_pos _).le) u hu (fun a ha v => ?_)
  refine ((hg.seminorm v).sum_bound' (exp_pos _).le (fun i => hu' i _ (ha i) v)).trans ?_
  rw [← exp_add, exp_le_exp, ← arch_add, Fintype.card_fin]
  apply arch_mono
  have hlog : log (finrank K V) ≤ log (finrank K V + 1) := by
    rcases Nat.eq_zero_or_pos (finrank K V) with h | h
    · simp [h]
    exact log_le_log (by positivity) (by simp)
  unfold baseLoss loss
  linarith [log_natCast_nonneg (finrank K V)]

theorem Good.abs_logCount (hg : Good g) (hE : Rounds g E) (t : ℝ) :
    |logCount g t - profile g t| ≤ finrank K V * loss (finrank K V) E := by
  have hL : 2 ≤ loss (finrank K V) E := by
    unfold loss
    linarith [fieldLoss_ge K, hE.mean_nonneg, log_nonneg (show 1 ≤ (finrank K V:ℝ)+1 by simp)]
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  constructor
  · exact (hg.logCount_le t).trans (by gcongr)
  · refine (profile_le (t := t - loss (finrank K V) E) (zero_le_two.trans hL)
      (by linarith)).trans (add_le_add ?_ le_rfl)
    simpa using hg.le_logCount hE (t - loss (finrank K V) E)

/-! ## Sum of minima -/

theorem Good.cost_le_sum_min (hg : Good g) :
    cost g ≤ ∑ i ∈ Finset.range (finrank K V), minHeight g i := by
  obtain ⟨b, -, he⟩ := hg.discrete.exists_basis rfl
  rw [← Fin.sum_univ_eq_sum_range]
  exact (hg.cost_le_sum_height b).trans_eq (Finset.sum_congr rfl (fun i _ => he i))

theorem Good.sum_minHeight (hg : Good g) (hE : Rounds g E) :
    (∑ i ∈ Finset.range (finrank K V), minHeight g i) - cost g ∈
      Set.Icc 0 (finrank K V * loss (finrank K V) E) := by
  refine ⟨sub_nonneg.mpr hg.cost_le_sum_min, ?_⟩
  obtain ⟨C, hC⟩ := ((Finset.range (finrank K V)).finite_toSet.image (minHeight g)).bddAbove
  have hlog := log_nonneg (show 1 ≤ (finrank K V:ℝ)+1 by simp)
  obtain ⟨t, ht, h⟩ := ((eventually_ge_atTop C).and
    (hg.eventually_le_logCount hE (N := finrank K V + 1) (by simp))).exists
  have h' := h.trans (hg.logCount_le _)
  have he i (hi : i ∈ Finset.range (finrank K V)) :
      max 0 (t + log (finrank K V + 1) - minHeight g i) =
        t + log (finrank K V + 1) - minHeight g i :=
    max_eq_right (sub_nonneg.mpr ((hC ⟨i, hi, rfl⟩).trans
      (ht.trans (le_add_of_nonneg_right hlog))))
  rw [profile, Finset.sum_congr rfl he, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h'
  have he' : baseLoss E + 2 * log (finrank K V + 1) + 2 ≤ loss (finrank K V) E := by
    unfold baseLoss loss; linarith only [hlog]
  linear_combination h' + (finrank K V : ℝ) * he'

theorem MinkowskiLaws.assemblyStep : MinkowskiLaws where
  finite := Good.finite
  height_le hg := hg.height_le_of_mem
  represent hg := hg.represent
  discrete := Good.discrete
  sum_minHeight hg := hg.sum_minHeight
  log_count hg := hg.abs_logCount

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_SinglePlace
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Estimates singled out from an adelic mean

In particular, lower bounds from upper bounds via the product formula.
-/

section

namespace OAI.NumberTheory.Transcendence.Arith

open Real

variable {K : Type*} [Field K] [NumberField K]

namespace Gauge

variable {E : Place K → ℝ} {m : ℝ}

lemma HasMean.single_le (h : HasMean E m) (hE : ∀ v, 0 ≤ E v) (v : Place K) :
    v.weight * E v ≤ m := by
  rw [← h.2]
  exact le_hasSum h.1.hasSum v (fun w _ ↦ mul_nonneg w.weight_pos.le (hE w))

lemma HasMean.lower_bound (h : HasMean E m) {x : K}
    (hle : ∀ v, v.abv x ≤ exp (E v)) (hx : x ≠ 0) (v : Place K) :
    exp (E v - m / v.weight) ≤ v.abv x := by
  rw [← le_log_iff_exp_le (v.abv.pos hx), sub_le_comm, le_div_iff₀' v.weight_pos]
  have hs := h.sub (hasMean_log x)
  rw [sub_zero] at hs
  exact hs.single_le
    (fun w ↦ sub_nonneg.mpr ((log_le_iff_le_exp (w.abv.pos hx)).mpr (hle w))) v

end Gauge

end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_Compound
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

/- Begin excerpt. -/

section

open Set (powersetCard)

variable {m n p R S : Type*} {k l : ℕ}

namespace Matrix

open OAI.NumberTheory.Transcendence

variable [CommRing R]

/-! ## Jacobi -/

theorem jacobi_blocks [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]
    (A B : Matrix (m ⊕ n) (m ⊕ n) R) (h : A * B = 1) :
    A.det * B.toBlocks₁₁.det = A.toBlocks₂₂.det := by
  rw [← fromBlocks_toBlocks A, ← fromBlocks_toBlocks B,
    fromBlocks_multiply, ← fromBlocks_one] at h
  have eq :
      A * fromBlocks B.toBlocks₁₁ 0 B.toBlocks₂₁ (1 : Matrix n n R) =
        fromBlocks (1 : Matrix m m R) A.toBlocks₁₂ 0 A.toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks A, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, zero_add]
    congr 1
    · exact congrArg toBlocks₁₁ h
    · exact congrArg toBlocks₂₁ h
  apply_fun det at eq
  simpa only [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, mul_one, one_mul]
    using eq

section Jacobi

variable [DecidableEq m] [Fintype m] (h : l + k = Fintype.card m)

theorem det_submatrix_equivs [DecidableEq n] [Fintype n] (r c : n ≃ m)
    (A : Matrix m m R) :
    (A.submatrix r c).det = (Equiv.Perm.sign (c.symm.trans r) : ℤ) * A.det := by
  rw [← det_permute, ← det_submatrix_equiv_self c (A.submatrix _ id)]
  congr 1
  ext
  simp

/-- Jacobi's complementary minor identity. -/
theorem compound_inv_apply {A : Matrix m m R} (hA : IsUnit A.det)
    (I J : powersetCard m k) :
    (Equiv.Perm.sign ((enumSubCompl h I).symm.trans (enumSubCompl h J)) : ℤ) * A.det *
        (A⁻¹).compound k I J =
      A.compound l (Set.powersetCard.compl h J) (Set.powersetCard.compl h I) := by
  rw [← det_submatrix_equivs]
  exact jacobi_blocks _ ((A⁻¹).submatrix (enumSubCompl h I) (enumSubCompl h J)) (by
    rw [submatrix_mul_equiv, mul_nonsing_inv A hA, submatrix_one _ (enumSubCompl h J).injective])

end Jacobi

/-! ## Compound matrix action as quotient of tensor power -/

/-! ## Graded matrices -/

end Matrix
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_ComparisonPower
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor and exterior powers within a comparison family
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical Kronecker
open NumberField

variable {K n m : Type} [Field K] [Fintype n] [Fintype m]

/-! ### Reindexing -/

lemma CmpFamily.reindex (A : CmpFamily K) (e : n ≃ m) {c : Comparison K n}
    (h : A.mem c) : A.mem (c.reindex e) :=
  A.quot (.reindex e c) h

/-! ### Tensor powers -/

lemma CmpFamily.tensorPow (A : CmpFamily K) (k : ℕ) {c : Comparison K n}
    (h : A.mem c) : A.mem (c.tensorPow k) := by
  induction k with
  | zero => rw [Comparison.tensorPow]; exact A.one
  | succ k ih =>
    rw [Comparison.tensorPow]
    exact A.reindex _ (A.prod h ih)

/-! ### Exterior powers -/

lemma CmpFamily.compound (A : CmpFamily K) (k : ℕ) {c : Comparison K n}
    (h : A.mem c) : A.mem (c.compound k) :=
  A.quot (.exterior k c) (A.tensorPow k h)

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Local
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Subspace property and local test systems

Definitions for the Diophantine side of paper 6.

* `IntegerProduct`: formulation of a subspace property on integer vectors.
* `Tests`: weighted finite family of local rows.
* `Tests.Pulls`: filtered maps.
* `Tests.cost`: maximum total weight of a test basis.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods


namespace Tests

open Module

variable {K L V W : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-! ## Matrix input -/

variable {J d : Type} [Finite J]

lemma ofMatrix_apply [Fintype d] (M : Matrix J d L) (a : J → ℝ) (j : J)
    (x : d → K) :
    (ofMatrix K M a).row j x = M.mulVec (fun i => algebraMap K L (x i)) j := by
  change ((Pi.basisFun K d).constr L (M j)) x = ∑ i, _
  simp [Basis.constr_apply_fintype, Algebra.smul_def, mul_comm]

end Tests
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Greedy
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Optimal bases of local tests

Existence and properties of a greedy (maximum weight) basis, and
basic API for flags and linear maps respecting them (`Pulls`).
To compare costs via arbitrary linear combinations see also
`le_cost_of_mem_flag`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function
namespace Tests

variable {K L V W X : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d : Type}

variable {A : Tests K L V} {B : Tests K L W} {C : Tests K L X}
  {E : IntermediateField K L}

/-! ## Flags and filtered morphisms -/

lemma pre_injective (L : Type) [Field L] [Algebra K L] {f : V →ₗ[K] W}
    (hf : Surjective f) : Injective (pre L f) := by
  intro ℓ ℓ' h
  ext w
  obtain ⟨v, rfl⟩ := hf w
  exact DFunLike.congr_fun h v

lemma Spans.restrict (h : A.Spans) (U : Submodule K V) : (A.restrict U).Spans :=
  h.comp U.subtype_injective

lemma DefinedOver.comp (h : B.DefinedOver E) (f : V →ₗ[K] W) :
    (B.comp f).DefinedOver E := fun j x => h j (f x)

lemma DefinedOver.sub (h : A.DefinedOver E) [Finite J] (r : J → A.ι) :
    (A.sub r).DefinedOver E := fun j => h (r j)

lemma row_mem_flag_of_le {i : A.ι} {s : ℝ} (h : s ≤ A.wt i) :
    A.row i ∈ A.flag s :=
  Submodule.subset_span ⟨i,h,rfl⟩

lemma row_mem_flag (A : Tests K L V) (i) : A.row i ∈ A.flag (A.wt i) :=
  row_mem_flag_of_le le_rfl

lemma flag_le_iff {s : ℝ} {p : Submodule L (V →ₗ[K] L)} :
    A.flag s ≤ p ↔ ∀ i, s ≤ A.wt i → A.row i ∈ p := by
  constructor
  · exact fun h _ hi => h (row_mem_flag_of_le hi)
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi

lemma flag_antitone (A : Tests K L V) : Antitone A.flag :=
  fun _ _ h => flag_le_iff.mpr fun _ hi => row_mem_flag_of_le (h.trans hi)

lemma Spans.flag_eq_top (h : A.Spans) {s : ℝ} (hw : ∀ i, s ≤ A.wt i) :
    A.flag s = ⊤ := by
  apply top_unique
  calc
    _ = _ := h.symm
    _ ≤ _ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact row_mem_flag_of_le (hw i)

lemma Pulls.mem {f : V →ₗ[K] W} (h : A.Pulls B f) {s} {ℓ} (hℓ : ℓ ∈ B.flag s) :
    ℓ.comp f ∈ A.flag s := by
  have : B.flag s ≤ (A.flag s).comap (pre L f) :=
    flag_le_iff.mpr fun i hi => A.flag_antitone hi (h i)
  exact this hℓ

lemma Pulls.trans {f : V →ₗ[K] W} {g : W →ₗ[K] X} (h : A.Pulls B f) (k : B.Pulls C g) :
    A.Pulls C (g.comp f) :=
  fun i => h.mem (k i)

lemma Pulls.refl (A : Tests K L V) : A.Pulls A LinearMap.id :=
  fun i => A.row_mem_flag i

lemma pulls_comp (B : Tests K L W) (f : V →ₗ[K] W) : (B.comp f).Pulls B f :=
  fun i => (B.comp f).row_mem_flag i

lemma pulls_restrict (A : Tests K L V) (U : Submodule K V) : (A.restrict U).Pulls A U.subtype :=
  A.pulls_comp _

lemma pulls_sub (A : Tests K L V) [Finite J] (r : J → A.ι) :
    A.Pulls (A.sub r) LinearMap.id :=
  fun j => A.row_mem_flag (r j)

lemma Pulls.of_comp {f : V →ₗ[K] W} {g : W →ₗ[K] X} (h : A.Pulls C (g.comp f)) :
    A.Pulls (C.comp g) f :=
  fun i => h i

/-! ## Bases -/

lemma IsBasis.injective [Finite J] {r : J → A.ι} (h : A.IsBasis r) : Injective r :=
  fun _ _ h' => h.2.injective (congrArg A.row h')

lemma IsBasis.coe_basis [Finite J] {r : J → A.ι} (h : A.IsBasis r) :
    (h.basis : J → _) = A.row ∘ r := by
  simp [basis]

lemma IsBasis.basis_apply [Finite J] {r : J → A.ι} (h : A.IsBasis r) (j) :
    h.basis j = A.row (r j) :=
  congrFun h.coe_basis _

section
variable [FiniteDimensional K V]

lemma Optimal.reindex [Fintype J] {r : J → A.ι} (h : A.Optimal r)
    {I : Type} [Fintype I] (e : I ≃ J) : A.Optimal (r ∘ e) :=
  ⟨h.isBasis.reindex e, (e.sum_comp (A.wt ∘ r)).trans h.sum_eq⟩

omit [FiniteDimensional K V] in
private lemma candidates_finite (A : Tests K L V) :
    Set.Finite {b | ∃ r : Fin (finrank K V) → A.ι, A.IsBasis r ∧ ∑ i, A.wt (r i) = b} := by
  refine (Set.finite_range (fun r : Fin (finrank K V) → A.ι => ∑ i, A.wt (r i))).subset ?_
  rintro _ ⟨r, _, rfl⟩
  exact ⟨r,rfl⟩

lemma Spans.exists_optimal (h : A.Spans) :
    ∃ r : Fin (finrank K V) → A.ι, A.Optimal r := by
  obtain ⟨u,hu⟩ := h.exists_isBasis
  obtain ⟨r,hr,he⟩ := Set.Nonempty.csSup_mem (by exact ⟨_,u,hu,rfl⟩) A.candidates_finite
  exact ⟨r,hr,he⟩

lemma Spans.exists_optimal' (h : A.Spans) [Fintype J] (hc : Fintype.card J = finrank K V) :
    ∃ r : J → A.ι, A.Optimal r := by
  obtain ⟨_,hr⟩ := h.exists_optimal
  exact ⟨_,hr.reindex (Fintype.equivFinOfCardEq hc)⟩

lemma IsBasis.le_cost [Fintype J] {r : J → A.ι} (h : A.IsBasis r) :
    ∑ i, A.wt (r i) ≤ A.cost := by
  let e := (Fintype.equivFinOfCardEq h.card).symm
  exact le_csSup A.candidates_finite.bddAbove ⟨_, h.reindex e, e.sum_comp (A.wt ∘ r)⟩

lemma Spans.cost_eq_sum [Fintype A.ι] (h : A.Spans)
    (hc : Fintype.card A.ι = finrank K V) : A.cost = ∑ i, A.wt i := by
  obtain ⟨r,hr⟩ := h.exists_optimal' hc
  rw [← hr.sum_eq]
  exact (Equiv.ofBijective r
    ⟨hr.isBasis.injective, Finite.injective_iff_surjective.mp hr.isBasis.injective⟩).sum_comp A.wt

lemma Spans.cost_dim_zero (h : A.Spans) (hc : finrank K V = 0) : A.cost = 0 := by
  obtain ⟨r,hr⟩ := h.exists_optimal
  have : IsEmpty (Fin (finrank K V)) := by rw [hc]; infer_instance
  rw [← hr.sum_eq, Finset.univ_eq_empty, Finset.sum_empty]

/-! ## Exchange -/

omit [FiniteDimensional K V] in
lemma update_li [DecidableEq J] (b : Basis J K V) {x : V} {i : J}
    (hx : b.repr x i ≠ 0) : LinearIndependent K (update (b : J → V) i x) := by
  refine b.linearIndependent.update _ _ ⟨1, one_mem _, b.repr x, mem_nonZeroDivisors_of_ne_zero hx, ?_⟩
  rw [one_smul, b.linearCombination_repr]

variable [Fintype J]

lemma sum_apply_update {α : Type} [DecidableEq J] (f : α → ℝ) (g : J → α) (i : J) (x : α) :
    ∑ j, f (update g i x j) = f x - f (g i) + ∑ j, f (g j) := by
  change (∑ j, (f ∘ update g i x) j) = _
  rw [comp_update, Finset.sum_update_of_mem (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => f (g j)) (Finset.mem_univ i),
    ← Finset.erase_eq]
  rw [← add_assoc, sub_add_cancel]
  rfl

namespace Optimal

variable {r : J → A.ι}

/-- In the expansion of any row in a greedy basis, only terms of
at least that weight occur. -/
lemma wt_le (h : A.Optimal r) {i : J} {j : A.ι}
    (hc : h.isBasis.basis.repr (A.row j) i ≠ 0) : A.wt j ≤ A.wt (r i) := by
  classical
  have : A.IsBasis (update r i j) := by
    apply isBasis_of_li h.isBasis.card
    rw [comp_update, ← h.isBasis.coe_basis]
    exact update_li _ hc
  have hb := this.le_cost
  rw [sum_apply_update, h.sum_eq, add_le_iff_nonpos_left] at hb
  exact sub_nonpos.mp hb

lemma repr_eq_zero (h : A.Optimal r) {s : ℝ} {ℓ} (hℓ : ℓ ∈ A.flag s)
    {i : J} (hi : A.wt (r i) < s) : h.isBasis.basis.repr ℓ i = 0 := by
  have : A.flag s ≤ LinearMap.ker (h.isBasis.basis.coord i) := by
    refine flag_le_iff.mpr fun j hj => ?_
    change h.isBasis.basis.repr (A.row j) i = 0
    by_contra hc
    exact hi.not_ge (hj.trans (h.wt_le hc))
  exact this hℓ

/-- A greedy basis is filtered-equivalent to the entire family. -/
lemma pulls (h : A.Optimal r) : (A.sub r).Pulls A LinearMap.id := by
  intro j
  change A.row j ∈ _
  rw [← h.isBasis.basis.sum_repr (A.row j)]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : h.isBasis.basis.repr (A.row j) i = 0
  · rw [hi, zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    rw [h.isBasis.basis_apply]
    exact row_mem_flag_of_le (A := A.sub r) (i := i) (h.wt_le hi)

end Optimal

lemma exists_perm_repr (b : Basis J K V) {x : J → V} (hli : LinearIndependent K x) :
    ∃ σ : Equiv.Perm J, ∀ i, b.repr (x i) (σ i) ≠ 0 := by
  classical
  have := (b.is_basis_iff_det.mp ⟨hli,
    hli.span_eq_top_of_card_eq_finrank' (finrank_eq_card_basis b).symm⟩).ne_zero
  rw [Basis.det_apply, Matrix.det_apply'] at this
  obtain ⟨σ,_,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
  exact ⟨σ,fun i => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) i (Finset.mem_univ _)⟩

lemma le_cost_of_mem_flag (h : A.Spans) {x : J → V →ₗ[K] L} {w : J → ℝ}
    (hc : Fintype.card J = finrank K V) (hli : LinearIndependent L x)
    (hw : ∀ i, x i ∈ A.flag (w i)) :
    ∑ i, w i ≤ A.cost := by
  obtain ⟨r,hr⟩ := h.exists_optimal' hc
  obtain ⟨σ,hσ⟩ := exists_perm_repr hr.isBasis.basis hli
  calc
    _ ≤ ∑ i, A.wt (r (σ i)) := by
      apply Finset.sum_le_sum
      intro i _
      exact le_of_not_gt fun hi => hσ i (hr.repr_eq_zero (hw i) hi)
    _ = A.cost := (Equiv.sum_comp σ (A.wt ∘ r)).trans hr.sum_eq

/-! ## Restriction and quotient inequalities -/

omit [FiniteDimensional K V] in
private lemma li_sum {I : Type} [Fintype I] {f : V →ₗ[K] W}
    {x : I → V} {y : J → V} (hx : LinearIndependent K (f ∘ x)) (hy : LinearIndependent K y)
    (h0 : ∀ j, f (y j) = 0) :
    LinearIndependent K (Sum.elim x y) := by
  rw [Fintype.linearIndependent_iff] at hx hy ⊢
  intro g h
  rw [Fintype.sum_sum_type] at h
  have h1 := congrArg f h
  simp only [map_add, map_sum, map_smul, Sum.elim_inr, h0, smul_zero, Finset.sum_const_zero, add_zero,
    map_zero] at h1
  have hi : ∀ i, g (.inl i) = 0 := hx _ h1
  simp only [hi, zero_smul, Finset.sum_const_zero, zero_add] at h
  rintro (i|j)
  · exact hi i
  · exact hy _ h j

variable [FiniteDimensional K W]

/-- Along a short exact sequence, if the quotient map respects
filtrations, restricted cost on kernel plus cost on quotient is at
most cost on total space. -/
lemma Pulls.cost_add_cost_le [FiniteDimensional K X]
    {f : V →ₗ[K] W} (h : A.Pulls B f) (hA : A.Spans) (hB : B.Spans)
    (hf : Surjective f)
    {g : X →ₗ[K] V} (hg : Injective g) (hgf : LinearMap.range g = LinearMap.ker f) :
    (A.comp g).cost + B.cost ≤ A.cost := by
  obtain ⟨r, hr⟩ := (hA.comp hg).exists_optimal
  obtain ⟨s, hs⟩ := hB.exists_optimal
  have he : _ = _ := Fintype.sum_sum_type
    (Sum.elim ((A.comp g).wt ∘ r) (B.wt ∘ s))
  simp only [Sum.elim_inl, Sum.elim_inr, comp_apply, hr.sum_eq, hs.sum_eq] at he
  rw [← he]
  refine le_cost_of_mem_flag
    (x := Sum.elim (A.row ∘ r) (pre L f ∘ B.row ∘ s)) hA ?_ ?_ ?_
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      ← f.finrank_range_add_finrank_ker, LinearMap.range_eq_top.mpr hf, finrank_top,
      ← hgf, LinearMap.finrank_range_of_inj hg, add_comm]
  · apply li_sum (f := pre L g)
    · exact hr.isBasis.2
    · exact hs.isBasis.2.map' _ (LinearMap.ker_eq_bot.mpr (pre_injective L hf))
    · intro j
      ext x
      have : f (g x) = 0 :=
        LinearMap.mem_ker.mp (hgf.le ⟨x,rfl⟩)
      change B.row (s j) (f (g x)) = 0
      rw [this,map_zero]
  · rintro (i|j)
    · exact A.row_mem_flag (r i)
    · exact h (s j)

lemma Pulls.cost_surjective {f : V →ₗ[K] W} (h : A.Pulls B f)
    (hA : A.Spans) (hB : B.Spans) (hf : Surjective f) :
    (A.restrict (LinearMap.ker f)).cost + B.cost ≤ A.cost :=
  h.cost_add_cost_le hA hB hf (Submodule.subtype_injective _) (Submodule.range_subtype _)

omit [FiniteDimensional K W] in
lemma Pulls.cost_ker_range {f : V →ₗ[K] W} (h : A.Pulls B f)
    (hA : A.Spans) (hB : B.Spans) :
    (A.restrict (LinearMap.ker f)).cost + (B.restrict (LinearMap.range f)).cost ≤ A.cost := by
  have h' : A.Pulls (B.restrict _) f.rangeRestrict := fun j => h j
  rw [← f.ker_rangeRestrict]
  exact h'.cost_surjective hA (hB.restrict _) (LinearMap.range_eq_top.mp f.range_rangeRestrict)

omit [FiniteDimensional K V] in
lemma Spans.cost_bot (hA : A.Spans) : (A.restrict ⊥).cost = 0 :=
  (hA.restrict _).cost_dim_zero (by simp)

lemma Pulls.cost_bijective {f : V →ₗ[K] W} (h : A.Pulls B f)
    (hA : A.Spans) (hB : B.Spans) (hf : Bijective f) : B.cost ≤ A.cost := by
  have h' := h.cost_surjective hA hB hf.2
  rwa [LinearMap.ker_eq_bot.mpr hf.1, hA.cost_bot, zero_add] at h'

lemma Pulls.cost_id {A' : Tests K L V} (h : A.Pulls A' LinearMap.id)
    (hA : A.Spans) (hB : A'.Spans) : A'.cost ≤ A.cost :=
  h.cost_bijective hA hB bijective_id

lemma Spans.cost_equiv (hB : B.Spans) (e : V ≃ₗ[K] W) :
    (B.comp e.toLinearMap).cost = B.cost := by
  have hA := hB.comp (f := e.toLinearMap) e.injective
  have h : B.Pulls (B.comp e.toLinearMap) e.symm.toLinearMap := by
    apply Pulls.of_comp
    simpa using Pulls.refl B
  exact le_antisymm (h.cost_bijective hB hA e.symm.bijective)
    ((B.pulls_comp _).cost_bijective hA hB e.bijective)

omit [FiniteDimensional K W] in
lemma Spans.cost_comp (hB : B.Spans) {f : V →ₗ[K] W} (hf : Injective f) :
    (B.comp f).cost = (B.restrict (LinearMap.range f)).cost :=
  (hB.restrict _).cost_equiv (LinearEquiv.ofInjective f hf)

lemma Spans.cost_top (hA : A.Spans) : (A.restrict ⊤).cost = A.cost :=
  hA.cost_equiv (Submodule.topEquiv)

end

/-! ## Coordinate API -/

lemma definedOver_basis [Fintype J] (b : Basis J K V) :
    A.DefinedOver E ↔ ∀ i j, A.row i (b j) ∈ E := by
  refine ⟨fun h i j => h i (b j), fun h i x => ?_⟩
  rw [← b.sum_repr x, map_sum]
  exact E.sum_mem fun j _ => by
    rw [map_smul, Algebra.smul_def]
    exact E.mul_mem (E.algebraMap_mem _) (h _ _)

variable [Finite d] [Finite J]

lemma matrix_ofMatrix (K : Type) [Field K] [Algebra K L] (M : Matrix J d L) (w : J → ℝ) :
    (ofMatrix K M w).matrix = M := by
  ext i j
  exact congrFun (((Pi.basisFun K d).constr L).symm_apply_apply (M i)) j

lemma ofMatrix_matrix (T : Tests K L (d → K)) :
    ofMatrix K T.matrix T.wt = T := by
  cases T with
  | mk I R w =>
    change mk I (fun j => ((Pi.basisFun K d).constr L)
      (((Pi.basisFun K d).constr L).symm (R j))) w = _
    simp only [LinearEquiv.apply_symm_apply]

lemma definedOver_matrix (T : Tests K L (d → K)) :
    T.DefinedOver E ↔ ∀ i j, T.matrix i j ∈ E := by
  let := Fintype.ofFinite d
  simp only [matrix_apply]
  exact definedOver_basis _

lemma ofMatrix_definedOver (M : Matrix J d L) (w : J → ℝ) :
    (ofMatrix K M w).DefinedOver E ↔ ∀ i j, M i j ∈ E := by
  rw [definedOver_matrix, matrix_ofMatrix]
  rfl

lemma ofMatrix_cost {d : Type} [Fintype d] (K : Type) [Field K] [Algebra K L] {M : Matrix d d L}
    (h : LinearIndependent L M.row) (w : d → ℝ) :
    (ofMatrix K M w).cost = ∑ i, w i := by
  let : Fintype (ofMatrix K M w).ι := inferInstanceAs (Fintype d)
  exact (ofMatrix_spans K h w).cost_eq_sum (finrank_fintype_fun_eq_card K).symm

end Tests
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Quotient
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Quotient filtration

Construction of a quotient test family, additive for determinant
cost, preserving coefficient fields. We choose pivots on the kernel
and adjust all rows modulo pivots.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function
namespace Tests

variable {K L V W X : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d : Type}

variable {A : Tests K L V} {E : IntermediateField K L}


/-- Coordinates of an E-valued form in an E-valued basis also lie in E. -/
lemma repr_mem [Fintype J] (b : Basis J L (V →ₗ[K] L))
    (hb : ∀ j x, b j x ∈ E) {ℓ : V →ₗ[K] L} (hℓ : ∀ x, ℓ x ∈ E) (j : J) :
    b.repr ℓ j ∈ E := by
  let inc := Algebra.linearMap E L
  have hinj : Injective inc := (algebraMap E L).injective
  obtain ⟨p,hp⟩ := inc.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let P := inc.comp p
  have hfix (x : L) (hx : x ∈ E) : P x = x :=
    congrArg inc (DFunLike.congr_fun hp (⟨x,hx⟩ : E))
  have hm (x y : L) (hy : y ∈ E) : P (x * y) = P x * y := by
    rw [mul_comm x, mul_comm (P x)]
    exact map_smul P (⟨y,hy⟩ : E) x
  let c := fun j => P (b.repr ℓ j)
  have hc : ∑ i, c i • b i = ℓ := by
    ext x
    have hx := congrArg P (DFunLike.congr_fun (b.sum_repr ℓ) x)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, map_sum, hfix _ (hℓ x)] at hx ⊢
    exact (Finset.sum_congr rfl (fun i _ => (hm _ _ (hb i x)).symm)).trans hx
  have := b.repr_sum_self c
  rw [hc] at this
  rw [congrFun this j]
  exact (p _).prop

lemma Pulls.spans {B : Tests K L W} {f : V →ₗ[K] W} (h : A.Pulls B f)
    (hB : B.Spans) (hf : Injective f) : A.Spans := by
  refine top_unique ((hB.comp hf).ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨j,rfl⟩
  have : A.flag (B.wt j) ≤ Submodule.span L (Set.range A.row) :=
    flag_le_iff.mpr fun i _ => Submodule.subset_span ⟨i,rfl⟩
  exact this (h j)

lemma pulls_left (A B : Tests K L V) : (A.append B).Pulls A LinearMap.id :=
  fun i => (A.append B).row_mem_flag (Sum.inl i)

lemma pulls_right (A B : Tests K L V) : (A.append B).Pulls B LinearMap.id :=
  fun i => (A.append B).row_mem_flag (Sum.inr i)

lemma Pulls.append {B C : Tests K L W} {f : V →ₗ[K] W} (h : A.Pulls B f) (k : A.Pulls C f) :
    A.Pulls (B.append C) f := by
  rintro (i|i)
  · exact h i
  · exact k i

variable [Fintype J] {f : V →ₗ[K] W} {r : J → A.ι}

private lemma residual [FiniteDimensional K V] (hA : A.Spans) (hE : A.DefinedOver E)
    (hf : Surjective f) (hr : (A.restrict (LinearMap.ker f)).Optimal r) :
    ∃ B : Tests K L W, B.Spans ∧ B.DefinedOver E ∧ A.Pulls B f ∧
      ((A.sub r).append (B.comp f)).Pulls A LinearMap.id := by
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let U := LinearMap.ker f
  let res := pre L U.subtype
  let b := hr.isBasis.basis
  let lift := b.constr L (A.row ∘ r)
  have hL (ℓ) : res (lift ℓ) = ℓ := by
    have : res.comp lift = LinearMap.id := by
      refine b.ext fun j => ?_
      rw [LinearMap.comp_apply, show lift (b j) = A.row (r j) from Basis.constr_basis _ _ _ _]
      exact (hr.isBasis.basis_apply j).symm
    exact DFunLike.congr_fun this ℓ
  let R := LinearMap.id - lift.comp res
  have hR (ℓ) : res (R ℓ) = 0 := by
    change res (ℓ - lift _) = 0
    rw [map_sub, hL, sub_self]
  let q := (pre L g).comp R
  have hq (ℓ) : (q ℓ).comp f = ℓ - lift (res ℓ) := by
    ext x
    have hm : g (f x) - x ∈ U := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, ← LinearMap.comp_apply, hg, LinearMap.id_apply, sub_self]
    have hm' : R ℓ (g (f x) - x) = 0 :=
      DFunLike.congr_fun (hR ℓ) ⟨_,hm⟩
    rw [map_sub, sub_eq_zero] at hm'
    exact hm'
  have hflag (j) : lift (res (A.row j)) ∈ (A.sub r).flag (A.wt j) := by
    unfold lift
    rw [Basis.constr_apply_fintype]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    by_cases hi : b.equivFun (res (A.row j)) i = 0
    · rw [hi, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (row_mem_flag_of_le (A := A.sub r) (i := i) (hr.wt_le hi))
  let B : Tests K L W :=
    { ι := A.ι
      row := q ∘ A.row
      wt := A.wt }
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · change Submodule.span L (Set.range (q ∘ A.row)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, hA, Submodule.map_top]
    apply LinearMap.range_eq_top.mpr
    intro ℓ
    refine ⟨ℓ.comp f, pre_injective L hf ?_⟩
    have hm : res (ℓ.comp f) = 0 := by
      ext x
      change ℓ (f x.val) = 0
      rw [LinearMap.mem_ker.mp x.prop, map_zero]
    rw [pre_apply, hq, hm, map_zero, sub_zero]
    rfl
  · intro j y
    change A.row j (g y) - lift (res (A.row j)) (g y) ∈ E
    apply E.sub_mem (hE _ _)
    unfold lift
    rw [Basis.constr_apply_fintype, LinearMap.sum_apply]
    have hb (i) (x) : b i x ∈ E := by
      rw [show b i = _ from hr.isBasis.basis_apply i]
      exact hE _ _
    refine E.sum_mem fun i _ => ?_
    exact E.mul_mem (repr_mem b hb (ℓ := res (A.row j)) (fun x => hE j x) i) (hE (r i) _)
  · intro j
    change (q (A.row j)).comp f ∈ A.flag (A.wt j)
    rw [hq]
    exact Submodule.sub_mem _ (A.row_mem_flag _) ((A.pulls_sub r).mem (hflag j))
  · intro j
    have he : A.row j = (q (A.row j)).comp f + lift (res (A.row j)) := by
      rw [hq, sub_add_cancel]
    change A.row j ∈ _
    rw [he]
    exact Submodule.add_mem _ (((A.sub r).append (B.comp f)).row_mem_flag (Sum.inr j))
      (((A.sub r).pulls_left (B.comp f)).mem (hflag j))

/-- A quotient with additive cost and over the same coefficients. -/
lemma exists_quotient [FiniteDimensional K V] [FiniteDimensional K W]
    (hA : A.Spans) (hE : A.DefinedOver E) (hf : Surjective f) :
    ∃ B : Tests K L W, B.Spans ∧ B.DefinedOver E ∧ A.Pulls B f ∧
      (A.restrict (LinearMap.ker f)).cost + B.cost = A.cost := by
  obtain ⟨r,hr⟩ := (hA.restrict (LinearMap.ker f)).exists_optimal
  obtain ⟨B,hB,hBE,hAB,hC⟩ := residual hA hE hf hr
  refine ⟨B,hB,hBE,hAB, le_antisymm (hAB.cost_surjective hA hB hf) ?_⟩
  obtain ⟨s,hs⟩ := hB.exists_optimal
  let T := (A.sub r).append ((B.sub s).comp f)
  have hp : T.Pulls A LinearMap.id := by
    have h1 : T.Pulls (A.sub r) LinearMap.id := pulls_left _ _
    have h2 : T.Pulls ((B.sub s).comp f) LinearMap.id := pulls_right _ _
    have h3 : T.Pulls (B.comp f) LinearMap.id := Pulls.of_comp
      ((h2.trans ((B.sub s).pulls_comp f)).trans hs.pulls)
    exact (h1.append h3).trans hC
  have hT := hp.spans hA injective_id
  apply le_trans (hp.cost_id hT hA)
  let e : Fin (finrank K f.ker) ⊕ Fin (finrank K W) ≃ T.ι := Equiv.refl _
  let : Fintype T.ι := Fintype.ofEquiv _ e
  have hc : Fintype.card T.ι = finrank K V := (Fintype.card_congr e).symm.trans (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      ← f.finrank_range_add_finrank_ker, LinearMap.range_eq_top.mpr hf, finrank_top, add_comm])
  exact le_of_eq (calc
    T.cost = ∑ i, T.wt i := hT.cost_eq_sum hc
    _ = ∑ i, T.wt (e i) := (e.sum_comp T.wt).symm
    _ = (∑ i, A.wt (r i)) + ∑ i, B.wt (s i) :=
      Fintype.sum_sum_type (Sum.elim (A.wt ∘ r) (B.wt ∘ s))
    _ = _ := congrArg₂ (· + ·) hr.sum_eq hs.sum_eq)

end Tests
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Marks
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_exp _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_zero _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qFinPlace_resPrime _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.supNormAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Marked places

Finite sets of marked places containing all infinite places, for paper 6.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open OAI.NumberTheory.Transcendence.Arith NumberField

namespace Marks

variable {K : Type} [Field K] [NumberField K]
variable (S : Marks K)

lemma mem_of_isInf {v : Place K} (h : v.IsInf) : v ∈ S := by
  cases v
  · simp
  · simp at h

lemma sum {A : Type*} [AddCommMonoid A] (f : S → A) :
    (∑ v : S, f v) =
      (∑ v, f (S.inf v)) + ∑ p, f (S.fin p) := by
  rw [← Equiv.sum_comp S.equiv f, Fintype.sum_sum_type]
  rfl

end Marks

/-! ## Ordinary height and joint property -/

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Results
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.proper _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.mat_compound _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geometry assembly interface

Assembly interface for results needed upstream in the proof of the
curve-period subspace theorem (e.g. for the reduction to hyperplanes).
Along with this go the local and height APIs (direct imports).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Filter Module
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d : Type}


/-! ## Exterior powers -/

section
variable {L : Type} [Field L]

variable [Fintype d]

lemma compoundBasis_apply (k : ℕ) (b : Basis d L (d → L)) (I : Set.powersetCard d k) :
    compoundBasis k b I = ((basisMat b).compound k).col I := by
  simp [compoundBasis]

lemma basisMat_compoundBasis (k : ℕ) (b : Basis d L (d → L)) :
    basisMat (compoundBasis k b) = (basisMat b).compound k := by
  ext i j
  exact congrFun (compoundBasis_apply k b j) i
end

namespace BasisSystem
variable [Fintype d]

lemma matrix_compound (B : BasisSystem S d) (k : ℕ) (v) :
    (B.compound k).matrix v = (B.matrix v).compound k := rfl

lemma wt_compound (B : BasisSystem S d) (k : ℕ) (v) (I) :
    (B.compound k).wt v I = ∑ i ∈ I.val, B.wt v i := rfl

end BasisSystem

/-! ## Assembly interface -/

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Cost
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.proper _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Global cost calculus

Cost comparisons under filtered linear maps, quotients and
restriction to a chart on a subspace.
Every test system admits a square replacement (a `BasisSystem`)
with identical filtration.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function Filter Arith
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K}
  {d e : Type}

namespace TestSystem

variable {A : TestSystem S d} {B : TestSystem S e}
  {E : LocalCoeff S}

lemma DefinedOver.comp (h : B.DefinedOver E) (f : (d → K) →ₗ[K] (e → K)) (hf : Injective f) :
    (B.comp f hf).DefinedOver E :=
  fun v => (h v).comp f

lemma pulls_comp (B : TestSystem S e) (f : (d → K) →ₗ[K] (e → K)) (hf : Injective f) :
    (B.comp f hf).Pulls B f :=
  fun v => (B.test v).pulls_comp f


lemma cost_bot (A : TestSystem S d) : A.cost ⊥ = 0 := by
  apply Finset.sum_eq_zero
  intro v _
  rw [(A.spans v).cost_bot,mul_zero]

section
variable [Finite d]

lemma cost_top (A : TestSystem S d) :
    A.cost ⊤ = ∑ v, v.val.weight * (A.test v).cost := by
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [(A.spans v).cost_top]

lemma cost_comp (B : TestSystem S e) (f : (d → K) →ₗ[K] (e → K))
    (hf : Injective f) (U : Submodule K (d → K)) :
    (B.comp f hf).cost U = B.cost (U.map f) := by
  refine Finset.sum_congr rfl fun v _ => ?_
  change _ * ((B.test v).comp (f.comp U.subtype)).cost = _
  rw [(B.spans v).cost_comp (f := f.comp U.subtype) (hf.comp U.subtype_injective),
    LinearMap.range_comp, Submodule.range_subtype]

lemma cost_comp_top (B : TestSystem S e) (f : (d → K) →ₗ[K] (e → K)) (hf : Injective f) :
    (B.comp f hf).cost ⊤ = B.cost (LinearMap.range f) := by
  rw [cost_comp, Submodule.map_top]

/-- Filtered map defined on a subspace. -/
lemma cost_flag {U : Submodule K (d → K)} {f : U →ₗ[K] (e → K)}
    (h : ∀ v, ((A.test v).restrict U).Pulls (B.test v) f) :
    A.cost ((LinearMap.ker f).map U.subtype) + B.cost (LinearMap.range f) ≤ A.cost U := by
  unfold cost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.val.weight_pos.le
  have hi : Injective (U.subtype ∘ₗ (LinearMap.ker f).subtype) :=
    U.subtype_injective.comp (LinearMap.ker f).subtype_injective
  have hc := (A.spans v).cost_comp (V := LinearMap.ker f)
    (f := U.subtype ∘ₗ (LinearMap.ker f).subtype) hi
  rw [LinearMap.range_comp, Submodule.range_subtype] at hc
  rw [← hc]
  exact (h v).cost_ker_range ((A.spans v).restrict _) (B.spans v)

lemma Pulls.cost_map {f} (h : A.Pulls B f) (U : Submodule K (d → K)) :
    A.cost (U ⊓ LinearMap.ker f) + B.cost (U.map f) ≤ A.cost U := by
  have hp (v) := ((A.test v).pulls_restrict U).trans (h v)
  have hc := cost_flag (A := A) (B := B) hp
  rwa [LinearMap.ker_comp, Submodule.map_comap_eq, LinearMap.range_comp,
    Submodule.range_subtype] at hc

lemma Pulls.cost_id {T : TestSystem S d} (h : A.Pulls T LinearMap.id) (U) :
    T.cost U ≤ A.cost U := by
  simpa [cost_bot] using h.cost_map U

lemma Pulls.cost_eq {T : TestSystem S d} (h : A.Pulls T LinearMap.id)
    (k : T.Pulls A LinearMap.id) :
    A.cost = T.cost :=
  funext fun U => le_antisymm (k.cost_id U) (h.cost_id U)

lemma exists_quotient [Finite e] (h : A.DefinedOver E)
    {f : (d → K) →ₗ[K] (e → K)} (hf : Surjective f) :
    ∃ B : TestSystem S e, B.DefinedOver E ∧ A.Pulls B f ∧
      A.cost (LinearMap.ker f) + B.cost ⊤ = A.cost ⊤ := by
  choose T ht he hp hc using fun v => Tests.exists_quotient (A.spans v) (h v) hf
  refine ⟨⟨T,ht⟩, he, hp, ?_⟩
  rw [cost_top, cost_top]
  unfold cost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_add, ← hc]

end

/-! ## Greedy square replacement -/

lemma exists_basis [Fintype d] (A : TestSystem S d) :
    ∃ B : BasisSystem S d, A.Pulls B.toTest LinearMap.id ∧ B.toTest.Pulls A LinearMap.id ∧
      (∀ E, A.DefinedOver E → B.toTest.DefinedOver E) := by
  choose r hr using fun v => (A.spans v).exists_optimal' (finrank_fintype_fun_eq_card K).symm
  let T := fun v => (A.test v).sub (r v)
  let B : BasisSystem S d := {
    matrix v := (T v).matrix
    wt v := (T v).wt
    li v := (T v).matrix_li_iff.mpr (hr v).isBasis.2 }
  have ht (v) : B.toTest.test v = T v := (T v).ofMatrix_matrix
  exact ⟨B,
    fun v => by rw [ht]; exact (A.test v).pulls_sub (r v),
    fun v => by rw [ht]; exact (hr v).pulls,
    fun _ h v => by rw [ht]; exact (h v).sub (r v)⟩

end TestSystem

/-! ## Square systems -/

namespace BasisSystem
variable [Fintype d] (B : BasisSystem S d) {E : LocalCoeff S}

lemma cost :
    B.toTest.cost ⊤ = ∑ v, v.val.weight * ∑ i, B.wt v i := by
  rw [B.toTest.cost_top]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact congrArg (_ * ·) (Tests.ofMatrix_cost K (B.li v) _)

lemma definedOver_iff :
    B.toTest.DefinedOver E ↔ ∀ v i j, B.matrix v i j ∈ E v :=
  forall_congr' fun _ => Tests.ofMatrix_definedOver _ _

variable {B}

lemma compound_definedOver (h : B.toTest.DefinedOver E) (k : ℕ) :
    (B.compound k).toTest.DefinedOver E := by
  rw [definedOver_iff] at h ⊢
  intro v I J
  rw [matrix_compound, Matrix.compound_apply, Matrix.det_apply']
  exact (E v).sum_mem fun _ _ => (E v).mul_mem (intCast_mem _ _)
    ((E v).prod_mem (fun _ _ => h v _ _))

end BasisSystem

variable [Fintype d]

open Finset in
lemma sum_sum_powersetCard (k : ℕ) (f : d → ℝ) :
    (∑ I : Set.powersetCard d k, ∑ i ∈ I.val, f i) =
      incidenceCard (Fintype.card d) k * ∑ i, f i := by
  classical
  calc
    _ = ∑ I ∈ powersetCard k univ, ∑ i ∈ I, f i := by
      symm
      apply sum_subtype
      intro I
      simp
    _ = ∑ i, ∑ _I ∈ (powersetCard k univ).filter (i ∈ ·), f i :=
      sum_comm' (fun I i => by simp)
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have hc := card_filter_add_card_filter_not (s := powersetCard k univ) (i ∈ ·)
      have he : (powersetCard k univ).filter (fun I => ¬i ∈ I) =
          powersetCard k (univ.erase i) := by ext; simp [subset_erase,and_comm]
      rw [he, card_powersetCard, card_powersetCard, card_erase_of_mem (mem_univ i),
        card_univ] at hc
      rw [sum_const, nsmul_eq_mul, incidenceCard, ← hc, Nat.add_sub_cancel]

lemma BasisSystem.cost_compound (B : BasisSystem S d) (k : ℕ) :
    (B.compound k).toTest.cost ⊤ =
      incidenceCard (Fintype.card d) k * B.toTest.cost ⊤ := by
  rw [cost, cost, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp_rw [wt_compound]
  rw [sum_sum_powersetCard, mul_left_comm]

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_IntegerHeight
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The ordinary projective height

Dictionary between Sharp, Mathlib height, and normalized-place API.
Also precise estimates for integer vectors.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Filter Real

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
variable {d : Type} (v : Place K)

lemma supNormAt_smul (a : K) (x : d → K) :
    supNormAt v (a • x) = v.abv a * supNormAt v x := by
  unfold supNormAt
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  rw [Real.mul_iSup_of_nonneg (v.abv.nonneg a)]

section Finite
variable [Finite d]

lemma supNormAt_pos {x : d → K} (hx : x ≠ 0) : 0 < supNormAt v x :=
  v.abvMax_pos (Set.finite_range x) hx

lemma le_supNormAt (x : d → K) (j : d) : v.abv (x j) ≤ supNormAt v x :=
  v.le_abvMax (Set.finite_range x) j

lemma projHt_eq_height (x : d → K) :
    projHt x = Height.logHeight x / Module.finrank ℚ K :=
  (Place.logHeight_eq x (Set.finite_range x)).symm

lemma projHt_nonneg (x : d → K) : 0 ≤ projHt x := by
  rw [projHt_eq_height]
  exact div_nonneg (Height.logHeight_nonneg x) (Nat.cast_nonneg _)

end Finite

/-! ## Primitive representatives -/

open Finset

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Escape
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Escape from proper subspaces

Linear algebra of escape. Every sequence in a finite-dimensional
space admits a subsequence escaping within some subspace. Extracting
an escaping sequence from failures of finite-union containment.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function Filter

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {d : Type}

namespace Escapes

variable {X Y : Type} {x : X → V} {l : Filter X}

lemma comp (h : Escapes K x l) {g : Y → X} {l' : Filter Y} (hg : Tendsto g l' l) :
    Escapes K (x ∘ g) l' :=
  fun U hU => hg.eventually (h U hU)

lemma eval_ne (h : Escapes K x l) {f : V →ₗ[K] W} (hf : f ≠ 0) :
    ∀ᶠ i in l, f (x i) ≠ 0 :=
  h (LinearMap.ker f) (mt LinearMap.ker_eq_top.mp hf)

/-- Map by a linear transformation, possibly to a space over a
different field, whose range spans. -/
lemma map_span {L : Type} [Field L] [Module L W] [Algebra K L] [IsScalarTower K L W]
    (h : Escapes K x l) {f : V →ₗ[K] W}
    (hf : Submodule.span L (Set.range f) = ⊤) :
    Escapes L (fun i => f (x i)) l := by
  intro U hU
  change ∀ᶠ i in l, x i ∉ (U.restrictScalars K).comap f
  apply h
  intro he
  refine hU (top_unique (hf.ge.trans (Submodule.span_le.mpr ?_)))
  rintro _ ⟨v,rfl⟩
  change v ∈ (U.restrictScalars K).comap f
  rw [he]; trivial

lemma map (h : Escapes K x l) {f : V →ₗ[K] W} (hf : Surjective f) :
    Escapes K (fun i => f (x i)) l :=
  h.map_span (by rw [hf.range_eq, Submodule.span_univ])

lemma avoids (h : Escapes K x l) (S : Finset (Submodule K V)) (hS : ∀ U ∈ S, U ≠ ⊤) :
    ∀ᶠ i in l, ∀ U ∈ S, x i ∉ U :=
  (eventually_all_finset S).mpr fun U hu => h U (hS U hu)

variable {x : X → d → K}

/-- All coordinates eventually nonzero (separately). -/
lemma coord (h : Escapes K x l) (j : d) : ∀ᶠ i in l, x i j ≠ 0 := by
  apply h.eval_ne (f := LinearMap.proj j)
  intro he
  exact one_ne_zero (DFunLike.congr_fun he (fun _ => 1))

end Escapes

variable (K)

/-- Select a subsequence escaping in some subspace. -/
lemma escapes_in_subspace [FiniteDimensional K V] (x : ℕ → V) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (U : Submodule K V) (y : ℕ → U),
      Escapes K y atTop ∧ ∀ i, (y i : V) = x (φ i) := by
  let S := {U : Submodule K V | ∃ᶠ n in atTop, x n ∈ U}
  have : S.Nonempty := ⟨⊤, (Eventually.of_forall (fun _ => trivial)).frequently⟩
  obtain ⟨U,hU,hmin⟩ := wellFounded_lt.has_min S this
  obtain ⟨φ,hφ,hx⟩ := extraction_of_frequently_atTop hU
  refine ⟨φ,hφ,U,fun i => ⟨_,hx i⟩, ?_, fun i => rfl⟩
  intro T hT
  have hlt : T.map U.subtype < U := by
    refine lt_of_le_of_ne ?_ ?_
    · rintro _ ⟨y,_,rfl⟩; exact y.prop
    · intro he
      apply hT
      rw [← Submodule.comap_map_eq_of_injective U.subtype_injective T, he]
      exact top_unique fun y _ => y.prop
  have he : ∀ᶠ n in atTop, x n ∉ T.map U.subtype :=
    not_frequently.mp fun h => hmin _ h hlt
  exact (hφ.tendsto_atTop.eventually he).mono fun i hi hm =>
    hi ⟨⟨_,hx i⟩,hm,rfl⟩

lemma countable_subspaces (V : Type) [AddCommGroup V] [Module K V]
    [Countable K] [FiniteDimensional K V] :
    Countable (Submodule K V) := by
  have : Countable V := (finBasis K V).equivFun.injective.countable
  have hs : Surjective (fun S : Finset V => Submodule.span K (S : Set V)) :=
    fun U => IsNoetherian.noetherian U
  exact hs.countable

/-- Diagonalize failures of finite-union containment over
a countable base field. The parameter n allows varying the bad
set at each stage. -/
lemma exists_escaping_seq [Countable K] [FiniteDimensional K V] (P : ℕ → V → Prop)
    (h : ∀ (n : ℕ) (S : Finset (Submodule K V)), (∀ U ∈ S, U ≠ ⊤) →
      ∃ v, P n v ∧ ∀ U ∈ S, v ∉ U) :
    ∃ x : ℕ → V, Escapes K x atTop ∧ ∀ n, P n (x n) := by
  classical
  have := countable_subspaces K V
  obtain ⟨S,hS⟩ := exists_seq_tendsto (atTop : Filter (Finset (Submodule K V)))
  choose x hx hx' using fun n => h n ((S n).filter (· ≠ ⊤)) (fun _ h => (Finset.mem_filter.mp h).2)
  refine ⟨x,fun U hU => ?_,hx⟩
  filter_upwards [hS.eventually (eventually_ge_atTop {U})] with n hn
  exact hx' n U (Finset.mem_filter.mpr ⟨hn (Finset.mem_singleton_self _),hU⟩)

variable {K} {X : Type} {l : Filter X} {x : X → d → K}

lemma Escapes.ratio (h : Escapes K x l) {a b : d} (hne : a ≠ b) :
    Tendsto (fun i => x i a / x i b) l cofinite := by
  classical
  have hp (c : K) : ∀ᶠ i in l, x i a / x i b ≠ c := by
    let f : (d → K) →ₗ[K] K := LinearMap.proj a - c • LinearMap.proj b
    have hf : f ≠ 0 := by
      intro e
      have := DFunLike.congr_fun e (Pi.single a 1)
      simp [f, Pi.single_eq_of_ne hne.symm] at this
    filter_upwards [h.eval_ne hf, h.coord b] with i hi hb he
    exact hi (sub_eq_zero.mpr ((div_eq_iff hb).mp he))
  intro S hS
  have : ∀ᶠ i in l, ∀ c ∈ Sᶜ, x i a / x i b ≠ c :=
    (eventually_all_finite (show Sᶜ.Finite from hS)).mpr fun c _ => hp c
  exact this.mono fun i hi => by_contra (fun hn => hi _ hn rfl)

/-- Projective height tends to infinity along an escape (dimension ≥ 2). -/
lemma Escapes.tendsto_projHt [NumberField K] [Fintype d] (h : Escapes K x l)
    (hd : 2 ≤ Fintype.card d) : Tendsto (fun i => projHt (x i)) l atTop := by
  obtain ⟨a,b,hne⟩ := Fintype.one_lt_card_iff.mp hd
  have ht := ((northcott_iff_tendsto (Height.logHeight₁ (K := K))).mp inferInstance).comp
    (h.ratio hne)
  simp_rw [projHt_eq_height]
  apply Tendsto.atTop_div_const (by exact_mod_cast Module.finrank_pos)
  refine tendsto_atTop_mono (fun i => ?_) ht
  rw [comp_apply, Height.logHeight₁_div_eq_logHeight]
  rw [show ![x i a,x i b] = x i ∘ ![a,b] by ext j; fin_cases j <;> rfl]
  exact Height.logHeight_comp_le ..

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Mag
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Weighted magnitudes

Local magnitude estimates, notably functoriality up to a
factor constant in time for filtered maps.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function
namespace Tests

variable {K L V W X : Type} [Field K] [NormedField L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d : Type}

open Real

variable (A : Tests K L V) (t : ℝ)

private lemma finite_mag (x : V) :
    Set.Finite (insert 0 (Set.range fun j => exp (A.wt j * t) * ‖A.row j x‖)) :=
  (Set.finite_range _).insert _

lemma mag_nonneg (x : V) : 0 ≤ A.mag t x :=
  le_csSup (A.finite_mag t x).bddAbove (Set.mem_insert _ _)

lemma le_mag (j : A.ι) (x : V) :
    exp (A.wt j * t) * ‖A.row j x‖ ≤ A.mag t x :=
  le_csSup (A.finite_mag t x).bddAbove (Set.mem_insert_of_mem _ (Set.mem_range_self j))

lemma norm_le (j : A.ι) (x : V) :
    ‖A.row j x‖ ≤ exp (-(A.wt j * t)) * A.mag t x := by
  rw [exp_neg, le_inv_mul_iff₀ (exp_pos _)]
  exact A.le_mag _ _ _

variable {A t}

lemma mag_le {x : V} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ j, exp (A.wt j * t) * ‖A.row j x‖ ≤ b) : A.mag t x ≤ b := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro _ (rfl|⟨j,rfl⟩)
  · exact hb
  · exact h j


lemma mag_le_iff {x : V} {b : ℝ} (hb : 0 ≤ b) :
    A.mag t x ≤ b ↔ ∀ j, exp (A.wt j * t) * ‖A.row j x‖ ≤ b :=
  ⟨fun h j => (A.le_mag t j x).trans h, mag_le hb⟩

lemma mag_le_exp {x : V} {u : ℝ} :
    A.mag t x ≤ exp u ↔ ∀ j, ‖A.row j x‖ ≤ exp (u - A.wt j * t) := by
  simp only [mag_le_iff (exp_pos u).le, exp_sub, le_div_iff₀' (exp_pos _)]

variable (A t)

lemma mag_iSup (x : V) :
    A.mag t x = ⨆ j, exp (A.wt j * t) * ‖A.row j x‖ := by
  apply le_antisymm
  · exact mag_le (Real.iSup_nonneg (fun _ => by positivity)) (le_ciSup ((Set.finite_range _).bddAbove))
  · exact Real.iSup_le (fun j => A.le_mag _ j _) (mag_nonneg ..)

lemma mag_smul (c : K) (x : V) :
    A.mag t (c • x) = ‖algebraMap K L c‖ * A.mag t x := by
  rw [mag_iSup, mag_iSup, Real.mul_iSup_of_nonneg (norm_nonneg _)]
  simp_rw [map_smul, Algebra.smul_def, norm_mul, mul_left_comm ‖_‖]

lemma mag_add_le (x y : V) : A.mag t (x+y) ≤ A.mag t x + A.mag t y := by
  refine mag_le (add_nonneg (mag_nonneg ..) (mag_nonneg ..)) fun j => ?_
  rw [map_add]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (exp_pos _).le).trans ?_
  rw [mul_add]
  exact add_le_add (A.le_mag ..) (A.le_mag ..)

lemma mag_nonarch (h : IsNonarchimedean (norm : L → ℝ)) :
    IsNonarchimedean (A.mag t) := by
  intro x y
  refine mag_le ((mag_nonneg ..).trans (le_max_left ..)) fun j => ?_
  rw [map_add]
  refine (mul_le_mul_of_nonneg_left (h ..) (exp_pos _).le).trans ?_
  rw [mul_max_of_nonneg _ _ (exp_pos _).le]
  exact max_le_max (A.le_mag ..) (A.le_mag ..)

lemma mag_coords (L : Type) [NormedField L] [Algebra K L] [Finite d] (x : d → K) :
    (coords K L d).mag t x = ⨆ i, ‖algebraMap K L (x i)‖ := by
  rw [mag_iSup]
  change (⨆ i, exp (0 * t) * ‖algebraMap K L (x i)‖) = _
  simp

/-! ## Comparison -/

/-- Time change. -/
lemma mag_change (t' c : ℝ) (h : ∀ j, A.wt j * (t - t') ≤ c) (x : V) :
    A.mag t x ≤ exp c * A.mag t' x := by
  refine mag_le (mul_nonneg (exp_pos _).le (mag_nonneg ..)) fun j => ?_
  have hj := h j
  rw [mul_sub, sub_le_iff_le_add] at hj
  refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hj) (norm_nonneg _)).trans ?_
  rw [exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (A.le_mag ..) (exp_pos _).le

lemma mag_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : ℝ) (x : V),
    A.mag u x ≤ exp (C * |u - v|) * A.mag v x := by
  obtain ⟨C,hC⟩ := (Set.finite_range fun j => |A.wt j|).bddAbove
  refine ⟨max C 0, le_max_right .., fun u v => A.mag_change _ _ _ fun j => ?_⟩
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((hC ⟨j,rfl⟩).trans (le_max_left ..)) (abs_nonneg _)

variable {A}

/-- Weighted bound for arbitrary linear forms in the flag. -/
lemma bound_flag {s : ℝ} {ℓ} (h : ℓ ∈ A.flag s) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x, exp (s * t) * ‖ℓ x‖ ≤ C * A.mag t x := by
  induction h using Submodule.span_induction with
  | mem ℓ hm =>
    obtain ⟨j,hj,rfl⟩ := hm
    refine ⟨1, fun t ht x => ?_⟩
    rw [one_mul]
    exact le_trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hj ht)) (norm_nonneg _)) (A.le_mag ..)
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ ih ik =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨D,hD⟩ := ik
    refine ⟨C+D, fun t ht x => ?_⟩
    rw [LinearMap.add_apply, add_mul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (exp_pos _).le).trans ?_
    rw [mul_add]
    exact add_le_add (hC _ ht _) (hD _ ht _)
  | smul a _ _ ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨‖a‖ * C, fun t ht x => ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul, norm_mul, mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC _ ht _) (norm_nonneg _)

private lemma le_exp (x : ℝ) : x ≤ exp x := by linarith [Real.add_one_le_exp x]

/-- Filtered maps are bounded uniformly in positive time. -/
lemma Pulls.mag_bound {B : Tests K L W} {f : V →ₗ[K] W} (h : A.Pulls B f) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x, B.mag t (f x) ≤ exp C * A.mag t x := by
  choose c hc using fun j => bound_flag (h j)
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C, fun t ht x => mag_le (mul_nonneg (exp_pos _).le (mag_nonneg ..))
    fun j => (hc j t ht x).trans (mul_le_mul_of_nonneg_right
      ((hC ⟨j,rfl⟩).trans (le_exp C)) (mag_nonneg ..))⟩

variable {t}

lemma Spans.bound (h : A.Spans) (t : ℝ) (ℓ : V →ₗ[K] L) :
    ∃ C : ℝ, ∀ x, ‖ℓ x‖ ≤ exp C * A.mag t x := by
  obtain ⟨s,hs⟩ := (Set.finite_range A.wt).bddBelow
  have hm : ℓ ∈ A.flag s := by rw [h.flag_eq_top (fun i => hs ⟨i,rfl⟩)]; trivial
  obtain ⟨C,hC⟩ := bound_flag hm
  specialize hC 0 le_rfl
  simp only [mul_zero, exp_zero, one_mul] at hC
  obtain ⟨D,_,hD⟩ := A.mag_lip
  refine ⟨C + D * |0 - t|, fun x => (hC x).trans ?_⟩
  rw [exp_add, mul_assoc]
  exact mul_le_mul (le_exp C) (hD ..) (mag_nonneg ..) (exp_pos _).le

lemma Spans.mag_pos (h : A.Spans) (t : ℝ) {x : V} (hx : x ≠ 0) : 0 < A.mag t x := by
  refine lt_of_le_of_ne (mag_nonneg ..) fun he => hx ?_
  let b := Free.chooseBasis K V
  apply b.repr.injective
  rw [map_zero]
  ext i
  obtain ⟨C,hC⟩ := h.bound t ((Algebra.linearMap K L).comp (b.coord i))
  specialize hC x
  rw [← he, mul_zero, norm_le_zero_iff] at hC
  exact (map_eq_zero (algebraMap K L)).mp hC

end Tests
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Height
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Heights for systems of tests

Line costs as heights for adelic gauges; comparisons and functoriality.
Includes naturality of the stable hull.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d e : Type}

open Gauge

namespace Marks
variable (S)

lemma fill_zero (f : S → ℝ) {v : Place K} (hv : v ∉ S) : S.fill f v = 0 :=
  dite_eq_right hv

lemma eventually_out : ∀ᶠ v : Place K in cofinite, v ∉ S := by
  simpa [Filter.eventually_cofinite] using S.finite_set

lemma light_fill (f : S → ℝ) : Light (S.fill f) :=
  light_iff_eventually.mpr (S.eventually_out.mono (fun _ => S.fill_zero f))

lemma mean_eq_sum {f : Place K → ℝ} (h : ∀ v ∉ S, f v = 0) :
    mean f = ∑ v : S, v.val.weight * f v.val := by
  have hl : Light f := light_iff_eventually.mpr (S.eventually_out.mono h)
  rw [← hl.hasSum.tsum_eq, ← tsum_subtype_eq_of_support_subset (s := {v | v ∈ S})]
  · change (∑' v : S, v.val.weight * f v.val) = _
    rw [tsum_fintype]
  · intro v hv
    by_contra hvs
    exact hv (by dsimp; rw [h v hvs, mul_zero])

lemma mean_fill (f : S → ℝ) :
    mean (S.fill f) = ∑ v : S, v.val.weight * f v := by
  rw [S.mean_eq_sum (fun _ => S.fill_zero f)]
  simp_rw [S.fill_val]

lemma mean_fill_const (c : ℝ) :
    mean (S.fill (fun _ => c)) = S.mass * c := by
  rw [mean_fill, mass, Finset.sum_mul]

end Marks

lemma good_supNormAt [Finite d] : Good (supNormAt (K := K) (d := d)) := good_sup

lemma hasMean_projHt [Finite d] (x : d → K) :
    HasMean (fun v => log (supNormAt v x)) (projHt x) :=
  good_supNormAt.hasMean_height x

lemma Tests.Spans.isGauge {V : Type} [AddCommGroup V] [Module K V] {v : Place K}
    {A : Tests K v.Completion V} (h : A.Spans) (t : ℝ) :
    IsGauge v (A.mag t) where
  nonneg := A.mag_nonneg t
  add_le := A.mag_add_le t
  smul a x := by rw [Tests.mag_smul, Place.norm_algebraMap, abv_place]
  nonarch hv := A.mag_nonarch t ((isSeminorm_completion v).nonarch hv)
  bound f := by
    obtain ⟨C,hC⟩ := h.bound t ((Algebra.linearMap K v.Completion).comp f)
    refine ⟨exp C, fun x => ?_⟩
    rw [abv_place, ← Place.norm_algebraMap]
    exact hC x

namespace TestSystem

variable (A : TestSystem S d) (t : ℝ)

lemma mag_marked (v : S) : A.mag t v.val = (A.test v).mag t := by
  ext
  rw [mag, dite_eq_left v.property]

lemma mag_unmarked {v : Place K} (hv : v ∉ S) : A.mag t v = supNormAt v := by
  ext
  rw [mag, dite_eq_right hv]

lemma mag_eq_test {v : Place K} (hv : v ∈ S) :
    A.mag t v = (A.test ⟨v,hv⟩).mag t :=
  A.mag_marked t ⟨v,hv⟩

variable [Finite d]

lemma good : Good (A.mag t) :=
  good_of_eventuallyEq (fun v => by
    by_cases hv : v ∈ S
    · rw [A.mag_eq_test t hv]
      exact (A.spans ⟨v,hv⟩).isGauge t
    · rw [A.mag_unmarked t hv]
      exact isGauge_sup v) good_supNormAt
    (S.eventually_out.mono fun _ hv => A.mag_unmarked t hv)

lemma mag_nonneg (v) (x) : 0 ≤ A.mag t v x := (A.good t).nonneg ..
lemma mag_pos (v) {x} (hx : x ≠ 0) : 0 < A.mag t v x := (A.good t).pos v hx

lemma hasMean_ht (x) : HasMean (fun v => log (A.mag t v x)) (A.ht t x) :=
  (A.good t).hasMean_height x

lemma ht_zero : A.ht t 0 = 0 := (A.good t).height_zero

lemma ht_sub_projHt (x) :
    A.ht t x - projHt x =
      ∑ v : S, v.val.weight *
        (log ((A.test v).mag t x) - log (supNormAt v.val x)) := by
  rw [← ((A.hasMean_ht t x).sub (hasMean_projHt x)).eq, S.mean_eq_sum]
  · simp_rw [mag_marked]
  · intro v hv
    rw [A.mag_unmarked t hv, sub_self]

lemma ht_sub_ht (B : TestSystem S d) (u : ℝ) (x) :
    A.ht t x - B.ht u x =
      ∑ v : S, v.val.weight *
        (log ((A.test v).mag t x) - log ((B.test v).mag u x)) := by
  rw [← ((A.hasMean_ht t x).sub (B.hasMean_ht u x)).eq, S.mean_eq_sum]
  · simp_rw [mag_marked]
  · intro v hv
    rw [A.mag_unmarked t hv, B.mag_unmarked u hv, sub_self]

lemma ht_le_of_marked {A B : TestSystem S d} {t u : ℝ} {x} (hx : x ≠ 0)
    {C : S → ℝ} (h : ∀ v, (A.test v).mag t x ≤ exp (C v) * (B.test v).mag u x) :
    A.ht t x ≤ B.ht u x + ∑ v : S, v.val.weight * C v := by
  rw [← sub_le_iff_le_add', ht_sub_ht]
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ v.val.weight_pos.le
  rw [sub_le_iff_le_add, ← log_exp (C v),
    ← log_mul (exp_ne_zero _) ((B.spans v).mag_pos u hx).ne']
  exact log_le_log ((A.spans v).mag_pos t hx) (h v)

/-- Uniform Lipschitz estimate in time. -/
lemma ht_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ (t u : ℝ) (x),
    A.ht t x ≤ A.ht u x + C * |t - u| := by
  choose c hc h using fun v => (A.test v).mag_lip
  let C := ∑ v : S, v.val.weight * c v
  have hC : 0 ≤ C := Finset.sum_nonneg (fun v _ => mul_nonneg v.val.weight_pos.le (hc v))
  refine ⟨C,hC,fun t u x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, ht_zero, ht_zero, zero_add]
    exact mul_nonneg hC (abs_nonneg _)
  unfold C
  rw [Finset.sum_mul]
  simp_rw [mul_assoc]
  exact ht_le_of_marked hx fun v => h v t u x

lemma ht_compare (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |A.ht t x - projHt x| ≤ C := by
  obtain ⟨E,hE,he⟩ := (A.good t).bound_map good_supNormAt LinearMap.id
  obtain ⟨F,hF,hf⟩ := good_supNormAt.bound_map (A.good t) LinearMap.id
  refine ⟨max (max (mean E) (mean F)) 0, le_max_right .., fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, ht_zero, projHt_zero, sub_self, abs_zero]
    exact le_max_right ..
  apply le_sup_of_le_left
  rw [abs_sub_le_iff]
  constructor
  · exact le_trans (sub_le_iff_le_add'.mpr
      ((A.good t).height_le_add good_supNormAt hF hx (fun v => hf v x))) (le_max_right ..)
  · exact le_trans (sub_le_iff_le_add'.mpr
      (good_supNormAt.height_le_add (A.good t) hE hx (fun v => he v x))) (le_max_left ..)

/-- Comparison to ordinary height; uniform linear-in-time loss. -/
lemma ht_compare_linear :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ x, |A.ht t x - projHt x| ≤ C * t := by
  obtain ⟨C,hC,h⟩ := A.ht_lip
  obtain ⟨D,hD,g⟩ := A.ht_compare 0
  refine ⟨C + D, add_nonneg hC hD, fun t ht x => ?_⟩
  rw [add_mul]
  refine (abs_sub_le _ (A.ht 0 x) _).trans
    (add_le_add ?_ ((g x).trans (le_mul_of_one_le_right hD ht)))
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  have ht' : |t| = t := abs_of_nonneg (zero_le_one.trans ht)
  constructor
  · simpa only [sub_zero, ht'] using h t 0 x
  · simpa only [zero_sub, abs_neg, ht'] using h 0 t x

/-! ## Functoriality -/

variable [Finite e]

/-- Local uniform comparisons at marked places imply global
uniform comparison on points related by a fixed linear map.
Works also with comparisons on subspaces only (e.g. partial inverse). -/
lemma ht_map_le (B : TestSystem S e) (f : (d → K) →ₗ[K] (e → K))
    (p : ℝ → (d → K) → Prop)
    (h : ∀ v, ∃ C : ℝ, ∀ t x, p t x →
      (B.test v).mag t (f x) ≤ exp C * (A.test v).mag t x) :
    ∃ C : ℝ, ∀ t x, p t x → f x ≠ 0 → B.ht t (f x) ≤ A.ht t x + C := by
  obtain ⟨E,hE,he⟩ := good_supNormAt.bound_map good_supNormAt f
  choose c hc using h
  let F (v : Place K) := if hv : v ∈ S then c ⟨v,hv⟩ else E v
  have hF : Light F := by
    rw [light_iff_eventually]
    filter_upwards [hE.eventually, S.eventually_out] with v he hv
    simp [F, hv, he]
  refine ⟨mean F, fun t x hp hx => (B.good t).height_le_add (A.good t) hF hx fun v => ?_⟩
  unfold F
  split_ifs with hv
  · rw [A.mag_eq_test t hv, B.mag_eq_test t hv]
    exact hc _ _ _ hp
  · rw [A.mag_unmarked t hv, B.mag_unmarked t hv]
    exact he v x

variable {A} {B : TestSystem S e} {f : (d → K) →ₗ[K] (e → K)}

lemma Pulls.ht_le (h : A.Pulls B f) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x, f x ≠ 0 → B.ht t (f x) ≤ A.ht t x + C := by
  obtain ⟨C,hC⟩ := A.ht_map_le B f (fun t _ => 0 ≤ t) (fun v =>
    ((h v).mag_bound).imp fun _ hc t x ht => hc t ht x)
  exact ⟨C, fun t ht x => hC t x ht⟩

section
omit [Finite d] [Finite e]
variable {t}

lemma mem_low {x} {r} (h : A.ht t x ≤ r) : x ∈ A.low t r :=
  Submodule.subset_span h

lemma low_le {W : Submodule K (d → K)} {r} (h : ∀ x, x ≠ 0 → A.ht t x ≤ r → x ∈ W) :
    A.low t r ≤ W := by
  rw [low, Submodule.span_le]
  intro x hx
  by_cases hx' : x = 0
  · rw [hx']
    exact W.zero_mem
  · exact h x hx' hx

lemma low_map_le {W : Submodule K (e → K)} {r}
    (h : ∀ x, f x ≠ 0 → A.ht t x ≤ r → f x ∈ W) :
    (A.low t r).map f ≤ W := by
  refine Submodule.map_le_iff_le_comap.mpr (low_le fun x _ hx => ?_)
  change f x ∈ W
  by_cases hfx : f x = 0
  · rw [hfx]
    exact W.zero_mem
  · exact h x hfx hx

lemma low_mono (A : TestSystem S d) (t) : Monotone (A.low t) :=
  fun _ _ h => low_le fun _ _ hx => mem_low (hx.trans h)

end

end TestSystem

lemma eventually_add_lt_slope {a b : ℝ} (h : a < b) (C : ℝ) :
    ∀ᶠ t in atTop, a * t + C < b * t := by
  filter_upwards [eventually_gt_atTop (C / (b - a))] with t ht
  rw [div_lt_iff₀' (sub_pos.mpr h), sub_mul, lt_sub_iff_add_lt'] at ht
  exact ht

namespace TestSystem

variable {A : TestSystem S d} {B : TestSystem S e} {f : (d → K) →ₗ[K] (e → K)}
  {U : Submodule K (d → K)} {V : Submodule K (e → K)} {s : ℝ}

/-- On the right of s, agreement in a small interval. -/
lemma StableHull.agrees (h : A.StableHull s U) :
    ∃ b > s, ∀ a ∈ Set.Ioc s b, ∀ᶠ t in atTop, A.low t (a * t) = U := by
  obtain ⟨δ,hδ,hup⟩ := h.upper
  refine ⟨s + δ, lt_add_of_pos_right _ hδ, fun a ha => ?_⟩
  filter_upwards [hup, h.lower a ha.1, eventually_ge_atTop (0:ℝ)] with t hup hlow ht
  exact le_antisymm ((A.low_mono t (mul_le_mul_of_nonneg_right ha.2 ht)).trans hup) hlow

lemma stableHull_of_agrees {b} (hb : s < b)
    (h : ∀ a ∈ Set.Ioc s b, ∀ᶠ t in atTop, A.low t (a * t) = U) :
    A.StableHull s U where
  upper := by
    refine ⟨b - s, sub_pos.mpr hb, ?_⟩
    rw [add_sub_cancel]
    exact (h b ⟨hb,le_rfl⟩).mono fun _ he => he.le
  lower a ha := by
    filter_upwards [h (min a b) ⟨lt_min ha hb,min_le_right ..⟩,
      eventually_ge_atTop (0:ℝ)] with t he ht
    exact he.ge.trans (A.low_mono t (mul_le_mul_of_nonneg_right (min_le_left ..) ht))

variable [Finite d] [Finite e]

lemma Pulls.eventually_map_low (h : A.Pulls B f) {a b : ℝ} (hab : a < b) :
    ∀ᶠ t in atTop, (A.low t (a * t)).map f ≤ B.low t (b * t) := by
  obtain ⟨C,hC⟩ := h.ht_le
  filter_upwards [eventually_add_lt_slope hab C, eventually_ge_atTop (0:ℝ)] with t he ht
  exact low_map_le fun x hx hlt =>
    mem_low ((hC t ht x hx).trans ((by gcongr : A.ht t x + C ≤ a * t + C).trans he.le))

lemma StableHull.retract (h : B.StableHull s V)
    (f : (d → K) →ₗ[K] (e → K)) (g : (e → K) →ₗ[K] (d → K))
    (hr : g.comp f = LinearMap.id) (hf : A.Pulls B f) (hg : B.Pulls A g) :
    A.StableHull s (V.map g) where
  upper := by
    obtain ⟨δ,hδ,hu⟩ := h.upper
    obtain ⟨ε,hε,hlt⟩ := exists_between hδ
    have ha : s + ε < s + δ := by gcongr
    refine ⟨ε,hε,?_⟩
    filter_upwards [hf.eventually_map_low ha, hu] with t hm hu
    have hle := Submodule.map_mono (f := g) (hm.trans hu)
    rwa [← Submodule.map_comp, hr, Submodule.map_id] at hle
  lower a ha := by
    obtain ⟨b,hsb,hba⟩ := exists_between ha
    filter_upwards [h.lower b hsb, hg.eventually_map_low hba] with t hl hm
    exact (Submodule.map_mono hl).trans hm

end TestSystem

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Joint
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From products to bounds for generic points

Equivalence of the joint subspace property and the generic bounds.
Also a semistable failure witness for use upstream.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d e : Type}

variable [Fintype d] [Fintype e] {E : LocalCoeff S}

omit [NumberField K] in
lemma card_pos_of_vector {x : d → K} (hx : x ≠ 0) : 0 < Fintype.card d := by
  by_contra! hc
  exact hx (funext fun i => False.elim (hc.not_gt (Fintype.card_pos_iff.mpr ⟨i⟩)))

namespace BasisSystem
variable (B : BasisSystem S d)

lemma eventually_regular {X : Type} {l : Filter X} {x : X → d → K}
    (hx : ∀ᶠ n in l, x n ≠ 0) (h : Escapes K x l) :
    ∀ᶠ n in l, B.Regular (x n) := by
  refine hx.and (eventually_all.mpr fun v => eventually_all.mpr fun i => h.eval_ne ?_)
  have hli : LinearIndependent v.val.Completion (B.toTest.test v).row := by
    rw [← Tests.matrix_li_iff]
    change LinearIndependent _ (Tests.ofMatrix K _ _).matrix.row
    rw [Tests.matrix_ofMatrix]
    exact B.li v
  exact hli.ne_zero i


variable {B} {x : d → K}

lemma testProduct_eq (hx : B.Regular x) :
    testProduct B.matrix x = exp (-B.total x) := by
  rw [testProduct, total, Fintype.sum_prod_type, ← Finset.sum_neg_distrib, exp_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← Finset.sum_neg_distrib, exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hr : (B.toTest.test v).row i x =
      (B.matrix v).mulVec (fun j => algebraMap K _ (x j)) i :=
    Tests.ofMatrix_apply _ _ _ _
  have hp := norm_pos_iff.mpr (hx.2 v i)
  have hs := supNormAt_pos v.val hx.1
  rw [← hr, rpow_def_of_pos (div_pos hp hs), log_div hp.ne' hs.ne',
    penalty, ← mul_neg, neg_sub, mul_comm]

lemma penalty_smul (hx : B.Regular x) {a : K} (ha : a ≠ 0) :
    B.penalty (a • x) = B.penalty x := by
  funext j
  have hne : j.1.val.abv a ≠ 0 := by simpa using ha
  rw [penalty, penalty, supNormAt_smul, log_mul hne (supNormAt_pos _ hx.1).ne',
    map_smul, Algebra.smul_def, norm_mul, Place.norm_algebraMap,
    log_mul hne (norm_ne_zero_iff.mpr (hx.2 _ _)), add_sub_add_left_eq_sub]
lemma total_dim_one (hd : ¬ 2 ≤ Fintype.card d) (hx : B.Regular x)
    {y} (hy : y ≠ 0) : B.total y = B.total x := by
  have hpos := card_pos_of_vector hx.1
  have hdim : finrank K (d → K) = 1 := by rw [finrank_fintype_fun_eq_card]; omega
  obtain ⟨a,rfl⟩ := exists_smul_eq_of_finrank_eq_one hdim hx.1 y
  have ha : a ≠ 0 := by rintro rfl; exact hy (zero_smul ..)
  rw [total, total, penalty_smul hx ha]

lemma total_le (h : JointSubspace S E) (hB : B.toTest.DefinedOver E)
    {X : Type} {l : Filter X} [l.NeBot] {x : X → d → K}
    (hx : ∀ᶠ n in l, x n ≠ 0) (hesc : Escapes K x l) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ n in l, B.total (x n) ≤
      (Fintype.card d + ε) * projHt (x n) + C := by
  have hr := B.eventually_regular hx hesc
  by_cases hd : 2 ≤ Fintype.card d
  · obtain ⟨u,hu,hh⟩ := h d hd B.matrix B.li (B.definedOver_iff.mp hB) ε hε
    refine ⟨0,?_⟩
    filter_upwards [hr, hesc.avoids u hu] with n hr hn
    rw [add_zero]
    by_contra! hc
    obtain ⟨W,hW,hw⟩ := hh (x n) hr.1
      (by rw [testProduct_eq hr, neg_mul, exp_lt_exp, neg_lt_neg_iff]; exact hc)
    exact hn W hW hw
  · obtain ⟨i,hi⟩ := hr.exists
    refine ⟨B.total (x i),?_⟩
    filter_upwards [hx] with n hn
    rw [total_dim_one hd hi hn]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (projHt_nonneg _))

variable (B)

lemma penalty_bdd : ∃ C : ℝ, ∀ x, B.Regular x → ∀ j, -C ≤ B.penalty x j := by
  choose c hc using fun j : S × d =>
    (Tests.coords_spans K j.1.val.Completion d).bound 0 ((B.toTest.test j.1).row j.2)
  obtain ⟨C,hC⟩ := (Set.finite_range fun j => j.1.val.weight * c j).bddAbove
  refine ⟨C,fun x hx j => le_trans (neg_le_neg (hC ⟨j,rfl⟩)) ?_⟩
  have hs := supNormAt_pos j.1.val hx.1
  have h := hc j x
  simp_rw [Tests.mag_coords, Place.norm_algebraMap] at h
  have hl := log_le_log (norm_pos_iff.mpr (hx.2 _ _))
    (show _ ≤ exp (c j) * supNormAt j.1.val x from h)
  rw [log_mul (exp_ne_zero _) hs.ne', log_exp] at hl
  rw [penalty, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith) j.1.val.weight_pos.le

variable {B}

/-- Max-norm dictionary: scaled weight bounded by penalty up to
a local loss L iff that loss covers weighted log norm change. -/
lemma penalty_loc (hx : B.Regular x) (t : ℝ) (v : S) (L : ℝ) :
    (∀ i, v.val.weight * B.wt v i * t ≤ B.penalty x (v,i) + v.val.weight * L) ↔
      log ((B.toTest.test v).mag t x) - log (supNormAt v.val x) ≤ L := by
  rw [sub_le_iff_le_add,
    log_le_iff_le_exp ((B.toTest.spans v).mag_pos t hx.1), Tests.mag_le_exp]
  refine forall_congr' fun (i : d) => ?_
  change
    (v.val.weight * (B.toTest.test v).wt i * t ≤
      v.val.weight * (log (supNormAt v.val x) - log ‖(B.toTest.test v).row i x‖) +
        v.val.weight * L) ↔ _
  rw [mul_assoc, ← mul_add, mul_le_mul_iff_right₀ v.val.weight_pos,
    ← log_le_iff_le_exp (norm_pos_iff.mpr (hx.2 v i))]
  constructor <;> intro h <;> linarith

lemma cost_j : B.toTest.cost ⊤ = ∑ j : S × d, j.1.val.weight * B.wt j.1 j.2 := by
  rw [B.cost, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]

lemma cost_le_total (hx : B.Regular x) (t : ℝ) :
    B.toTest.cost ⊤ * t ≤ B.total x + Fintype.card d * (B.toTest.ht t x - projHt x) := by
  rw [B.cost, Finset.sum_mul, total, Fintype.sum_prod_type,
    TestSystem.ht_sub_projHt, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (penalty_loc hx t v _).mpr le_rfl i

lemma ht_le_proj (hx : B.Regular x) (t : ℝ)
    (h : ∀ j : S × d, j.1.val.weight * B.wt j.1 j.2 * t ≤ B.penalty x j) :
    B.toTest.ht t x ≤ projHt x := by
  rw [← sub_nonpos, TestSystem.ht_sub_projHt]
  refine Finset.sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos v.val.weight_pos.le ?_
  exact (penalty_loc hx t v 0).mp (fun i => by rw [mul_zero, add_zero]; exact h (v,i))

/-! ## Joint implies generic -/

lemma generic (h : JointSubspace S E) (hB : B.toTest.DefinedOver E) :
    B.toTest.Generic := by
  intro t ht x hx hesc s hs
  obtain ⟨i,hi⟩ := hx.exists
  have hd : (0:ℝ) < Fintype.card d := by exact_mod_cast card_pos_of_vector hi
  rw [lt_div_iff₀' hd] at hs
  obtain ⟨D,_,hD⟩ := B.toTest.ht_compare_linear
  obtain ⟨ε,hε,hgap⟩ : ∃ ε : ℝ, 0 < ε ∧
      Fintype.card d * s + ε * (s + D) < B.toTest.cost ⊤ := by
    have ht' : Tendsto (fun z => Fintype.card d * s + z * (s + D)) (𝓝[>] 0)
        (𝓝 (Fintype.card d * s)) := by
      have hc : Continuous (fun z => Fintype.card d * s + z * (s + D)) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0) |>.tendsto
    exact (eventually_mem_nhdsWithin.and (ht'.eventually (gt_mem_nhds hs))).exists
  obtain ⟨C,hC⟩ := total_le h hB hx hesc ε hε
  filter_upwards [ht.eventually (eventually_ge_atTop 1), B.eventually_regular hx hesc,
    hC, ht.eventually (eventually_add_lt_slope hgap C)] with n ht' hr hC hlt
  rw [le_div_iff₀ (zero_lt_one.trans_le ht')]
  by_contra! hc
  have hproj := (abs_sub_le_iff.mp (hD _ ht' (x n))).2
  have hps : projHt (x n) ≤ (s + D) * t n := by rw [add_mul]; linarith
  linarith only [hlt, hC, cost_le_total hr (t n),
    mul_le_mul_of_nonneg_left hps hε.le, mul_le_mul_of_nonneg_left hc.le hd.le]

/-! ## Generic implies joint -/

/-- Given vectors of gains bounded below, with total tending to infinity,
we can fix lower bounds for the relative gains, summing to nearly one,
holding on a subsequence. -/
private lemma shares {J : Type} [Fintype J] (p : ℕ → J → ℝ)
    (t : ℕ → ℝ) (hsum : ∀ n, ∑ j, p n j = t n) (ht : Tendsto t atTop atTop)
    (C : ℝ) (h : ∀ᶠ n in atTop, ∀ j, -C ≤ p n j)
    {r : ℝ} (hr : r < 1) :
    ∃ a : J → ℝ, r < ∑ j, a j ∧ ∃ᶠ n in atTop, ∀ j, a j * t n ≤ p n j := by
  let f (n : ℕ) (j : J) := p n j / t n
  have hf (n) (hn : 0 < t n) : ∑ j, f n j = 1 := by
    simp_rw [f, ← Finset.sum_div, hsum, div_self hn.ne']
  have hbox : ∀ᶠ n in atTop, f n ∈
      Set.Icc (fun _ => -1) (fun _ => (Fintype.card J:ℝ)) := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0),
      ht.eventually (eventually_ge_atTop C), h] with n hp hc h
    have hl (j) : -1 ≤ f n j := by
      unfold f
      rw [le_div_iff₀ hp, neg_one_mul]
      exact (neg_le_neg hc).trans (h j)
    refine ⟨hl,fun j => ?_⟩
    have hj := Finset.single_le_sum (f := fun i => 1 + f n i)
      (fun i _ => by linarith [hl i]) (Finset.mem_univ j)
    rw [Finset.sum_add_distrib, hf n hp, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at hj
    linarith
  obtain ⟨a,_,φ,hφ,ha⟩ := isCompact_Icc.tendsto_subseq' hbox.frequently
  have e : ∑ j, a j = 1 := by
    refine tendsto_nhds_unique (tendsto_finsetSum _ (fun j _ => tendsto_pi_nhds.mp ha j))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [(ht.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop 0)] with n hn
    exact (hf (φ n) hn).symm
  have hl : Tendsto (fun δ => ∑ j, (a j - δ)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun δ => ∑ j, (a j - δ)) := by fun_prop
    simpa only [sub_zero, e] using
      ((hc.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)).tendsto
  obtain ⟨δ,hδ,hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ r < ∑ j, (a j - δ) :=
    (eventually_mem_nhdsWithin.and (hl.eventually (lt_mem_nhds hr))).exists
  refine ⟨fun j => a j - δ,hδ', hφ.tendsto_atTop.frequently
    (Eventually.frequently (eventually_all.mpr (fun j => ?_)))⟩
  filter_upwards [(tendsto_pi_nhds.mp ha j).eventually (lt_mem_nhds (sub_lt_self _ hδ)),
    (ht.comp hφ.tendsto_atTop).eventually (eventually_gt_atTop 0)] with n hn ht'
  exact (le_div_iff₀ ht').mp hn.le

lemma no_escaping_violations (gen : AllGeneric E) (hB : B.toTest.DefinedOver E)
    (hd : 2 ≤ Fintype.card d) (ε : ℝ) (hε : 0 < ε) {x : ℕ → d → K}
    (hx : ∀ᶠ n in atTop, x n ≠ 0) (hesc : Escapes K x atTop)
    (hv : ∀ n, testProduct B.matrix (x n) <
      exp ((-(Fintype.card d + ε)) * projHt (x n))) : False := by
  let t n := B.total (x n)
  have hr := B.eventually_regular hx hesc
  have hl : ∀ᶠ n in atTop, (Fintype.card d + ε) * projHt (x n) < t n := by
    filter_upwards [hr] with n hn
    specialize hv n
    rwa [testProduct_eq hn, neg_mul, exp_lt_exp, neg_lt_neg_iff] at hv
  have hd' : (0:ℝ) < Fintype.card d := by exact_mod_cast Nat.lt_of_lt_of_le (by decide) hd
  have hp := add_pos hd' hε
  have ht : Tendsto t atTop atTop :=
    tendsto_atTop_mono' _ (hl.mono (fun _ hh => hh.le))
      ((hesc.tendsto_projHt hd).const_mul_atTop hp)
  obtain ⟨C,hC⟩ := B.penalty_bdd
  obtain ⟨a,ha,hf⟩ := shares (fun n => B.penalty (x n)) t (fun _ => rfl) ht C
    (hr.mono fun _ hn => hC _ hn) ((div_lt_one hp).mpr (lt_add_of_pos_right _ hε))
  let B' := {B with wt := fun v i => a (v,i) / v.val.weight}
  have hw (j : S × d) : j.1.val.weight * B'.wt j.1 j.2 = a j :=
    mul_div_cancel₀ _ j.1.val.weight_pos.ne'
  have hs : 1 / (Fintype.card d + ε) < B'.toTest.cost ⊤ / Fintype.card d := by
    rw [lt_div_iff₀' hd', ← mul_div_assoc, mul_one, cost_j]
    simpa only [hw] using ha
  have hg := gen d B'.toTest (show B'.toTest.DefinedOver E from hB) t ht x hx hesc _ hs
  obtain ⟨n,hf,hg,hr,hl,hn⟩ :=
    (hf.and_eventually (hg.and (hr.and (hl.and (ht.eventually (eventually_gt_atTop 0)))))).exists
  rw [le_div_iff₀' hn, ← mul_div_assoc, mul_one] at hg
  have hu : B'.toTest.ht (t n) (x n) ≤ projHt (x n) := by
    refine ht_le_proj (B := B') hr (t n) (fun j => ?_)
    rw [hw]
    exact hf j
  exact hl.not_ge ((div_le_iff₀' hp).mp (hg.trans hu))
end BasisSystem

lemma AllGeneric.joint (gen : AllGeneric E) : JointSubspace S E := by
  intro d _ hd M hM hE ε hε
  by_contra! hc
  have : Countable K := (finBasis ℚ K).equivFun.injective.countable
  obtain ⟨x,hesc,hx⟩ := exists_escaping_seq K (fun _ x => x ≠ 0 ∧
    testProduct M x < exp ((-(Fintype.card d + ε)) * projHt x))
    (fun _ u hu => by
      obtain ⟨x,hx0,hv,ha⟩ := hc u hu
      exact ⟨x,⟨hx0,hv⟩,ha⟩)
  let B : BasisSystem S d := ⟨M, fun _ _ => 0, hM⟩
  exact BasisSystem.no_escaping_violations gen (B.definedOver_iff.mpr hE) hd ε hε
    (Eventually.of_forall (fun n => (hx n).1)) hesc (fun n => (hx n).2)

/-! ## Transfer and descent -/

namespace TestSystem
variable {A : TestSystem S d} {B : TestSystem S e}

lemma Generic.of_map {f : (d → K) →ₗ[K] (e → K)} (h : B.Generic)
    (hf : A.Pulls B f) (hsurj : Function.Surjective f)
    (hne : f ≠ 0 ∨ Function.Injective f) (hav : A.average ≤ B.average) :
    A.Generic := by
  intro t ht x hx hesc s hs
  have hfne : ∀ᶠ n in atTop, f (x n) ≠ 0 := by
    rcases hne with hne|hinj
    · exact hesc.eval_ne hne
    · exact hx.mono fun _ hn he => hn (hinj (he.trans (map_zero f).symm))
  obtain ⟨a,hsa,ha⟩ := exists_between ((show s < A.average from hs).trans_le hav)
  obtain ⟨C,hC⟩ := hf.ht_le
  have hg := h t ht _ hfne (hesc.map hsurj) a ha
  filter_upwards [hfne, hg, ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_add_lt_slope hsa C)] with n hfne hn hp hlt
  rw [le_div_iff₀ hp] at hn ⊢
  exact le_of_add_le_add_right ((hlt.le.trans hn).trans (hC _ hp.le _ hfne))

lemma Generic.of_equiv {A' : TestSystem S d} (h : A'.Generic)
    (hf : A.Pulls A' LinearMap.id) (hg : A'.Pulls A LinearMap.id) :
    A.Generic :=
  h.of_map hf Function.surjective_id (.inr Function.injective_id)
    (by unfold average; rw [hf.cost_eq hg])

lemma failure_sequence (h : ¬ A.Generic) :
    ∃ (t : ℕ → ℝ) (x : ℕ → d → K) (s : ℝ), s < A.average ∧
      Tendsto t atTop atTop ∧ Escapes K x atTop ∧
      (∀ n, x n ≠ 0) ∧ (∀ n, A.ht (t n) (x n) ≤ s * t n) := by
  unfold Generic at h
  simp only [not_forall, not_eventually] at h
  obtain ⟨t,ht,x,hx,hesc,s,hs,hf⟩ := h
  obtain ⟨φ,hφ,hh⟩ := extraction_of_frequently_atTop (hf.and_eventually
    (hx.and (ht.eventually (eventually_gt_atTop 0))))
  exact ⟨_, _, s, hs, ht.comp hφ.tendsto_atTop, hesc.comp hφ.tendsto_atTop,
    fun n => (hh n).2.1, fun n => ((div_lt_iff₀ (hh n).2.2).mp (not_le.mp (hh n).1)).le⟩
lemma descent (hA : A.DefinedOver E) (h : ¬ A.Generic) (hns : ¬ A.Semistable) :
    ∃ (e : Type) (_ : Fintype e) (B : TestSystem S e),
      Fintype.card e < Fintype.card d ∧ B.DefinedOver E ∧ ¬ B.Generic := by
  obtain ⟨_,_,_,_,_,_,hx,_⟩ := failure_sequence h
  have hd := card_pos_of_vector (hx 0)
  have hd' : (Fintype.card d : ℝ) ≠ 0 := by positivity
  have he : A.average * Fintype.card d = A.cost ⊤ := div_mul_cancel₀ _ hd'
  obtain ⟨U,hU⟩ := not_forall.mp hns
  have hbot : U ≠ ⊥ := by rintro rfl; simp [cost_bot] at hU
  have htop : U ≠ ⊤ := by
    rintro rfl
    rw [finrank_top, finrank_fintype_fun_eq_card, he] at hU
    exact hU le_rfl
  let b := (finBasis K ((d → K) ⧸ U)).equivFun
  let f := b.toLinearMap.comp U.mkQ
  have hk : LinearMap.ker f = U := by
    unfold f
    rw [LinearMap.ker_comp_of_ker_eq_bot _ b.ker, Submodule.ker_mkQ]
  have hf : Function.Surjective f := b.surjective.comp U.mkQ_surjective
  have hne : f ≠ 0 := by
    intro he
    apply htop
    rw [← hk, he, LinearMap.ker_zero]
  obtain ⟨B,hB,hp,hcost⟩ := exists_quotient hA hf
  rw [hk] at hcost
  have heq := U.finrank_quotient_add_finrank
  have hlt := Submodule.finrank_lt htop
  rw [finrank_fintype_fun_eq_card] at heq hlt
  have hupos : 0 < finrank K U := by
    simpa using Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hbot)
  refine ⟨_,_,B,by rw [Fintype.card_fin]; omega,hB,fun hg =>
    h (hg.of_map hp hf (.inl hne) ?_)⟩
  have hqpos : (0:ℝ) < finrank K ((d → K) ⧸ U) := by exact_mod_cast (show 0 < _ by omega)
  rw [show B.average = B.cost ⊤ / _ from rfl, Fintype.card_fin, le_div_iff₀ hqpos]
  rw [← heq, Nat.cast_add, mul_add] at he
  linarith only [he, hcost, hU]

end TestSystem

lemma JointSubspace.allGeneric (h : JointSubspace S E) : AllGeneric E := by
  intro d _ A hA
  obtain ⟨B,hf,hg,hB⟩ := A.exists_basis
  exact (BasisSystem.generic h (hB E hA)).of_equiv hf hg
lemma semistable_witness (E : LocalCoeff S) (h : ¬ JointSubspace S E) :
    ∃ (d : Type) (_ : Fintype d) (B : BasisSystem S d)
      (t : ℕ → ℝ) (x : ℕ → d → K) (s₀ s : ℝ),
      B.toTest.DefinedOver E ∧ s₀ < s ∧
      (∀ U : Submodule K (d → K), s * (finrank K U : ℝ) ≤ B.toTest.cost U) ∧
      Tendsto t atTop atTop ∧ Escapes K x atTop ∧
      (∀ n, x n ≠ 0) ∧ (∀ n, B.toTest.ht (t n) (x n) ≤ s₀ * t n) := by
  let Bad (n : ℕ) := ∃ (d : Type) (_ : Fintype d) (A : TestSystem S d),
    Fintype.card d = n ∧ A.DefinedOver E ∧ ¬ A.Generic
  have hex : ∃ n, Bad n := by
    by_contra! hc
    apply h
    refine AllGeneric.joint (fun d inst A hA => ?_)
    exact of_not_not (fun hn => hc _ ⟨d,inst,A,rfl,hA,hn⟩)
  obtain ⟨d,inst,A,hnd,hA,hAn⟩ := Nat.find_spec hex
  obtain ⟨B,hf,hg,hB⟩ := A.exists_basis
  specialize hB E hA
  have hBn : ¬ B.toTest.Generic := fun hgen => hAn (hgen.of_equiv hf hg)
  have hss : B.toTest.Semistable := by
    by_contra hc
    obtain ⟨e,inst',C,hlt,hC⟩ := TestSystem.descent hB hBn hc
    rw [hnd] at hlt
    exact Nat.find_min hex hlt ⟨e,inst',C,rfl,hC⟩
  obtain ⟨t,x,s,hs,hseq⟩ := TestSystem.failure_sequence hBn
  exact ⟨d,inst,B,t,x,s,B.toTest.average,hB,hs,hss,hseq⟩

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Minimum
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Successive minima and their sum

For systems of tests as in Global. The sum estimate
is the Arith Minkowski result plus computation of gauge determinant cost,
which is linear in time plus bounded thanks to the greedy algorithm.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d e : Type}

open Gauge

variable [Fintype d] [Fintype e]

private lemma exists_of_center {F G : ℝ → ℝ} {a b c : ℝ}
    (h : ∀ t, 0 ≤ t → F t - (c + G t) ∈ Set.Icc a b) :
    ∃ C : ℝ, ∀ t, 0 ≤ t → |F t - G t| ≤ C := by
  refine ⟨max (-(a+c)) (b+c), fun t ht => ?_⟩
  obtain ⟨h1,h2⟩ := h t ht
  rw [abs_le]
  constructor
  · linarith [le_max_left (-(a+c)) (b+c)]
  · linarith [le_max_right (-(a+c)) (b+c)]

lemma Tests.Spans.logDet_cost [DecidableEq d]
    {v : Place K} {A : Tests K v.Completion (d → K)} (h : A.Spans) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      |logDet v (A.mag t) (Pi.basisFun K d) - A.cost * t| ≤ C := by
  obtain ⟨r,hr⟩ := h.exists_optimal' (finrank_fintype_fun_eq_card (η := d) K).symm
  let b := Pi.basisFun K d
  let f := A.row ∘ r
  have hd : (evalMatrix f b).det ≠ 0 := by
    have hli : LinearIndependent v.Completion (A.sub r).matrix.row :=
      (A.sub r).matrix_li_iff.mpr hr.isBasis.2
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_rows_iff_isUnit]
    exact hli
  obtain ⟨c,hc⟩ := hr.pulls.mag_bound
  have main (t) (ht : 0 ≤ t) :=
    (h.isGauge t).logDet_weighted b f hd (fun i => A.wt (r i) * t) c
      (fun x i => A.norm_le t (r i) x)
      (fun x u hu hx => (hc t ht x).trans (mul_le_mul_of_nonneg_left
        (Tests.mag_le hu.le (fun i => by
           rw [← le_inv_mul_iff₀ (exp_pos _), ← exp_neg]
           exact hx i)) (exp_pos _).le))
  simp_rw [← Finset.sum_mul, hr.sum_eq] at main
  exact exists_of_center main


namespace TestSystem

variable (A : TestSystem S d)

/-- The combinatorial cost is the linear coefficient in the gauge
determinant cost. -/
lemma gauge_cost :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → |Gauge.cost (A.mag t) - A.cost ⊤ * t| ≤ C := by
  choose c hc using fun v => (A.spans v).logDet_cost
  refine ⟨∑ v, v.val.weight * c v, fun t ht => ?_⟩
  let b := Pi.basisFun K d
  have hu (v : Place K) (hv : v ∉ S) : logDet v (A.mag t v) b = 0 := by
    have hn : ¬ IsArch v := fun h => hv (S.mem_of_isInf h)
    rw [A.mag_unmarked t hv]
    refine le_antisymm (logDet_sup_le_zero v) ?_
    have hl := le_logDet_sup (ι := d) v
    rw [arch_eq_zero hn, mul_zero, neg_zero] at hl
    exact hl
  rw [(A.good t).cost_eq b, S.mean_eq_sum hu, cost_top, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [mul_assoc, ← mul_sub, abs_mul, abs_of_pos v.val.weight_pos, mag_marked]
  exact mul_le_mul_of_nonneg_left (hc v t ht) v.val.weight_pos.le

/-- Shared rounding budget for all systems for S. -/
lemma rounds (S : Marks K) (d : Type) [Fintype d] :
    ∃ E, ∀ (A : TestSystem S d) t, Rounds (A.mag t) E := by
  obtain ⟨E,_,_,h⟩ := exists_roundBudget _ S.finite_set
  refine ⟨E, fun A t => h _ (A.mag_nonneg t) ?_⟩
  intro v hv _ x
  rw [A.mag_unmarked t hv]
  exact sup_mem_value v x

/-! ## The minimum functions -/

variable (t : ℝ)

omit [Fintype d] in
lemma low_eq : A.low t = lowSpan K Set.univ (A.ht t) := by
  funext r
  simp [low, lowSpan]

omit [Fintype d] in
lemma minimum_eq : A.minimum t = Arith.minimum K Set.univ (A.ht t) := by
  funext i
  rw [minimum, Arith.minimum, low_eq]

omit [Fintype d] in
lemma minHeight_eq : minHeight (A.mag t) = A.minimum t := (A.minimum_eq t).symm

variable [MinkowskiLaws.{0,0}]

lemma discrete : DiscreteCost K Set.univ (A.ht t) :=
  MinkowskiLaws.discrete (A.good t)

lemma minimum_le_iff {i : ℕ} (hi : i < Fintype.card d) {r : ℝ} :
    A.minimum t i ≤ r ↔ i < finrank K (A.low t r) := by
  rw [minimum_eq, low_eq]
  exact (A.discrete t).minimum_le_iff (by rwa [finrank_fintype_fun_eq_card])

lemma minimum_le {r i} (h : i < finrank K (A.low t r)) : A.minimum t i ≤ r := by
  rw [minimum_eq]
  rw [low_eq] at h
  exact (A.discrete t).minimum_le h

lemma lt_finrank {i : ℕ} (hi : i < Fintype.card d) :
    i < finrank K (A.low t (A.minimum t i)) :=
  (A.minimum_le_iff t hi).mp le_rfl

lemma attained (i) (hi : i < Fintype.card d) :
    IsLeast {r | i < finrank K (A.low t r)} (A.minimum t i) :=
  ⟨A.lt_finrank t hi, fun _ h => A.minimum_le t h⟩
lemma shortest {x} (hx : x ≠ 0) : A.minimum t 0 ≤ A.ht t x := by
  rw [minimum_eq]
  exact (A.discrete t).minimum_zero_le trivial hx

lemma exists_min_vector {i : ℕ} (hi : i < Fintype.card d) :
    ∃ x, x ≠ 0 ∧ A.ht t x = A.minimum t i := by
  rw [minimum_eq]
  obtain ⟨x,_,hx⟩ := (A.discrete t).exists_eq (i := i) (by rwa [finrank_fintype_fun_eq_card])
  exact ⟨x,hx⟩

lemma minimum_mono :
    MonotoneOn (A.minimum t) (Set.Iio (Fintype.card d)) :=
  fun _ _ _ hj hij => A.minimum_le t (hij.trans_lt (A.lt_finrank t hj))

lemma realizes : ∃ b, A.Realizes t b := by
  obtain ⟨b,_,hb⟩ := (A.discrete t).exists_basis (finrank_fintype_fun_eq_card K)
  refine ⟨b, fun i => ?_⟩
  rw [minimum_eq, hb]

lemma minimizing (e : d ≃ Fin (Fintype.card d)) : ∃ b, A.Minimizes t e b := by
  obtain ⟨b,hb⟩ := A.realizes t
  refine ⟨b.reindex e.symm, fun i => ?_⟩
  rw [Basis.reindex_apply, Equiv.symm_symm, hb]

lemma Realizes.low {A : TestSystem S d} {t b} (h : A.Realizes t b) (r) :
    A.low t r = Submodule.span K (b '' {i | A.minimum t i.val ≤ r}) := by
  rw [low_eq, minimum_eq]
  exact (A.discrete t).lowSpan_eq b (fun _ => trivial)
    (fun i => by rw [h, minimum_eq]) r

/-- Representative lemma with constant uniform even in the tests. -/
lemma uniform_representative (S : Marks K) (d : Type) [Fintype d] :
    ∃ C : ℝ, ∀ (A : TestSystem S d) (t : ℝ) (x : d → K),
      ∃ c : K, c ≠ 0 ∧ c • x ∈ ball (A.mag t) (A.ht t x + C) := by
  obtain ⟨E,hE⟩ := rounds S d
  refine ⟨fieldLoss K + mean E, fun A t x => ?_⟩
  rw [← add_assoc]
  exact MinkowskiLaws.represent (A.good t) (hE A t) x

lemma representative : ∃ C : ℝ, ∀ (t : ℝ) (x : d → K), x ≠ 0 →
    ∃ c : K, c ≠ 0 ∧
      (∀ v : Place K, v.IsInf → A.mag t v (c • x) ≤ exp (A.ht t x + C)) ∧
      (∀ v : Place K, ¬ v.IsInf → A.mag t v (c • x) ≤ 1) := by
  obtain ⟨C,hC⟩ := uniform_representative S d
  refine ⟨C, fun t x _ => ?_⟩
  obtain ⟨c,hc,h⟩ := hC A t x
  refine ⟨c,hc, fun v hv => ?_, fun v hv => ?_⟩ <;> simpa [arch, hv] using h v

/-- Sum of minima formula. -/
lemma minsum :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      |ordinate (A.minimum t) (Fintype.card d) - A.cost ⊤ * t| ≤ C := by
  obtain ⟨C,hC⟩ := A.gauge_cost
  obtain ⟨E,hE⟩ := rounds S d
  refine ⟨(Fintype.card d : ℝ) * loss (Fintype.card d) E + C, fun t ht =>
    (abs_sub_le _ (Gauge.cost (A.mag t)) _).trans (add_le_add ?_ (hC t ht))⟩
  have h := MinkowskiLaws.sum_minHeight (A.good t) (hE A t)
  rw [finrank_fintype_fun_eq_card, minHeight_eq] at h
  rw [ordinate, abs_of_nonneg h.1]
  exact h.2

/-! ## Comparison, restriction -/

lemma minimum_le_add {A B : TestSystem S d} {t u C}
    (h : ∀ x, x ≠ 0 → A.ht t x ≤ B.ht u x + C)
    {i} (hi : i < Fintype.card d) :
    A.minimum t i ≤ B.minimum u i + C := by
  rw [minimum_eq, minimum_eq]
  exact (A.discrete t).minimum_le_add (B.discrete u) (fun x _ => h x)
    (by rwa [finrank_fintype_fun_eq_card])

lemma minimum_lip : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t u i, i < Fintype.card d → |A.minimum t i - A.minimum u i| ≤ C * |t - u| := by
  obtain ⟨C,hC,h⟩ := A.ht_lip
  refine ⟨C,hC,fun t u i hi => ?_⟩
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  refine ⟨minimum_le_add (fun x _ => h t u x) hi, ?_⟩
  rw [abs_sub_comm]
  exact minimum_le_add (fun x _ => h u t x) hi

lemma minimum_linear : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℝ, 1 ≤ t → ∀ i < Fintype.card d, |A.minimum t i| ≤ C * t := by
  obtain ⟨C,hC,h⟩ := A.minimum_lip
  obtain ⟨D,hD⟩ := (Set.finite_range
    fun i : Fin (Fintype.card d) => |A.minimum 0 i.val|).bddAbove
  refine ⟨C + |D|, add_nonneg hC (abs_nonneg _), fun t ht i hi => ?_⟩
  have hi0 : |A.minimum 0 i| ≤ D := hD ⟨⟨i,hi⟩,rfl⟩
  rw [add_mul]
  specialize h t 0 i hi
  rw [sub_zero, abs_of_nonneg (zero_le_one.trans ht)] at h
  exact (by simpa only [sub_add_cancel] using abs_add_le (A.minimum t i - A.minimum 0 i) (A.minimum 0 i) :
    |A.minimum t i| ≤ |A.minimum t i - A.minimum 0 i| + |A.minimum 0 i|).trans (add_le_add h
    ((hi0.trans (le_abs_self D)).trans (le_mul_of_one_le_right (abs_nonneg _) ht)))

lemma Pulls.minimum_le_add {A : TestSystem S d} {B : TestSystem S e} {f}
    (h : A.Pulls B f) (hf : Function.Injective f) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ i < Fintype.card d,
      B.minimum t i ≤ A.minimum t i + C := by
  obtain ⟨C,hC⟩ := h.ht_le
  refine ⟨C,fun t ht i hi => B.minimum_le t ((A.lt_finrank t hi).trans_le ?_)⟩
  rw [(Submodule.equivMapOfInjective f hf _).finrank_eq]
  refine Submodule.finrank_mono (low_map_le fun x hx hle =>
    mem_low ((hC t ht x hx).trans (add_le_add hle le_rfl)))

variable (U : Submodule K (d → K))

section
omit [MinkowskiLaws.{0,0}]

lemma range_incl : LinearMap.range (incl U) = U := by
  rw [incl, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]

lemma cost_restrict : (A.restrict U).cost ⊤ = A.cost U := by
  rw [restrict, cost_comp_top, range_incl]

lemma DefinedOver.restrict {A : TestSystem S d} {E} (h : A.DefinedOver E)
    (U : Submodule K (d → K)) : (A.restrict U).DefinedOver E := h.comp _ _

lemma pulls_incl : (A.restrict U).Pulls A (incl U) := A.pulls_comp _ _

lemma restrict_ht_le :
    ∃ C : ℝ, ∀ t x, x ≠ 0 → (A.restrict U).ht t x ≤ A.ht t (incl U x) + C := by
  obtain ⟨g,hg⟩ := (incl U).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (incl_injective U))
  have hgi (x) : g (incl U x) = x := LinearMap.congr_fun hg x
  obtain ⟨C,hC⟩ := A.ht_map_le (A.restrict U) g
    (fun _ y => incl U (g y) = y) (fun v => ⟨0,fun t y hy => by
      rw [exp_zero, one_mul]
      change (A.test v).mag t (incl U (g y)) ≤ _
      rw [hy]⟩)
  refine ⟨C,fun t x hx => ?_⟩
  specialize hC t (incl U x)
  rw [hgi] at hC
  exact hC rfl hx

lemma low_le_map_restrict :
    ∃ C : ℝ, ∀ t r, A.low t r ≤ U →
      A.low t r ≤ ((A.restrict U).low t (r + C)).map (incl U) := by
  obtain ⟨C,hC⟩ := A.restrict_ht_le U
  refine ⟨C, fun t r h => low_le fun x hx hle => ?_⟩
  have hxU := h (mem_low hle)
  rw [← range_incl U] at hxU
  obtain ⟨y,rfl⟩ := hxU
  have hy : y ≠ 0 := by rintro rfl; exact hx (map_zero _)
  exact ⟨y, mem_low ((hC t y hy).trans (add_le_add hle le_rfl)), rfl⟩

end

/-- Low subspace full iff thresholds passed. -/
lemma low_top {r} (h : ∀ i < Fintype.card d, A.minimum t i ≤ r) :
    A.low t r = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
  rw [finrank_fintype_fun_eq_card]
  by_contra! hc
  exact lt_irrefl _ ((A.minimum_le_iff t hc).mp (h _ hc))

lemma minimum_le_restrict :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ i < finrank K U,
      A.minimum t i ≤ (A.restrict U).minimum t i + C := by
  simpa only [Fintype.card_fin] using (A.pulls_incl U).minimum_le_add (incl_injective U)

lemma restrict_minimum_le :
    ∃ C : ℝ, ∀ t i, i < Fintype.card d → A.low t (A.minimum t i) ≤ U →
      (A.restrict U).minimum t i ≤ A.minimum t i + C := by
  obtain ⟨C,hC⟩ := A.low_le_map_restrict U
  refine ⟨C,fun t i hi h => (A.restrict U).minimum_le t ?_⟩
  exact (A.lt_finrank t hi).trans_le ((Submodule.finrank_mono (hC _ _ h)).trans
    (Submodule.finrank_map_le ..))

end TestSystem
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Slopes
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Discrete convex polygons

A discrete maximum principle and slope calculus for the lower
polygon. `IsLowerPolygon.maximal` verifies that the polygon predicate
indeed means lower convex envelope.
Positive-part sum as support function. Some consequences
for box spans.

Also bounds for sums over index sets.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Finset

variable {γ β : ℕ → ℝ} {n k : ℕ} {s : ℝ}

/-! ## Ordinates -/

lemma ordinate_succ (γ : ℕ → ℝ) (i : ℕ) :
    ordinate γ (i+1) = ordinate γ i + γ i :=
  sum_range_succ _ _

lemma ordinate_eq_fin (γ : ℕ → ℝ) (k : ℕ) :
    ordinate γ k = ∑ i : Fin k, γ i :=
  (Fin.sum_univ_eq_sum_range γ k).symm

lemma ordinate_injective {n : ℕ}
    (h : ∀ k ≤ n, ordinate γ k = ordinate β k) {i : ℕ} (hi : i < n) : γ i = β i := by
  have hx := h (i+1) hi
  rwa [ordinate_succ, ordinate_succ, h i hi.le, add_right_inj] at hx


/-- The maximum vertical difference with a convex comparison
function occurs at a vertex. -/
lemma exists_vertex_max (γ : ℕ → ℝ) {f : ℕ → ℝ}
    (hf : MonotoneOn (fun i => f (i+1) - f i) (Set.Iio n)) :
    ∃ k, IsVertex n γ k ∧ ∀ i ≤ n, f i - ordinate γ i ≤ f k - ordinate γ k := by
  let g i := f i - ordinate γ i
  obtain ⟨j,hj,hmax⟩ := (range (n+1)).exists_max_image g ⟨0,by simp⟩
  let S := (range (n+1)).filter fun i => g i = g j
  have hS : S.Nonempty := ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
  let k := S.min' hS
  have hk : k ∈ S := min'_mem S hS
  obtain ⟨hkr,hg⟩ := mem_filter.mp hk
  have hle := mem_range.mp hkr
  have hmg (i) (hi : i ≤ n) : g i ≤ g k :=
    (hmax i (mem_range.mpr (by omega))).trans hg.ge
  refine ⟨k, ⟨by omega, ?_⟩, hmg⟩
  by_cases hz : k = 0
  · exact .inl hz
  right
  by_cases hn : k = n
  · exact .inl hn
  right
  have h0 : g (k-1) < g k := by
    refine lt_of_le_of_ne (hmg _ (by omega)) fun he => ?_
    have hm : k-1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),he.trans hg⟩
    have : k ≤ k-1 := S.min'_le _ hm
    omega
  have h1 := hmg (k+1) (by omega)
  have h2 : f (k-1+1) - f (k-1) ≤ f (k+1) - f k :=
    hf (show k-1 < n by omega) (show k < n by omega) (by omega)
  unfold g at h0 h1
  have hh := ordinate_succ γ (k-1)
  rw [show k-1+1 = k by omega] at hh h2
  rw [ordinate_succ] at h1
  linarith only [h0,h1,h2,hh]

lemma ordinate_le (hb : MonotoneOn β (Set.Iio n))
    (h : ∀ k, IsVertex n γ k → ordinate β k ≤ ordinate γ k) {i} (hi : i ≤ n) :
    ordinate β i ≤ ordinate γ i := by
  obtain ⟨k,hk,hm⟩ := exists_vertex_max γ (n := n) (f := ordinate β) (by
    simpa [ordinate_succ] using hb)
  exact sub_nonpos.mp ((hm i hi).trans (sub_nonpos.mpr (h k hk)))

/-! ## Slope thresholds -/

lemma numSlopesLE_le (n) (γ) (s) : numSlopesLE n γ s ≤ n := by
  unfold numSlopesLE
  exact (card_filter_le ..).trans (card_range _).le

lemma lt_numSlopesLE (h : MonotoneOn γ (Set.Iio n)) {i} :
    i < numSlopesLE n γ s ↔ i < n ∧ γ i ≤ s := by
  let S := (range n).filter (γ · ≤ s)
  constructor
  · intro hi
    have hi' := hi.trans_le (numSlopesLE_le ..)
    refine ⟨hi', le_of_not_gt (fun hgt => ?_)⟩
    have : S ⊆ range i := by
      intro j hj
      obtain ⟨hn,hj⟩ := mem_filter.mp hj
      exact mem_range.mpr (lt_of_not_ge fun hji =>
        hgt.not_ge ((h hi' (mem_range.mp hn) hji).trans hj))
    exact hi.not_ge ((card_le_card this).trans (card_range _).le)
  · rintro ⟨hi,hγ⟩
    have : range (i+1) ⊆ S := by
      intro j hj
      have hji : j ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hn := hji.trans_lt hi
      exact mem_filter.mpr ⟨mem_range.mpr hn, (h hn hi hji).trans hγ⟩
    exact (card_range _).ge.trans (card_le_card this)

lemma numSlopesLE_eq_iff (h : MonotoneOn γ (Set.Iio n)) (hk : k ≤ n) :
    numSlopesLE n γ s = k ↔ (∀ i < n, γ i ≤ s ↔ i < k) := by
  constructor
  · rintro rfl i hi
    rw [lt_numSlopesLE h, and_iff_right hi]
  · intro hi
    have he : (range n).filter (γ · ≤ s) = range k := by
      ext i
      simp only [mem_filter, mem_range]
      by_cases h' : i < n
      · exact (and_iff_right h').trans (hi i h')
      · exact iff_of_false (fun h'' => h' h''.1) (fun h'' => h' (h''.trans_le hk))
    rw [numSlopesLE, he, card_range]

lemma IsVertex.exists_cut (h : IsVertex n γ k) (hm : MonotoneOn γ (Set.Iio n)) :
    ∃ s, numSlopesLE n γ s = k := by
  obtain ⟨hk,hv⟩ := h
  by_cases hz : k = 0
  · subst k
    obtain ⟨s,hs⟩ := exists_lt (γ 0)
    exact ⟨s,(numSlopesLE_eq_iff hm hk).mpr fun i hi =>
      iff_of_false (hs.trans_le (hm ((Nat.zero_le i).trans_lt hi) hi (Nat.zero_le _))).not_ge
        (Nat.not_lt_zero _)⟩
  have hpos : k - 1 < n := by omega
  refine ⟨γ (k - 1),(numSlopesLE_eq_iff hm hk).mpr fun i hi => ?_⟩
  constructor
  · intro hi'
    by_contra! hk'
    have hkn := hk'.trans_lt hi
    exact ((hv.resolve_left hz).resolve_left hkn.ne).not_ge ((hm hkn hi hk').trans hi')
  · exact fun _ => hm hi hpos (by omega)

/-- Gap on the right of a threshold (including thresholds hitting slopes). -/
lemma gap_after (γ : ℕ → ℝ) (n : ℕ) (s : ℝ) :
    ∃ u, s < u ∧ ∀ i < n, s < γ i → u ≤ γ i := by
  let S := (range n).filter (fun i => s < γ i)
  by_cases h : S.Nonempty
  · obtain ⟨j,hj,hmin⟩ := S.exists_min_image γ h
    exact ⟨γ j,(mem_filter.mp hj).2, fun i hi hi' =>
      hmin i (mem_filter.mpr ⟨mem_range.mpr hi,hi'⟩)⟩
  · obtain ⟨u,hu⟩ := exists_gt s
    exact ⟨u,hu,fun i hi hi' => False.elim (h ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hi'⟩⟩)⟩

/-! ## Support function -/

private lemma threshold_sum (γ : ℕ → ℝ) (s : ℝ) (hk : k ≤ n) :
    s * k - ordinate γ k =
      ∑ i ∈ range n, if i < k then s - γ i else 0 := by
  have : (range n).filter (· < k) = range k := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [← sum_filter, this, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_comm]
  rfl

private lemma threshold_le (γ : ℕ → ℝ) (s : ℝ) (i k : ℕ) :
    (if i < k then s - γ i else 0) ≤ max (s - γ i) 0 := by
  split
  · exact le_max_left ..
  · exact le_max_right ..

lemma le_posSum (γ : ℕ → ℝ) (s : ℝ) (hk : k ≤ n) :
    s * k - ordinate γ k ≤ posSum γ n s := by
  rw [threshold_sum _ _ hk]
  exact sum_le_sum fun i _ => threshold_le ..

lemma eq_posSum_iff (hk : k ≤ n) :
    s * k - ordinate γ k = posSum γ n s ↔
      ∀ i < n, if i < k then γ i ≤ s else s ≤ γ i := by
  rw [threshold_sum _ _ hk, posSum, sum_eq_sum_iff_of_le (fun i _ => threshold_le ..)]
  simp only [mem_range]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  split <;> rw [eq_comm] <;> simp

lemma posSum_eq (h : MonotoneOn γ (Set.Iio n)) (s : ℝ) :
    posSum γ n s = s * numSlopesLE n γ s - ordinate γ (numSlopesLE n γ s) := by
  symm
  rw [eq_posSum_iff (numSlopesLE_le ..)]
  intro i hi
  split
  · exact ((lt_numSlopesLE h).mp ‹_›).2
  · exact le_of_not_ge fun hs => (by assumption : ¬ _) ((lt_numSlopesLE h).mpr ⟨hi,hs⟩)

section
open Module

variable {K d : Type} [Field K] [Fintype d] {c : Submodule K (d → K) → ℝ}
  {W U : Submodule K (d → K)}

lemma dim_le (W : Submodule K (d → K)) : finrank K W ≤ Fintype.card d :=
  W.finrank_le.trans (finrank_fintype_fun_eq_card K).le

lemma score_le_posSum (h : ordinate γ (finrank K W) ≤ c W) (s : ℝ) :
    score c s W ≤ posSum γ (Fintype.card d) s :=
  le_trans (sub_le_sub_left h _) (le_posSum _ _ (dim_le W))

lemma of_score_eq_posSum (h : ordinate γ (finrank K W) ≤ c W)
    (he : score c s W = posSum γ (Fintype.card d) s) :
    c W = ordinate γ (finrank K W) ∧
    (∀ i < finrank K W, γ i ≤ s) ∧
    (∀ i < Fintype.card d, finrank K W ≤ i → s ≤ γ i) := by
  have heq : c W = ordinate γ (finrank K W) := by
    unfold score at he
    linarith [le_posSum γ s (dim_le W)]
  rw [score, heq, eq_posSum_iff (dim_le W)] at he
  exact ⟨heq, fun i hi => by simpa [hi] using he i (hi.trans_le (dim_le W)),
    fun i hi hle => by simpa [hle.not_gt] using he i hi⟩

end

open Filter

/-! ## Sums over index sets -/

variable {d : Type} [Fintype d]

lemma sum_initialFinset (e : d ≃ Fin n) (γ : ℕ → ℝ) (hk : k ≤ n) :
    ∑ i ∈ initialFinset e k, γ (e i) = ordinate γ k := by
  unfold ordinate
  refine sum_bij (fun i _ => (e i).val)
    (fun _ hi => mem_range.mpr (mem_initialFinset.mp hi))
    (fun _ _ _ _ hij => e.injective (Fin.ext hij)) ?_ (fun _ _ => rfl)
  intro j hj
  have hj := mem_range.mp hj
  exact ⟨e.symm ⟨j,hj.trans_le hk⟩, by simpa, by simp⟩

lemma card_initialFinset (e : d ≃ Fin n) (hk : k ≤ n) :
    (initialFinset e k).card = k := by
  simpa [ordinate] using sum_initialFinset e (fun _ => 1) hk

lemma sum_gap_of_ne_initial (h : MonotoneOn γ (Set.Iio n)) (e : d ≃ Fin n)
    {I : Finset d} (hI : I.card = k) (hne : I ≠ initialFinset e k) :
    k < n ∧ ordinate γ k + (γ k - γ (k-1)) ≤ ∑ i ∈ I, γ (e i) := by
  classical
  let J := initialFinset e k
  have hk : k ≤ n := by simpa [hI, Fintype.card_congr e] using I.card_le_univ
  have he : I.card = J.card := hI.trans (card_initialFinset e hk).symm
  have hd : (I \ J).Nonempty := sdiff_nonempty.mpr fun hsub =>
    hne (eq_of_subset_of_card_le hsub he.ge)
  have hn : k < n := by
    obtain ⟨i,hi⟩ := hd
    exact lt_of_le_of_lt (not_lt.mp (mt mem_initialFinset.mpr (mem_sdiff.mp hi).2)) (e i).isLt
  have hp := Nat.sub_le k 1
  have hlo : ∑ _i ∈ I \ J, γ k ≤ ∑ i ∈ I \ J, γ (e i) :=
    sum_le_sum fun i hi => h hn (e i).isLt
      (not_lt.mp (mt mem_initialFinset.mpr (mem_sdiff.mp hi).2))
  have hhi : ∑ i ∈ J \ I, γ (e i) ≤ ∑ _i ∈ J \ I, γ (k-1) :=
    sum_le_sum fun i hi => h (e i).isLt (hp.trans_lt hn)
      (by have := mem_initialFinset.mp (mem_sdiff.mp hi).1; omega)
  refine ⟨hn, ?_⟩
  rw [← le_sub_iff_add_le', ← sum_initialFinset e γ hk, ← sum_sdiff_sub_sum_sdiff]
  refine le_trans ?_ (sub_le_sub hlo hhi)
  rw [sum_const, sum_const, ← card_sdiff_comm he, ← smul_sub, nsmul_eq_mul]
  have hc : 1 ≤ ((I \ J).card : ℝ) := by exact_mod_cast card_pos.mpr hd
  exact le_mul_of_one_le_left (sub_nonneg.mpr (h (hp.trans_lt hn) hn hp)) hc

lemma ordinate_le_sum (h : MonotoneOn γ (Set.Iio n)) (e : d ≃ Fin n)
    {I : Finset d} (hI : I.card = k) :
    ordinate γ k ≤ ∑ i ∈ I, γ (e i) := by
  by_cases he : I = initialFinset e k
  · have hk : k ≤ n := by simpa [hI, Fintype.card_congr e] using I.card_le_univ
    rw [he, sum_initialFinset _ _ hk]
  · obtain ⟨hk,hl⟩ := sum_gap_of_ne_initial h e hI he
    exact le_trans (le_add_of_nonneg_right
      (sub_nonneg.mpr (h ((Nat.sub_le k 1).trans_lt hk) hk (Nat.sub_le k 1)))) hl

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Polygon
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Convergence, polygons and subspaces

We study possible limits of normalized minima (profiles) and their
relation to subspace costs. In particular:

* Profile ordinates give lower bounds on costs.
* Stable hulls determine profile dimensions at cuts; existence
  of stable hulls at all cuts is equivalent to convergence.
* Convergence gives polygon and face space conclusions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d e : Type}

/-! ## Passing estimates to slopes -/

section
variable {X : Type*} {l : Filter X} {t : X → ℝ} {f g : X → ℝ} {a b : ℝ}

lemma slope_lt_eventually (ht : Tendsto t l atTop)
    (hf : Tendsto (fun x => f x / t x) l (𝓝 a)) (h : a < b) :
    ∀ᶠ x in l, f x < b * t x := by
  filter_upwards [hf.eventually (gt_mem_nhds h), ht.eventually (eventually_gt_atTop 0)]
    with x h hx
  exact (div_lt_iff₀ hx).mp h

lemma lt_slope_eventually (ht : Tendsto t l atTop)
    (hf : Tendsto (fun x => f x / t x) l (𝓝 a)) (h : b < a) :
    ∀ᶠ x in l, b * t x < f x := by
  filter_upwards [hf.eventually (lt_mem_nhds h), ht.eventually (eventually_gt_atTop 0)]
    with x h hx
  exact (lt_div_iff₀ hx).mp h


lemma slope_le [l.NeBot] (ht : Tendsto t l atTop)
    (hf : Tendsto (fun x => f x / t x) l (𝓝 a))
    (hg : Tendsto (fun x => g x / t x) l (𝓝 b))
    (C : ℝ) (h : ∀ᶠ x in l, f x ≤ g x + C) : a ≤ b := by
  have hu := hg.add (ht.const_div_atTop C)
  rw [add_zero] at hu
  refine le_of_tendsto_of_tendsto hf hu ?_
  filter_upwards [h, ht.eventually (eventually_ge_atTop 0)] with x h hx
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hx

lemma slope_congr (ht : Tendsto t l atTop)
    (hg : Tendsto (fun x => g x / t x) l (𝓝 b))
    (C : ℝ) (h : ∀ᶠ x in l, |f x - g x| ≤ C) :
    Tendsto (fun x => f x / t x) l (𝓝 b) := by
  have hs : Tendsto (fun x => f x / t x - g x / t x) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (ht.const_div_atTop C)
    filter_upwards [h, ht.eventually (eventually_ge_atTop 0)] with x h hx
    rw [norm_eq_abs, ← sub_div, abs_div, abs_of_nonneg hx]
    exact div_le_div_of_nonneg_right h hx
  simpa only [sub_add_cancel, zero_add] using hs.add hg

lemma slope_linear (ht : Tendsto t l atTop) (b : ℝ) :
    Tendsto (fun x => b * t x / t x) l (𝓝 b) :=
  tendsto_const_nhds.congr'
    ((ht.eventually (eventually_gt_atTop 0)).mono
      fun _ hx => (mul_div_cancel_right₀ b hx.ne').symm)
lemma slope_ordinate {f : X → ℕ → ℝ} {α : ℕ → ℝ} {k : ℕ}
    (h : ∀ i < k, Tendsto (fun x => f x i / t x) l (𝓝 (α i))) :
    Tendsto (fun x => ordinate (f x) k / t x) l (𝓝 (ordinate α k)) := by
  simp_rw [ordinate, Finset.sum_div]
  exact tendsto_finsetSum _ (fun i hi => h i (Finset.mem_range.mp hi))

end

namespace TestSystem

variable [Fintype d] {A : TestSystem S d} {t u : ℕ → ℝ} {α β γ : ℕ → ℝ}

lemma Profile.ordinate_limit (h : A.Profile t α) {k : ℕ} (hk : k ≤ Fintype.card d) :
    Tendsto (fun n => ordinate (A.minimum (t n)) k / t n) atTop (𝓝 (ordinate α k)) :=
  slope_ordinate fun i hi => h.tendsto i (hi.trans_le hk)

lemma Profile.comp (h : A.Profile t α) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    A.Profile (t ∘ φ) α :=
  ⟨h.times.comp hφ, fun i hi => (h.tendsto i hi).comp hφ, h.mono, h.sum⟩

variable [Gauge.MinkowskiLaws.{0,0}]

lemma profile_of_limits (ht : Tendsto t atTop atTop)
    (h : ∀ i < Fintype.card d, Tendsto (fun n => A.minimum (t n) i / t n) atTop (𝓝 (α i))) :
    A.Profile t α where
  times := ht
  tendsto := h
  mono := by
    intro i hi j hj hij
    refine le_of_tendsto_of_tendsto (h i hi) (h j hj) ?_
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with n hn
    exact div_le_div_of_nonneg_right (A.minimum_mono (t n) hi hj hij) hn
  sum := by
    obtain ⟨C,hC⟩ := A.minsum
    refine tendsto_nhds_unique (slope_ordinate h) (slope_congr ht (slope_linear ht _) C ?_)
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with n hn
    exact hC _ hn

lemma profile (A : TestSystem S d) (ht : Tendsto t atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ α, A.Profile (t ∘ φ) α := by
  obtain ⟨C,_,hC⟩ := A.minimum_linear
  let f (n : ℕ) (i : Fin (Fintype.card d)) := A.minimum (t n) i.val / t n
  have hbd : ∀ᶠ n in atTop, f n ∈ Set.Icc (fun _ => -C) (fun _ => C) := by
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
    have hp : 0 < t n := zero_lt_one.trans_le hn
    have hi (i) : |f n i| ≤ C := by
      unfold f
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
      exact hC _ hn _ i.isLt
    exact ⟨fun i => (abs_le.mp (hi i)).1, fun i => (abs_le.mp (hi i)).2⟩
  obtain ⟨α,_,φ,hφ,h⟩ := isCompact_Icc.tendsto_subseq' hbd.frequently
  refine ⟨φ,hφ,fun i => if hi : i < Fintype.card d then α ⟨i,hi⟩ else 0,
    profile_of_limits (ht.comp hφ.tendsto_atTop) (fun i hi => ?_)⟩
  rw [dite_eq_left hi]
  exact tendsto_pi_nhds.mp h ⟨i,hi⟩

lemma exists_profile (A : TestSystem S d) : ∃ t α, A.Profile t α := by
  obtain ⟨_,_,α,h⟩ := A.profile tendsto_natCast_atTop_atTop
  exact ⟨_,α,h⟩

lemma HasLimits.profile (h : A.HasLimits γ) (ht : Tendsto t atTop atTop) :
    A.Profile t γ :=
  profile_of_limits ht fun i hi => (h i hi).comp ht

lemma HasLimits.mono (h : A.HasLimits γ) :
    MonotoneOn γ (Set.Iio (Fintype.card d)) :=
  (h.profile tendsto_natCast_atTop_atTop).mono

lemma limit_of_profiles {a : ℝ} {i} (hi : i < Fintype.card d)
    (h : ∀ t α, A.Profile t α → α i = a) :
    Tendsto (fun t => A.minimum t i / t) atTop (𝓝 a) := by
  apply tendsto_of_subseq_tendsto
  intro t ht
  obtain ⟨φ,_,α,hα⟩ := A.profile ht
  rw [← h _ _ hα]
  exact ⟨φ,hα.tendsto i hi⟩

lemma converges_of_profile_le
    (h : ∀ t u α β, A.Profile t α → A.Profile u β →
      ∀ i < Fintype.card d, α i ≤ β i) :
    A.Converges := by
  obtain ⟨t,α,hα⟩ := A.exists_profile
  exact ⟨α,fun i hi => limit_of_profiles hi fun _ _ hβ =>
    le_antisymm (h _ _ _ _ hβ hα i hi) (h _ _ _ _ hα hβ i hi)⟩

lemma divergence (A : TestSystem S d) (h : ¬ A.Converges) :
    ∃ (t u : ℕ → ℝ) (α β : ℕ → ℝ) (k : ℕ),
      A.Profile t α ∧ A.Profile u β ∧
      0 < k ∧ k < Fintype.card d ∧ α (k - 1) < α k ∧ ordinate α k < ordinate β k := by
  by_contra hc
  apply h
  have hle {t u α β} (hp : A.Profile t α) (hq : A.Profile u β)
      {i} (hi : i ≤ Fintype.card d) : ordinate β i ≤ ordinate α i := by
    refine ordinate_le hq.mono (fun k hv => ?_) hi
    by_cases hz : k = 0
    · simp [hz]
    by_cases hn : k = Fintype.card d
    · rw [hn, hp.sum, hq.sum]
    exact le_of_not_gt fun hlt => hc ⟨t,u,α,β,k,hp,hq,Nat.pos_of_ne_zero hz,
      lt_of_le_of_ne hv.1 hn, (hv.2.resolve_left hz).resolve_left hn, hlt⟩
  exact converges_of_profile_le fun _ _ _ _ hp hq _ hi =>
    (ordinate_injective (fun k hk => le_antisymm (hle hq hp hk) (hle hp hq hk)) hi).le

/-! ## Data points -/

variable {U : Submodule K (d → K)}

lemma Profile.le_restrict (h : A.Profile t α)
    (hr : (A.restrict U).Profile t β) {i} (hi : i < finrank K U) :
    α i ≤ β i := by
  obtain ⟨C,hC⟩ := A.minimum_le_restrict U
  refine slope_le h.times (h.tendsto i (hi.trans_le (dim_le U)))
    (hr.tendsto i (by rwa [Fintype.card_fin])) C ?_
  filter_upwards [h.times.eventually (eventually_ge_atTop 0)] with n hn
  exact hC _ hn i hi

lemma Profile.le_cost (h : A.Profile t α) (U : Submodule K (d → K)) :
    ordinate α (finrank K U) ≤ A.cost U := by
  obtain ⟨φ,hφ,β,hr⟩ := (A.restrict U).profile h.times
  rw [← cost_restrict, ← hr.sum, Fintype.card_fin]
  exact Finset.sum_le_sum fun _ hi =>
    (h.comp hφ.tendsto_atTop).le_restrict hr (Finset.mem_range.mp hi)

lemma Profile.first_bound (h : A.Profile t α) (U : Submodule K (d → K))
    (hu : 0 < finrank K U) :
    α 0 ≤ A.cost U / finrank K U := by
  rw [le_div_iff₀' (by exact_mod_cast hu : (0:ℝ) < finrank K U)]
  have he : (∑ _i ∈ Finset.range (finrank K U), α 0) =
      (finrank K U : ℝ) * α 0 := by simp
  rw [← he]
  refine le_trans ?_ (h.le_cost U)
  refine Finset.sum_le_sum fun i hi => h.mono (show 0 < _ from hu.trans_le (dim_le U))
    (show i < _ from (Finset.mem_range.mp hi).trans_le (dim_le U)) (Nat.zero_le i)

lemma HasLimits.le_cost (h : A.HasLimits γ) (U : Submodule K (d → K)) :
    ordinate γ (finrank K U) ≤ A.cost U :=
  (h.profile tendsto_natCast_atTop_atTop).le_cost U

lemma HasLimits.restrict (h : A.HasLimits γ)
    (hu : A.cost U = ordinate γ (finrank K U)) :
    (A.restrict U).HasLimits γ := by
  intro i hi
  refine limit_of_profiles hi fun t β hr => ?_
  have he : ordinate γ (finrank K U) = ordinate β (finrank K U) := by
    rw [← hu, ← cost_restrict, ← hr.sum, Fintype.card_fin]
  apply Eq.symm
  rw [Fintype.card_fin] at hi
  exact (Finset.sum_eq_sum_iff_of_le
    (fun j hj => (h.profile hr.times).le_restrict hr (Finset.mem_range.mp hj))).mp
    he i (Finset.mem_range.mpr hi)

end TestSystem

lemma room_before {n : ℕ} {γ : ℕ → ℝ} {s : ℝ} (h : ∀ i < n, γ i < s) :
    ∃ a < s, ∀ i < n, γ i < a := by
  obtain ⟨u,hu,hu'⟩ := gap_after (fun i => -γ i) n (-s)
  obtain ⟨b,hb,hbu⟩ := exists_between hu
  exact ⟨-b, neg_lt.mp hb, fun i hi =>
    lt_neg.mpr (hbu.trans_le (hu' i hi (neg_lt_neg (h i hi))))⟩

lemma eventually_below_nat {X : Type*} {l : Filter X} {p : X → ℕ → Prop} {n : ℕ}
    (h : ∀ i < n, ∀ᶠ x in l, p x i) :
    ∀ᶠ x in l, ∀ i < n, p x i :=
  (eventually_all_finite (p := fun i x => p x i) (Set.finite_Iio n)).mpr h

namespace TestSystem

variable [Fintype d] {A : TestSystem S d} {t : ℕ → ℝ} {α γ : ℕ → ℝ}
  {U : Submodule K (d → K)} {s : ℝ}
  [Gauge.MinkowskiLaws.{0,0}]

lemma HasLimits.full (h : A.HasLimits γ) (hs : ∀ i < Fintype.card d, γ i < s) :
    ∀ᶠ t in atTop, A.low t (s * t) = ⊤ := by
  have : ∀ᶠ t in atTop, ∀ i < Fintype.card d, A.minimum t i < s * t :=
    eventually_below_nat fun i hi => slope_lt_eventually tendsto_id (h i hi) (hs i hi)
  exact this.mono fun t ht => A.low_top t (fun i hi => (ht i hi).le)

lemma HasLimits.le_low (h : A.HasLimits γ)
    (hu : A.cost U = ordinate γ (finrank K U)) (hs : ∀ i < finrank K U, γ i < s) :
    ∀ᶠ t in atTop, U ≤ A.low t (s * t) := by
  obtain ⟨a,ha,hlt⟩ := room_before hs
  have hf := (h.restrict hu).full (s := a) (by rwa [Fintype.card_fin])
  filter_upwards [hf, (A.pulls_incl U).eventually_map_low ha] with t he hm
  rwa [he, Submodule.map_top, range_incl] at hm

/-! ## Dimensions for stable hulls -/

lemma StableHull.profile_cut (hu : A.StableHull s U)
    (h : A.Profile t α) {i} (hi : i < Fintype.card d) :
    α i ≤ s ↔ i < finrank K U := by
  constructor
  · intro hs
    obtain ⟨δ,hδ,he⟩ := hu.upper
    have hlt := hs.trans_lt (lt_add_of_pos_right _ hδ)
    obtain ⟨n,hn,hn'⟩ :=
      ((slope_lt_eventually h.times (h.tendsto i hi) hlt).and
        (h.times.eventually he)).exists
    exact ((A.minimum_le_iff _ hi).mp hn.le).trans_le (Submodule.finrank_mono hn')
  · intro hiu
    by_contra! hc
    obtain ⟨a,hsa,hlt⟩ := exists_between hc
    obtain ⟨n,hn,hn'⟩ :=
      ((lt_slope_eventually h.times (h.tendsto i hi) hlt).and
        (h.times.eventually (hu.lower a hsa))).exists
    exact hn.not_ge (A.minimum_le _ (hiu.trans_le (Submodule.finrank_mono hn')))

lemma converges_of_stable (h : ∀ s, ∃ U, A.StableHull s U) : A.Converges := by
  refine converges_of_profile_le fun _ _ _ β hp hq i hi => ?_
  obtain ⟨U,hu⟩ := h (β i)
  exact (hu.profile_cut hp hi).mpr ((hu.profile_cut hq hi).mp le_rfl)

lemma StableHull.cut (hu : A.StableHull s U)
    (h : A.HasLimits γ) {i} (hi : i < Fintype.card d) :
    γ i ≤ s ↔ i < finrank K U :=
  hu.profile_cut (h.profile tendsto_natCast_atTop_atTop) hi

lemma StableHull.dim (hu : A.StableHull s U) (h : A.HasLimits γ) :
    finrank K U = numSlopesLE (Fintype.card d) γ s :=
  ((numSlopesLE_eq_iff h.mono (dim_le U)).mpr (fun _ hi => hu.cut h hi)).symm

lemma StableHull.cost (hu : A.StableHull s U) (h : A.HasLimits γ) :
    A.cost U = ordinate γ (finrank K U) := by
  refine le_antisymm ?_ (h.le_cost U)
  obtain ⟨t,β,hr⟩ := (A.restrict U).exists_profile
  obtain ⟨δ,hδ,he⟩ := hu.upper
  obtain ⟨C,hC⟩ := A.restrict_minimum_le U
  rw [← cost_restrict, ← hr.sum, Fintype.card_fin]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hid := hi.trans_le (dim_le U)
  refine slope_le hr.times (hr.tendsto i (by rwa [Fintype.card_fin]))
    ((h.profile hr.times).tendsto i hid) C ?_
  have hlt := ((hu.cut h hid).mpr hi).trans_lt (lt_add_of_pos_right s hδ)
  apply hr.times.eventually (p := fun t => (A.restrict U).minimum t i ≤ A.minimum t i + C)
  filter_upwards [he, slope_lt_eventually tendsto_id (h i hid) hlt] with r he hlt
  exact hC r i hid ((A.low_mono r hlt.le).trans he)

lemma StableHull.score_eq (hu : A.StableHull s U) (h : A.HasLimits γ) :
    score A.cost s U = posSum γ (Fintype.card d) s := by
  rw [score, hu.cost h, hu.dim h, posSum_eq h.mono]

lemma StableHull.face (hu : A.StableHull s U) (h : A.HasLimits γ) :
    HasFace A.cost γ s U where
  dim_eq := hu.dim h
  score_eq := hu.score_eq h
  le W := (score_le_posSum (h.le_cost W) s).trans_eq (hu.score_eq h).symm
  greatest {W} he := by
    obtain ⟨hc,hγ,_⟩ := of_score_eq_posSum (h.le_cost W) (he.trans (hu.score_eq h))
    obtain ⟨δ,hδ,hup⟩ := hu.upper
    have hlo := h.le_low hc (fun i hi => (hγ i hi).trans_lt (lt_add_of_pos_right _ hδ))
    obtain ⟨_,hl,hr⟩ := (hlo.and hup).exists
    exact hl.trans hr

/-! ## Eventual constancy -/

omit [Gauge.MinkowskiLaws.{0,0}] in
private lemma constant_chain {X : Type*} (F : ℝ → X) {T : ℝ}
    (step : ∀ u v, T ≤ u → u ≤ v → v ≤ u + 1 → F v = F u) :
    ∀ᶠ t in atTop, F t = F T := by
  have he (n : ℕ) : F (T + n) = F T := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (step _ _ (le_add_of_nonneg_right (Nat.cast_nonneg n))
        (le_add_of_nonneg_right zero_le_one) le_rfl).trans ih
  filter_upwards [eventually_ge_atTop T] with t ht
  let n := ⌊t - T⌋₊
  refine (step (T + n) t (le_add_of_nonneg_right (Nat.cast_nonneg n)) ?_ ?_).trans (he n)
  · rw [← le_sub_iff_add_le']
    exact Nat.floor_le (sub_nonneg.mpr ht)
  · rw [add_assoc, ← sub_le_iff_le_add']
    exact (Nat.lt_floor_add_one _).le

omit [Gauge.MinkowskiLaws.{0,0}] in
lemma low_constant (A : TestSystem S d) {a b : ℝ} {g : ℕ} (hab : a < b)
    (ha : ∀ᶠ t in atTop, finrank K (A.low t (a*t)) = g)
    (hb : ∀ᶠ t in atTop, finrank K (A.low t (b*t)) = g) :
    ∃ U, ∀ᶠ t in atTop, A.low t (a*t) = U := by
  obtain ⟨C,hC,h⟩ := A.ht_lip
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (ha.and (hb.and (eventually_add_lt_slope hab (|a| + C))))
  have eq (u v) (hu : T ≤ u) (huv : u ≤ v) (hv : v ≤ u + 1) :
      A.low v (a*v) = A.low u (b*u) := by
    refine Submodule.eq_of_le_of_finrank_eq (low_le fun x _ hx => mem_low ?_)
      ((hT v (hu.trans huv)).1.trans (hT u hu).2.1.symm)
    have huv' : |u - v| ≤ 1 := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]; linarith
    have hv' : a*v ≤ a*u + |a| := by
      rw [← sub_le_iff_le_add', ← mul_sub]
      exact (mul_le_mul_of_nonneg_right (le_abs_self a) (sub_nonneg.mpr huv)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (by linarith))
    apply (h u v x).trans
    refine (add_le_add (hx.trans hv') (mul_le_of_le_one_right hC huv')).trans ?_
    rw [add_assoc]
    exact (hT u hu).2.2.le
  refine ⟨_, constant_chain (fun t => A.low t (a*t)) (T := T) (fun u v hu huv hv => ?_)⟩
  exact (eq u v hu huv hv).trans
    (eq u u hu le_rfl (le_add_of_nonneg_right zero_le_one)).symm
lemma HasLimits.cut_dim (h : A.HasLimits γ) {a} (ha : s < a)
    (hgap : ∀ i < Fintype.card d, s < γ i → a < γ i) :
    ∀ᶠ t in atTop, finrank K (A.low t (a*t)) = numSlopesLE (Fintype.card d) γ s := by
  have he : ∀ᶠ t in atTop, ∀ i < Fintype.card d, A.minimum t i ≤ a*t ↔ γ i ≤ s := by
    refine eventually_below_nat fun i hi => ?_
    rcases le_or_gt (γ i) s with hle|hgt
    · filter_upwards [slope_lt_eventually tendsto_id (h i hi) (hle.trans_lt ha)] with t ht
      exact iff_of_true ht.le hle
    · filter_upwards [lt_slope_eventually tendsto_id (h i hi) (hgap i hi hgt)] with t ht
      exact iff_of_false ht.not_ge hgt.not_ge
  filter_upwards [he] with t ht
  exact ((numSlopesLE_eq_iff h.mono (dim_le _)).mpr fun i hi =>
    (ht i hi).symm.trans (A.minimum_le_iff t hi)).symm

lemma HasLimits.stable (h : A.HasLimits γ) (s : ℝ) : ∃ U, A.StableHull s U := by
  obtain ⟨u,hsu,hgap⟩ := gap_after γ (Fintype.card d) s
  obtain ⟨b,hsb,hbu⟩ := exists_between hsu
  obtain ⟨a,hsa,hab⟩ := exists_between hsb
  have hd (c : ℝ) (hc : s < c) (hcu : c < u) :=
    h.cut_dim hc (fun i hi hlt => hcu.trans_le (hgap i hi hlt))
  have ha := hd a hsa (hab.trans hbu)
  obtain ⟨U,hu⟩ := A.low_constant hab ha (hd b hsb hbu)
  refine ⟨U,stableHull_of_agrees hsa fun c hc => ?_⟩
  filter_upwards [hu, ha, hd c hc.1 (hc.2.trans_lt (hab.trans hbu)),
    eventually_ge_atTop (0:ℝ)] with t hu ha hc' ht
  exact (Submodule.eq_of_le_of_finrank_eq
    (A.low_mono t (mul_le_mul_of_nonneg_right hc.2 ht)) (hc'.trans ha.symm)).trans hu

lemma converges_iff_stable (A : TestSystem S d) :
    A.Converges ↔ ∀ s, ∃ U, A.StableHull s U :=
  ⟨fun ⟨_,h⟩ => h.stable, converges_of_stable⟩

lemma Converges.stableHull (h : A.Converges) (s : ℝ) :
    ∃ U, IsLargest A.cost s U ∧ A.StableHull s U := by
  obtain ⟨γ,h⟩ := h
  obtain ⟨U,hu⟩ := h.stable s
  exact ⟨U,(hu.face h).toIsLargest,hu⟩

lemma Converges.retract [Fintype e] {B : TestSystem S e}
    (h : B.Converges)
    (f : (d → K) →ₗ[K] (e → K)) (g : (e → K) →ₗ[K] (d → K))
    (hr : g.comp f = LinearMap.id) (hf : A.Pulls B f) (hg : B.Pulls A g) :
    A.Converges := by
  refine converges_of_stable fun s => ?_
  obtain ⟨U,hu⟩ := B.converges_iff_stable.mp h s
  exact ⟨_,hu.retract f g hr hf hg⟩

/-! ## The polygon conclusions -/

lemma StableHull.span (hu : A.StableHull s U) :
    ∀ᶠ t in atTop, ∀ b, A.Realizes t b →
      Submodule.span K (b '' {i | i.val < finrank K U}) = U := by
  obtain ⟨a,ha,h⟩ := hu.agrees
  filter_upwards [h a ⟨ha,le_rfl⟩] with t ht b hb
  rw [← ht]
  refine Eq.trans ?_ (hb.low (a*t)).symm
  have he : {i : Fin (Fintype.card d) | i.val < finrank K (A.low t (a*t))} =
      {i | A.minimum t i.val ≤ a*t} :=
    Set.ext fun i => (A.minimum_le_iff t i.isLt).symm
  rw [he]

lemma StableHull.unique_cost (hu : A.StableHull s U) (h : A.HasLimits γ)
    (W : Submodule K (d → K)) (hd : finrank K W = finrank K U)
    (hc : A.cost W = ordinate γ (finrank K U)) :
    W = U := by
  refine Submodule.eq_of_le_of_finrank_eq ((hu.face h).greatest ?_) hd
  rw [score, score, hd, hc, hu.cost h]

lemma HasLimits.polygon (h : A.HasLimits γ) : A.PolygonConclusions γ where
  mono := h.mono
  le := h.le_cost
  attains hv := by
    obtain ⟨s,hs⟩ := hv.exists_cut h.mono
    obtain ⟨U,hu⟩ := h.stable s
    rw [← hs, ← hu.dim h]
    exact ⟨U,rfl,hu.cost h⟩
  vertex hv := by
    obtain ⟨s,hs⟩ := hv.exists_cut h.mono
    obtain ⟨U,hu⟩ := h.stable s
    rw [← hs, ← hu.dim h]
    exact ⟨U,rfl,hu.cost h,hu.unique_cost h,hu.span⟩

lemma Converges.generic (h : A.Converges) : A.Generic := by
  intro t ht x hx hesc s hs
  have hdim : 0 < Fintype.card d := by
    obtain ⟨n,hn⟩ := hx.exists
    contrapose! hn
    exact funext fun i => False.elim (hn.not_gt (Fintype.card_pos_iff.mpr ⟨i⟩))
  obtain ⟨U,hu,hull⟩ := h.stableHull s
  have hproper : U ≠ ⊤ := by
    intro he
    have hle := hu.le ⊥
    rw [he, score, finrank_bot, cost_bot, score, finrank_top,
      finrank_fintype_fun_eq_card, Nat.cast_zero, mul_zero, sub_zero, sub_nonneg] at hle
    rw [lt_div_iff₀ (by exact_mod_cast hdim : (0:ℝ) < Fintype.card d)] at hs
    exact hs.not_ge hle
  obtain ⟨δ,hδ,hup⟩ := hull.upper
  filter_upwards [ht.eventually hup, ht.eventually (eventually_gt_atTop 0),
    hesc U hproper] with n hup ht' hn
  rw [le_div_iff₀ ht']
  exact le_of_not_gt fun hlt => hn (hup (mem_low (hlt.le.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ.le) ht'.le))))

end TestSystem
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Wedge
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exterior coordinates for moving minima

For a square system the compound measures exterior coordinates.
Using only the determinant triangle bound, the sum of minima, and
an exchange of one basis vector, we get height estimates in both
directions for exterior coordinates in a minimum basis, to bounded error.

This lets us prove convergence from generic bounds: first for the
first minimum, then by exterior powers for all minima.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d e : Type}

open Gauge
open Set (powersetCard)

lemma compound_abv_le {L : Type} [Field L] [Algebra K L] {v : Place K}
    {α : AbsoluteValue L ℝ} (hα : IsSeminorm v α) (M : Matrix d e L)
    (r : d → ℝ) (c : e → ℝ) (h : ∀ i j, α (M i j) ≤ exp (r i + c j))
    (k : ℕ) (I : powersetCard d k) (J : powersetCard e k) :
    α (M.compound k I J) ≤ exp ((∑ i ∈ I.val, r i) +
      (∑ j ∈ J.val, c j) + k * arch v (log k)) := by
  rw [Matrix.compound_apply]
  have h' := abv_det_le hα (M.submatrix (enumSub I) (enumSub J))
    (fun i => r (enumSub I i)) (fun j => c (enumSub J j)) (fun i j => h ..)
  rwa [sum_enumSub, sum_enumSub, Fintype.card_fin] at h'

variable [Fintype d]

namespace BasisSystem
variable (B : BasisSystem S d)


lemma evalMat_apply (v : S) (b : Basis d K (d → K)) (i j : d) :
    B.evalMat v b i j = (B.toTest.test v).row i (b j) :=
  (Tests.ofMatrix_apply (B.matrix v) (B.wt v) i (b j)).symm

lemma mag_eval (v : S) (b : Basis d K (d → K)) (t : ℝ) (j : d) (c : ℝ) :
    B.toTest.mag t v.val (b j) ≤ exp c ↔
      ∀ i, ‖B.evalMat v b i j‖ ≤ exp (-(B.wt v i * t) + c) := by
  rw [TestSystem.mag_marked, Tests.mag_le_exp]
  refine forall_congr' fun (i : d) => ?_
  rw [evalMat_apply, neg_add_eq_sub]
  rfl

lemma evalMat_compound (k : ℕ) (v : S) (b : Basis d K (d → K)) :
    (B.compound k).evalMat v (compoundBasis k b) = (B.evalMat v b).compound k := by
  rw [evalMat, evalMat, matrix_compound, basisMat_compoundBasis,
    Matrix.compound_mul, Matrix.compound_map]

lemma mag_compound (k : ℕ) (t : ℝ) (v : Place K) (b : Basis d K (d → K))
    (c : d → ℝ) (hc : ∀ j, B.toTest.mag t v (b j) ≤ exp (c j)) (J : powersetCard d k) :
    (B.compound k).toTest.mag t v (compoundBasis k b J) ≤
      exp ((∑ j ∈ J.val, c j) + k * arch v (log k)) := by
  by_cases hv : v ∈ S
  · lift v to S using hv
    rw [mag_eval, evalMat_compound]
    intro I
    rw [wt_compound, Finset.sum_mul, ← Finset.sum_neg_distrib, ← add_assoc]
    exact compound_abv_le (α := NormedField.toAbsoluteValue _)
      (isSeminorm_completion v.val) (B.evalMat v b) (fun i => -(B.wt v i * t)) c
      (fun i j => (B.mag_eval ..).mp (hc j) i) k I J
  · simp_rw [TestSystem.mag_unmarked _ _ hv] at hc ⊢
    rw [compoundBasis_apply]
    refine Gauge.sup_le (v := v) (exp_pos _).le fun I => ?_
    have h := compound_abv_le (isSeminorm_abv v) (basisMat b) (fun _ => 0) c
      (fun i j => by rw [zero_add]; exact (le_supNormAt v (b j) i).trans (hc j)) k I J
    rw [Finset.sum_const_zero, zero_add] at h
    exact h
lemma ht_compound (k : ℕ) (t : ℝ) (b : Basis d K (d → K)) (J : powersetCard d k) :
    (B.compound k).toTest.ht t (compoundBasis k b J) ≤
      (∑ j ∈ J.val, B.toTest.ht t (b j)) + k * log k := by
  refine ((B.compound k).toTest.hasMean_ht t _).le
    ((hasMean_sum (s := J.val) (fun j _ => B.toTest.hasMean_ht t (b j))).add
      ((hasMean_arch _).const_mul _)) fun v => ?_
  refine (log_le_iff_le_exp ((B.compound k).toTest.mag_pos t v
    ((compoundBasis k b).ne_zero J))).mpr ?_
  exact B.mag_compound k t v b _
    (fun j => (exp_log (B.toTest.mag_pos t v (b.ne_zero j))).ge) J

end BasisSystem

open Finset (univ)

lemma TestSystem.lower_basis (A : TestSystem S d) (t : ℝ) (b : Basis d K (d → K))
    (g : d → ℝ) (h : ∀ i, A.ht t (b i) ≤ g i) (C : ℝ)
    (hs : ∑ i, g i ≤ Gauge.cost (A.mag t) + C)
    (i : d) (x : d → K) (hx : b.repr x i ≠ 0) :
    g i - C ≤ A.ht t x := by
  rw [← det_update] at hx
  obtain ⟨b',hb⟩ := exists_basis_det b hx
  have hcost : Gauge.cost (A.mag t) ≤ ∑ j, A.ht t (b' j) :=
    (A.good t).cost_le_sum_height b'
  have h' : ∑ j ∈ univ.erase i, A.ht t (b' j) ≤ ∑ j ∈ univ.erase i, g j := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [hb, Function.update_of_ne (Finset.mem_erase.mp hj).1]
    exact h j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs hcost
  have hi : b' i = x := by rw [hb, Function.update_self]
  rw [hi] at hcost
  linarith only [hs, hcost, h']

namespace BasisSystem

variable [MinkowskiLaws.{0,0}] (B : BasisSystem S d) (k : ℕ)

/-- The total of the k-th exterior profile data, with multiplicity,
tracks gauge cost. -/
lemma sum_mu_le_cost :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ e : d ≃ Fin (Fintype.card d),
      ∑ I : powersetCard d k, ∑ i ∈ I.val, B.toTest.minimum t (e i) ≤
        Gauge.cost ((B.compound k).toTest.mag t) + C := by
  obtain ⟨C,hC⟩ := B.toTest.minsum
  obtain ⟨D,hD⟩ := (B.compound k).toTest.gauge_cost
  refine ⟨D + incidenceCard (Fintype.card d) k * C, fun t ht e => ?_⟩
  rw [sum_sum_powersetCard k (fun i => B.toTest.minimum t (e i)),
    e.sum_comp (fun i => B.toTest.minimum t i.val), ← ordinate_eq_fin]
  have h1 := (abs_sub_le_iff.mp (hC t ht)).1
  have h2 := (abs_sub_le_iff.mp (hD t ht)).2
  rw [sub_le_iff_le_add'] at h1 h2
  apply (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (incidenceCard _ k))).trans
  rw [mul_add, ← mul_assoc, ← cost_compound, ← add_assoc]
  exact add_le_add h2 le_rfl

lemma wedge :
    ∃ C, ∀ t : ℝ, 0 ≤ t → ∀ e b, B.toTest.Minimizes t e b → B.WedgeBounds k C t e b := by
  obtain ⟨D,hD⟩ := B.sum_mu_le_cost k
  let c : ℝ := k * log k
  let E := D + Fintype.card (powersetCard d k) * c
  refine ⟨max c (E-c), fun t ht e b hb => ?_⟩
  let g (I : powersetCard d k) := (∑ i ∈ I.val, B.toTest.minimum t (e i)) + c
  have h (I) : (B.compound k).toTest.ht t (compoundBasis k b I) ≤ g I := by
    unfold g c
    unfold TestSystem.Minimizes at hb
    simp_rw [← hb]
    exact B.ht_compound k t b I
  have hs : ∑ I, g I ≤ Gauge.cost ((B.compound k).toTest.mag t) + E := by
    unfold g E
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← add_assoc]
    exact add_le_add (hD t ht e) le_rfl
  refine ⟨fun I => (h I).trans (add_le_add le_rfl (le_max_left ..)), fun I x hx => ?_⟩
  refine le_trans ?_ ((B.compound k).toTest.lower_basis t _ g h E hs I x hx)
  unfold g
  rw [← sub_sub_eq_add_sub _ E c]
  exact sub_le_sub le_rfl (le_max_right ..)

lemma wedge_min (hk : k ≤ Fintype.card d) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      |(B.compound k).toTest.minimum t 0 - ordinate (B.toTest.minimum t) k| ≤ C := by
  obtain ⟨C,hC⟩ := B.wedge k
  let e := Fintype.equivFin d
  let I : powersetCard d k := ⟨initialFinset e k, card_initialFinset e hk⟩
  refine ⟨C, fun t ht => ?_⟩
  obtain ⟨b,hb⟩ := B.toTest.minimizing t e
  have hw := hC t ht e b hb
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add', ← sum_initialFinset e _ hk]
    exact ((B.compound k).toTest.shortest t ((compoundBasis k b).ne_zero I)).trans
      (hw.upper I)
  · obtain ⟨x,hx,he⟩ := (B.compound k).toTest.exists_min_vector t
      (Fintype.card_pos_iff.mpr ⟨I⟩)
    obtain ⟨J,hJ⟩ : ∃ J, (compoundBasis k b).repr x J ≠ 0 := by
      by_contra! hc
      exact hx ((compoundBasis k b).repr.injective (by rw [map_zero]; ext; apply hc))
    rw [← he, sub_le_comm]
    exact le_trans (sub_le_sub
      (ordinate_le_sum (B.toTest.minimum_mono t) e J.property) le_rfl)
      (hw.lower J x hJ)

end BasisSystem

/-! ## From generic bounds to convergence -/

namespace AllGeneric
open TestSystem

variable [MinkowskiLaws.{0,0}] {E : LocalCoeff S} {A : TestSystem S d}

/-- A profile's first slope dominates average cost in some subspace
(by extracting a generic sequence from shortest vectors). -/
lemma average_le_first (h : AllGeneric E) (hA : A.DefinedOver E) (hd : 0 < Fintype.card d)
    {t α} (hp : A.Profile t α) :
    ∃ U : Submodule K (d → K), 0 < finrank K U ∧ A.cost U / finrank K U ≤ α 0 := by
  choose x hx he using fun n => A.exists_min_vector (t n) hd
  obtain ⟨φ,hφ,U,y,hesc,hy⟩ := escapes_in_subspace K x
  let f := (finBasis K U).equivFun
  let z n := f (y n)
  have hze : Escapes K z atTop := hesc.map (f := f.toLinearMap) f.surjective
  have hi (n) : incl U (z n) = x (φ n) := by
    change U.subtype (f.symm (f (y n))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact hy n
  have hz (n) : z n ≠ 0 := by
    intro hc
    exact hx (φ n) (by rw [← hi, hc, map_zero])
  refine ⟨U,?_,?_⟩
  · by_contra! hc
    exact hz 0 (funext fun i => False.elim (Nat.not_lt_zero _ (i.isLt.trans_le hc)))
  · have hp' := hp.comp hφ.tendsto_atTop
    obtain ⟨C,hC⟩ := A.restrict_ht_le U
    refine le_of_forall_lt_imp_le_of_dense fun s hs =>
      slope_le hp'.times (slope_linear hp'.times s) (hp'.tendsto _ hd) C ?_
    have hg := h _ _ (hA.restrict U) _ hp'.times z (Eventually.of_forall hz) hze s
      (by rwa [cost_restrict, Fintype.card_fin])
    filter_upwards [hg, hp'.times.eventually (eventually_gt_atTop 0)] with n hn ht
    rw [le_div_iff₀ ht] at hn
    have hle := hn.trans (hC _ _ (hz n))
    rwa [hi, Function.comp_apply, he] at hle

lemma first_converges (h : AllGeneric E) (hA : A.DefinedOver E) (hd : 0 < Fintype.card d) :
    ∃ a, Tendsto (fun t => A.minimum t 0 / t) atTop (𝓝 a) := by
  have hle {t u α β} (hp : A.Profile t α) (hq : A.Profile u β) : α 0 ≤ β 0 := by
    obtain ⟨U,hu,hb⟩ := h.average_le_first hA hd hq
    exact (hp.first_bound U hu).trans hb
  obtain ⟨_,α,hp⟩ := A.exists_profile
  exact ⟨α 0,limit_of_profiles hd fun _ _ hq => le_antisymm (hle hq hp) (hle hp hq)⟩

lemma basis_converges (h : AllGeneric E) (B : BasisSystem S d)
    (hB : B.toTest.DefinedOver E) : B.toTest.Converges := by
  by_contra hc
  obtain ⟨t,u,α,β,k,hp,hq,_,hk,_,hlt⟩ := B.toTest.divergence hc
  have hcard : 0 < Fintype.card (powersetCard d k) :=
    Fintype.card_pos_iff.mpr ⟨⟨_, card_initialFinset (Fintype.equivFin d) hk.le⟩⟩
  obtain ⟨a,ha⟩ := h.first_converges (B.compound_definedOver hB k) hcard
  obtain ⟨C,hC⟩ := B.wedge_min k hk.le
  have he {r γ} (hr : B.toTest.Profile r γ) : a = ordinate γ k :=
    tendsto_nhds_unique (ha.comp hr.times)
      (slope_congr hr.times (hr.ordinate_limit hk.le) C
        ((hr.times.eventually (eventually_ge_atTop 0)).mono fun n hn => hC _ hn))
  exact hlt.ne ((he hp).symm.trans (he hq))

lemma allConverge (h : AllGeneric E) : AllConverge E := by
  intro d _ A hA
  obtain ⟨B,hf,hg,hB⟩ := A.exists_basis
  exact (h.basis_converges B (hB E hA)).retract _ _ (by simp) hf hg

end AllGeneric
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Proof
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The polygon theorem

Assembly steps, conditional only on the Arith adelic minima laws.
For the box count see BoxCount.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

variable [Arith.Gauge.MinkowskiLaws.{0,0}]

theorem PolygonTheorem.assemblyStep : PolygonTheorem where
  equivs _ :=
    ⟨⟨JointSubspace.allGeneric, AllGeneric.joint⟩,
      ⟨AllGeneric.allConverge, fun h d _ A hA => (h d A hA).generic⟩⟩
  individual _ _ := TestSystem.HasLimits.polygon
  realizes A t := A.realizes t
  attained A t := A.attained t

theorem GeometryResults.assemblyStep : GeometryResults where
  polygon := PolygonTheorem.assemblyStep
  stableHull _ := TestSystem.Converges.stableHull
  retract := TestSystem.Converges.retract
  semistable := semistable_witness
  minimum_mono A t := A.minimum_mono t
  shortest A t := A.shortest t
  minimizing A t := A.minimizing t
  minsum A := A.minsum
  representative A := A.representative
  profile A := A.profile
  divergence A := A.divergence
  wedge B k := B.wedge k
  wedge_min B k := B.wedge_min k

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Key
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instFiniteDimensionalPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNormedAlgebraPadicCompletionPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.proper _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The key obstruction, and interface of the reduction

Paper 6. `Key` is used first with trivial comparisons in order to get
algebraic subspace theorems without assuming an algebraic Subspace
Theorem as input. For that purpose, we need it also with the tilt tested
at a *finite* place (but then only with the trivial comparison).

All constants and cutoffs use exponentials with base `e`.
-/

section
noncomputable section

open NumberField Matrix
open Real (exp)
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Transcendence.CurvePeriods

section
variable {n R : Type*}

namespace RespectsWeight

variable {wt : n → ℝ} {M M' : Matrix n n R}

lemma one [DecidableEq n] [Semiring R] : RespectsWeight wt (1 : Matrix n n R) := by
  intro i j hij
  exact one_apply_ne (ne_of_apply_ne _ hij)

end RespectsWeight
end

variable {K : Type} [Field K] [NumberField K]
variable {n : Type} [Fintype n] [DecidableEq n]

variable {S : Marks K} {cmp : Comparison K n}

namespace Betti

variable (i : RootI K) (B : Betti S cmp)

lemma test_inf (v : InfinitePlace K) :
    B.test i (S.inf v) = (B.chart v (S.inf v)).map (i.equiv v).symm := rfl

lemma test_fin (p : S.finite) :
    B.test i (S.fin p) = (B.r (S.fin p)).map (algebraMap ℚ _) := rfl

lemma map_finiteTest (p : S.finite) {R : Type*} [Field R] [CharZero R] (f : K →+* R) :
    (B.finiteTest p).map f = (B.r (S.fin p)).map (algebraMap ℚ R) := by
  ext
  exact map_ratCast f _

lemma map_finiteTest_test (p : S.finite) :
    (B.finiteTest p).map (algebraMap K _) = B.test i (S.fin p) :=
  B.map_finiteTest p _

lemma unit_eval (u : S) {X : Matrix n n K} (h : IsUnit X) : IsUnit (B.eval i u X) :=
  (B.unit_test i u).mul (h.map (algebraMap K _).mapMatrix)

end Betti

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Reduction_Obstruction
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.compound_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.mat_compound _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.mat_reindex _root_.OAI.NumberTheory.Transcendence.CurvePeriods.ordinate_zero _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Obstruction from the key lemma

Paper 6, § Comparison spaces, reduction from gaps. Given a Betti system
with strictly positive mean weights, and a basis whose first n−1 vectors
have sufficiently low heights, the key lemma excludes exponential-rate tilt
of a coefficient in the normalized equation of their span.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Reduction
open Arith Matrix Module Filter
open Real (exp log)
open Set (powersetCard)
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K}
  {n : Type} [Fintype n] [DecidableEq n] {c : Comparison K n}
  (i : RootI K)

section
open Gauge

private lemma inverse_estimate (X : Matrix n n K) (hx : IsUnit X)
    {E : Place K → ℝ} {m : ℝ} (h : HasMean E m)
    (E₀ : ∀ v, 0 ≤ E v)
    (bound : ∀ v j k, v.abv (X j k) ≤ exp (E v))
    (v : Place K) (j k : n) :
    v.abv (X⁻¹ j k) ≤ exp ((Fintype.card n * (m + log (Fintype.card n))) / v.weight) := by
  let D : ℝ := Fintype.card n
  let F := fun v ↦ D * (E v + arch v (log D))
  have hF : HasMean F (D * (m + log D)) := (h.add (hasMean_arch _)).const_mul D
  have hdet (v) (Y : Matrix n n K) (hy : ∀ r s, v.abv (Y r s) ≤ exp (E v)) :
      v.abv Y.det ≤ exp (F v) := by
    simpa only [F, D, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_zero, add_zero,
      mul_add, abv_place] using abv_det_le (isSeminorm_abv v) Y (fun _ ↦ E v) (fun _ ↦ 0)
        (fun r s ↦ by rw [add_zero]; exact hy r s)
  have hadj : v.abv (X.adjugate j k) ≤ exp (F v) := by
    rw [adjugate_apply]
    refine hdet _ _ (fun r s ↦ ?_)
    rw [updateRow_apply]
    split
    · rw [Pi.single_apply]
      split
      · rw [_root_.map_one]
        exact Real.one_le_exp (E₀ _)
      · rw [_root_.map_zero]
        exact (Real.exp_pos _).le
    · exact bound _ _ _
  have hdet0 := ((isUnit_iff_isUnit_det _).mp hx).ne_zero
  have hlb := hF.lower_bound (fun w ↦ hdet w X (bound w)) hdet0 v
  rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)] at hlb
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, _root_.map_mul,
    map_inv₀, inv_mul_le_iff₀ (v.abv.pos hdet0)]
  exact hadj.trans hlb

variable (S n) in
private lemma inv_bound {C : ℝ} (hC : 0 ≤ C) :
    ∃ A : ℝ, ∀ w : ℝ, 1 ≤ w → ∀ X : Matrix n n K, IsUnit X →
      (∀ v : Place K, v ∉ S → ∀ j k, v.abv (X j k) ≤ 1) →
      (∀ v : S, ∀ j k, v.val.abv (X j k) ≤ exp (C * w)) →
      ∀ v : S, ∀ j k, v.val.abv (X⁻¹ j k) ≤ exp (A * w) := by
  obtain ⟨A, hA⟩ := Finite.exists_le (fun v : S ↦
    (Fintype.card n * (S.mass * C + log (Fintype.card n))) / v.val.weight)
  refine ⟨A, ?_⟩
  intro w hw X hx hout hin v j k
  have hw' := zero_le_one.trans hw
  have hm : HasMean (S.fill (fun _ ↦ C * w)) (S.mass * (C * w)) :=
    ⟨S.light_fill _, S.mean_fill_const _⟩
  refine (inverse_estimate X hx hm ?_ ?_ v.val j k).trans ?_
  · intro v'
    unfold Marks.fill
    split
    · exact mul_nonneg hC hw'
    · exact le_rfl
  · intro v' r s
    unfold Marks.fill
    split
    · next h => exact hin ⟨v', h⟩ r s
    · next h =>
      rw [Real.exp_zero]
      exact hout v' h _ _
  · rw [Real.exp_le_exp]
    apply le_trans _ (mul_le_mul_of_nonneg_right (hA v) hw')
    rw [div_mul_eq_mul_div, mul_assoc, add_mul, ← mul_assoc]
    have hv := v.val.weight_pos
    gcongr
    exact le_mul_of_one_le_right (Real.log_natCast_nonneg _) hw

end

variable (B : Betti S c)

lemma obs_col (v : S) (X : Matrix n n K) (j k : n) :
    obs i B v j (X.col k) = B.eval i v X j k :=
  Tests.ofMatrix_apply (B.test i v) (B.wt v) j (X.col k)

lemma eval_eq (v : S) (X : Matrix n n K) :
    B.eval i v X = Gauge.evalMatrix (obs i B v) X.col := by
  ext j k
  exact (obs_col i B v X j k).symm

lemma obs_le (v : S) (j : n) (x : n → K) (t : ℝ) :
    exp (B.wt v j * t) * ‖obs i B v j x‖ ≤ (loc i B v).mag t x :=
  Tests.le_mag (loc i B v) t j x

lemma obs_le_zeroTime (v : S) (j : n) (x : n → K) :
    ‖obs i B v j x‖ ≤ (loc i B v).mag 0 x := by
  simpa only [mul_zero, Real.exp_zero, one_mul] using obs_le i B v j x 0

variable {i B}

lemma loc_le {v : S} {x : n → K} {t C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j, exp (B.wt v j * t) * ‖obs i B v j x‖ ≤ C) :
    (loc i B v).mag t x ≤ C :=
  Tests.mag_le hC h

lemma loc_le_zeroTime {v : S} {x : n → K} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j, ‖obs i B v j x‖ ≤ C) :
    (loc i B v).mag 0 x ≤ C :=
  loc_le hC fun j ↦ by rw [mul_zero, Real.exp_zero, one_mul]; exact h j

variable (i B)

lemma loc_pos (v : S) (t : ℝ) {x : n → K} (hx : x ≠ 0) :
    0 < (loc i B v).mag t x :=
  ((sys i B).spans v).mag_pos t hx

private lemma coarse (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ w : ℝ, 1 ≤ w → ∀ v x, (loc i B v).mag w x ≤ exp (R * w) →
      ∀ j, max (v.val.abv (x j)) ‖obs i B v j x‖ ≤ exp (C * w) := by
  choose c hc using fun v j ↦
    ((sys i B).spans v).bound 0
      ((Algebra.linearMap K v.val.Completion).comp (LinearMap.proj j))
  choose d _ hd using fun v ↦ (loc i B v).mag_lip
  obtain ⟨C, hC⟩ := Finite.exists_le
    (fun p : S × n ↦ max 0 (c p.1 p.2) + (d p.1 + R))
  refine ⟨max C 0, le_max_right _ _, fun w hw v x hx j ↦ ?_⟩
  have hw₀ := zero_le_one.trans hw
  have hm : (loc i B v).mag 0 x ≤ exp ((d v + R) * w) := by
    have hh := hd v 0 w x
    rw [zero_sub, abs_neg, abs_of_nonneg hw₀] at hh
    rw [add_mul, Real.exp_add]
    exact hh.trans (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)
  let e := max 0 (c v j)
  have ee : e + (d v + R) ≤ max C 0 := le_max_of_le_left (hC (v, j))
  refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ee hw₀))
  rw [add_mul, Real.exp_add]
  have el := le_mul_of_one_le_right (show 0 ≤ e from le_max_left _ _) hw
  apply max_le
  · rw [← Place.norm_algebraMap]
    refine (hc v j x).trans ?_
    exact mul_le_mul (Real.exp_le_exp.mpr ((le_max_right _ _).trans el)) hm
      (Tests.mag_nonneg ..) (Real.exp_pos _).le
  · exact (obs_le_zeroTime i B v j x).trans <| hm.trans <|
      le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp ((le_max_left _ _).trans el))

/-! ### Excluding a band -/

namespace NoBand
variable {J L : Type} {a A : ℝ} {f : J → ℝ}

lemma pullback (h : NoBand a A f) {r : L → J} (hr : Function.Surjective r) :
    NoBand a A (f ∘ r) :=
  fun y z hz ↦ h (r y) (r z) (hr.forall.mpr hz)

lemma scale (h : NoBand a A f) {d : ℝ} (hd : 0 ≤ d) {g : J → ℝ}
    (he : ∀ j, g j = d * f j) :
    NoBand a A g := by
  intro y z hmax hz
  rw [he] at hz
  have hd' : 0 < d := hd.lt_of_ne (Ne.symm (left_ne_zero_of_mul hz.ne'))
  have hz' := pos_of_mul_pos_right hz hd
  have hm (j) : f j ≤ f z := by
    simpa only [he, mul_le_mul_iff_right₀ hd'] using hmax j
  rw [he, he y, mul_left_comm, mul_le_mul_iff_right₀ hd', mul_left_comm (exp (-a)),
    mul_le_mul_iff_right₀ hd']
  exact h y z hm hz'

end NoBand

variable {i B}

lemma NoBand.normal_transfer {v : S} {b b' : Basis n K (n → K)} {j k : n}
    {a A : ℝ} (h : NoBand a A (normal i B v b' k))
    (hh : ∀ l, l ≠ k → b.repr (b' l) j = 0) :
    NoBand a A (normal i B v b j) := by
  let P := (b.toMatrix b').map (algebraMap K v.val.Completion)
  have him := fun b ↦ (isUnit_iff_isUnit_det _).mp (B.unit_eval i v (basisMat_unit b))
  have he : B.eval i v (basisMat b) * P = B.eval i v (basisMat b') := by
    rw [eval_eq, eval_eq]
    exact Gauge.evalMatrix_mul b (obs i B v) b'
  have he' : (B.eval i v (basisMat b))⁻¹ = P * (B.eval i v (basisMat b'))⁻¹ := by
    apply inv_eq_right_inv
    rw [← Matrix.mul_assoc, he, mul_nonsing_inv _ (him b')]
  apply h.scale (norm_nonneg (P j k))
  intro z
  rw [normal, he', Matrix.mul_apply, Fintype.sum_eq_single k, norm_mul]
  · rfl
  · intro l hl
    rw [show P j l = 0 from by simp [P, Basis.toMatrix_apply, hh l hl], zero_mul]

omit [DecidableEq n] in
lemma Allowed.choose_star {v : S} (h : Allowed c v) :
    ∃ star, v = S.inf star ∨ (c = 1 ∧ ∃ p, v = S.fin p) := by
  induction v using S.elim with
  | arch _ => exact ⟨_, .inl rfl⟩
  | nonarch p =>
    obtain ⟨star⟩ : Nonempty (NumberField.InfinitePlace K) := inferInstance
    exact ⟨star, .inr ⟨Or.resolve_left h (Place.not_isInf_fin _), p, rfl⟩⟩

private lemma obstruction_of_mag
    (key : Key i c) {v : S} (hv : Allowed c v)
    {κ : ℝ} (hκ : 0 < κ) (hm : ∀ u, κ * Fintype.card n ≤ ∑ j, B.wt u j)
    (R : ℝ) {a : ℝ} (ha : 0 < a) (A : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ k b,
      (∀ p : Place K, p ∉ S → ∀ j l, p.abv (basisMat b j l) ≤ 1) →
      (∀ u l, (loc i B u).mag ⌈t⌉₊ (b l) ≤ exp (R * ⌈t⌉₊)) →
      (∀ u l, l ≠ k → (loc i B u).mag ⌈t⌉₊ (b l) ≤ 1) →
      NoBand (a * t) (A * t) (normal i B v b k) := by
  obtain ⟨star, hstar⟩ := hv.choose_star
  obtain ⟨C, hC₀, hC⟩ := coarse i B R
  obtain ⟨C', hC'⟩ := inv_bound S n hC₀
  obtain ⟨A', hA', hA'C, hA'C', hA'A⟩ :
      ∃ A', 0 < A' ∧ C ≤ A' ∧ C' ≤ A' ∧ A ≤ A' :=
    ⟨max 1 (max C (max C' A)), by positivity,
      le_max_of_le_right (le_max_left ..),
      le_max_of_le_right (le_max_of_le_right (le_max_left ..)),
      le_max_of_le_right (le_max_of_le_right (le_max_right ..))⟩
  let D (k y z : n) (h : y ≠ z) : KeyData i c S := {
    toBetti := B
    κ := κ
    κ_pos := hκ
    mean := hm
    tilt := v
    star := star
    tilt_case := hstar
    k := k
    y := y
    z := z
    yz := h
    a := a / 2
    A := A'
    a_pos := by positivity
    A_pos := hA' }
  have bad : ∀ᶠ w in atTop, ∀ k y z h X, ¬ (D k y z h).Sample w X := by
    simp only [eventually_all]
    intro k y z h
    have H := key S (D k y z h)
    simpa only [KeyData.Unbounded, not_forall, not_exists, not_and, eventually_atTop] using H
  filter_upwards [tendsto_nat_ceil_atTop.eventually bad, eventually_ge_atTop (1:ℝ)] with
    t badt ht k b hout hx hsmall y z hmax hz hlow
  have ht₀ := zero_le_one.trans ht
  by_cases he : y = z
  · rw [he]
    exact mul_le_of_le_one_left hz.le (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity)))
  have hw := Nat.le_ceil t
  have hb := ht.trans hw
  have hc u l j := max_le_iff.mp (hC _ hb u _ (hx u l) j)
  have hci := hC' _ hb _ (basisMat_unit b) hout (fun u j l ↦ (hc u l j).1)
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA'C (ht₀.trans hw))
  by_contra! hhi
  apply badt k y z he (basisMat b)
  refine {
    pos := Nat.ceil_pos.mpr (zero_lt_one.trans_le ht)
    unit := basisMat_unit b
    integral := fun h ↦ hout _ h
    small := ?_
    eval_le := ?_
    bound := fun u j l ↦ (hc u l j).1.trans hexp
    bound_inv := fun u j l ↦ (hci u j l).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA'C' (ht₀.trans hw)))
    tilt_max := hmax
    tilt_pos := hz
    tilt_lo := ?_
    tilt_hi := ?_ }
  · intro u j l hl
    change ‖B.eval i u _ j l‖ ≤ exp (-B.wt u j * _)
    rw [← obs_col, neg_mul, Real.exp_neg,
      ← one_div, le_div_iff₀' (Real.exp_pos _)]
    exact (obs_le i B u j _ _).trans (hsmall u l hl)
  · intro u j l
    change ‖B.eval i u _ j l‖ ≤ _
    rw [← obs_col]
    exact (hc u l j).2.trans hexp
  · refine (le_div_iff₀ hz).mpr ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      hz.le).trans hlow)
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul hA'A hw ht₀ hA'.le)
  · refine (div_le_iff₀ hz).mpr (hhi.le.trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hz.le))
    change _ ≤ -(a / 2) * _
    rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [ht, Nat.ceil_lt_add_one ht₀]) ha.le

variable [GeometryResults]

/-- The key obstruction at basis vectors with low line costs. -/
lemma obstruction_of_basis
    (key : Key i c) {v : S} (hv : Allowed c v)
    {κ : ℝ} (hκ : 0 < κ) (hm : ∀ u, κ * Fintype.card n ≤ ∑ j, B.wt u j)
    {δ g : ℝ} (hδ : 0 < δ) (hg : 0 ≤ g)
    {a : ℝ} (ha : 0 < a) (A : ℝ) :
    ∀ᶠ t in atTop, ∀ k (b : Basis n K (n → K)),
      (∀ l, (sys i B).ht t (b l) ≤ (if l = k then g else 0) * t - δ * t) →
      NoBand (a * t) (A * t) (normal i B v b k) := by
  obtain ⟨C, hC⟩ := GeometryResults.representative (sys i B)
  obtain ⟨L, hL₀, hL⟩ := (sys i B).ht_lip
  filter_upwards [obstruction_of_mag key hv hκ hm g ha A, eventually_add_lt_slope hδ (L+C),
    eventually_ge_atTop 0] with t ho ht ht₀ k b hb
  choose z hz harch hnon using fun l ↦ hC ⌈t⌉₊ (b l) (b.ne_zero l)
  let b' := b.unitsSMul (fun l ↦ Units.mk0 (z l) (hz l))
  have hb' l : b' l = z l • b l := by
    simp only [b', Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0]
  rw [zero_mul, zero_add] at ht
  have he : L * |(⌈t⌉₊ : ℝ) - t| ≤ L := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.le_ceil t))]
    exact mul_le_of_le_one_right hL₀ (sub_le_iff_le_add'.mpr (Nat.ceil_lt_add_one ht₀).le)
  have hbnd (u : S) (l) :
      (loc i B u).mag ⌈t⌉₊ (b' l) ≤ exp ((if l = k then g else 0) * t) := by
    rw [loc, ← TestSystem.mag_marked, hb']
    by_cases hu : u.val.IsInf
    · refine (harch l u.val hu).trans (Real.exp_le_exp.mpr ?_)
      linear_combination hL (⌈t⌉₊ : ℝ) t (b l) + he + hb l + ht.le
    · refine (hnon l u.val hu).trans (Real.one_le_exp ?_)
      exact mul_nonneg (by split <;> positivity) ht₀
  refine NoBand.normal_transfer (ho k b' ?_ ?_ ?_) ?_
  · intro p hp j l
    refine (le_supNormAt p (b' l) j).trans ?_
    rw [hb', ← (sys i B).mag_unmarked ⌈t⌉₊ hp]
    exact hnon l p (fun h ↦ hp (S.mem_of_isInf h))
  · intro u l
    have hl : (if l = k then g else 0) ≤ g := by split <;> simp [hg]
    exact (hbnd u l).trans (Real.exp_le_exp.mpr (mul_le_mul hl (Nat.le_ceil t) ht₀ hg))
  · intro u l hl
    simpa only [ite_eq_right hl, zero_mul, Real.exp_zero] using hbnd u l
  · intro l hl
    simp [hb', hl]

omit [GeometryResults] [DecidableEq n] in
lemma ordinate_card (f : ℕ → ℝ) (e : n ≃ Fin (Fintype.card n)) :
    ordinate f (Fintype.card n) = ∑ j, f (e j).val :=
  (Fin.sum_univ_eq_sum_range _ _).symm.trans (e.sum_comp _).symm

/-- One high direction criterion. If every line has cost at least
`-d t` and every line outside a hyperplane has cost at least
`(g-d) t` (both with some small loss), and the total cost budget is
exactly `g - d * dimension`, then short lines will fill that hyperplane.
Hence if `d > 0` and the means are positive, the key obstruction applies to
it, without building the realizing lines by hand. -/
lemma obstruction_centered
    (key : Key i c) {v : S} (hv : Allowed c v)
    {κ : ℝ} (hκ : 0 < κ) (hm : ∀ u, κ * Fintype.card n ≤ ∑ j, B.wt u j)
    {d g : ℝ}
    (hc : (sys i B).cost ⊤ = g - Fintype.card n * d)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hεd : Fintype.card n * ε < d)
    (hεg : Fintype.card n * ε < g)
    {a : ℝ} (ha : 0 < a) (A : ℝ) :
    ∀ᶠ t in atTop, ∀ j (b : Basis n K (n → K)),
      (∀ x, x ≠ 0 → (0 - d - ε) * t ≤ (sys i B).ht t x) →
      (∀ x, b.repr x j ≠ 0 → (g - d - ε) * t ≤ (sys i B).ht t x) →
      NoBand (a * t) (A * t) (normal i B v b j) := by
  have hg := (mul_nonneg (Nat.cast_nonneg _) hε).trans hεg.le
  obtain ⟨C, hC⟩ := GeometryResults.minsum (sys i B)
  obtain ⟨p, hpe, hpd, hpg⟩ : ∃ p, Fintype.card n * ε < p ∧ p < d ∧ p < g := by
    simpa only [lt_min_iff] using exists_between (lt_min hεd hεg)
  filter_upwards [
    obstruction_of_basis key hv hκ hm (sub_pos.mpr hpd) hg ha A,
    eventually_add_lt_slope hpe C,
    eventually_ge_atTop 0] with t ho he ht j b lo high
  let e := Fintype.equivFin n
  obtain ⟨b', hb'⟩ := GeometryResults.minimizing (sys i B) t e
  obtain ⟨k, hk⟩ : ∃ k, b.repr (b' k) j ≠ 0 := by
    by_contra! hall
    have hz : b.coord j = 0 := b'.ext hall
    have h := DFunLike.congr_fun hz (b j)
    simp at h
  let residual l := (sys i B).ht t (b' l) - ((if l = k then g else 0) - d - ε) * t
  have sum_re : ∑ l, residual l < p * t := by
    have h := (abs_le.mp (hC t ht)).2
    rw [hc, ordinate_card _ e] at h
    simp_rw [residual, show ∀ l, _ = _ from hb']
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    rw [Finset.sum_ite_eq' Finset.univ k (fun _ => g), ite_eq_left (Finset.mem_univ k)]
    linear_combination h + he
  have re l : 0 ≤ residual l := by
    unfold residual
    rw [sub_nonneg]
    split
    · next h => subst l; exact high _ hk
    · exact lo _ (b'.ne_zero l)
  have rem l : residual l < p * t :=
    lt_of_le_of_lt (Finset.single_le_sum (fun s _ ↦ re s) (Finset.mem_univ l)) sum_re
  refine NoBand.normal_transfer (ho k b' ?_) ?_
  · intro l
    have h := (rem l).le
    unfold residual at h
    linear_combination h + mul_nonneg hε ht
  · intro l hl
    by_contra hne
    have h := (rem l).trans_le (mul_le_mul_of_nonneg_right hpg.le ht)
    unfold residual at h
    rw [ite_eq_right hl] at h
    linarith only [high _ hne, h]

end OAI.NumberTheory.Transcendence.CurvePeriods.Reduction

/-! ### A local lemma for the reweighting

Assign each of `n` rows a slope from a column (by a permutation), such
that on the span of the columns with slope `≤ a`, the rows assigned
slopes `≤ a` control the whole max norm. Uniform in the matrix and row
weights; works simultaneously at all thresholds. We can forget the
arithmetic here.
-/

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Reduction
open Finset Module

variable {F L J V : Type} [Field F] [NormedField L] [Algebra F L]
  [Fintype J] [DecidableEq J] [AddCommGroup V] [Module F V]
  (b : Basis J F V) (T : J → V →ₗ[F] L)

/-- Drop a row while controlling its size, on a set of fewer columns. -/
private lemma drop_row {w : J → ℝ} (hw : ∀ j, 0 < w j)
    (r s : Finset J) (h : s.card < r.card) :
    ∃ i ∈ r, ∀ x : V,
      (∀ j, b.repr x j ≠ 0 → j ∈ s) →
      ∀ M : ℝ, 0 ≤ M → (∀ j ∈ r.erase i, w j * ‖T j x‖ ≤ M) →
      w i * ‖T i x‖ ≤ (Fintype.card J : ℝ) * M := by
  have hdep : ¬ LinearIndependent L (fun i : r ↦ fun j : s ↦ T i (b j)) := by
    intro hi
    have := hi.fintype_card_le_finrank
    rw [finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at this
    exact h.not_ge this
  obtain ⟨g, hg, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
  obtain ⟨i, hi⟩ : ∃ i : r, ∀ k : r, ‖g k‖ / w k ≤ ‖g i‖ / w i := by
    have : Nonempty (r : Type) := ⟨j⟩
    exact Finite.exists_max _
  have hp := lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hj) (hw j.val)) (hi j)
  refine ⟨i, i.property, ?_⟩
  intro x hx M hM hm
  let f : V →ₗ[F] L := ∑ k : r, g k • T k
  have hf y : f y = ∑ k : r, g k * T k y := by simp [f, smul_eq_mul]
  have hf0 : f x = 0 := by
    rw [← b.sum_repr x, map_sum]
    refine sum_eq_zero fun l _ ↦ ?_
    rw [map_smul]
    by_cases hl : b.repr x l = 0
    · rw [hl, zero_smul]
    · have e : f (b l) = 0 := by
        rw [hf]
        simpa [smul_eq_mul] using congrFun hg ⟨l, hx l hl⟩
      rw [e, smul_zero]
  rw [hf, ← add_sum_erase _ _ (mem_univ i), add_eq_zero_iff_eq_neg] at hf0
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc, div_mul_cancel₀ _ (hw i.val).ne', ← norm_mul, hf0, norm_neg,
    mul_left_comm]
  have hcard : (univ.erase i).card ≤ Fintype.card J :=
    (card_erase_le ..).trans (by rw [card_univ, Fintype.card_coe]; exact card_le_univ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (mul_nonneg hp.le hM))
  rw [← nsmul_eq_mul, ← sum_const]
  refine norm_sum_le_of_le _ ?_
  intro k hk
  have hk' : k.val ∈ r.erase i := mem_erase.mpr
    ⟨fun h' ↦ (mem_erase.mp hk).1 (Subtype.ext h'), k.property⟩
  rw [norm_mul]
  specialize hi k
  rw [div_le_iff₀ (hw _)] at hi
  exact le_trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _)) (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hm _ hk') hp.le)

private lemma row_match_aux {w : J → ℝ} (hw : ∀ j, 0 < w j) (σ : J → ℝ)
    (r s : Finset J) (h : r.card = s.card) :
    ∃ e : Equiv.Perm J, (∀ j ∈ r, e j ∈ s) ∧
      ∀ (x : V) (a : ℝ), (∀ j, b.repr x j ≠ 0 → j ∈ s ∧ σ j ≤ a) →
      ∀ M : ℝ, 0 ≤ M → (∀ j ∈ r, σ (e j) ≤ a → w j * ‖T j x‖ ≤ M) →
      ∀ j ∈ r, w j * ‖T j x‖ ≤ (Fintype.card J : ℝ) ^ s.card * M := by
  induction s using Finset.strongInductionOn generalizing r with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have := card_eq_zero.mp h
      subst r
      exact ⟨Equiv.refl _, by simp⟩
    obtain ⟨k, hk, hkmax⟩ := s.exists_max_image σ hs
    obtain ⟨i, hi, hdrop⟩ := drop_row b T hw r (s.erase k)
      (h.symm ▸ card_erase_lt_of_mem hk)
    obtain ⟨e, he, he'⟩ := ih (s.erase k) (erase_ssubset hk) (r.erase i)
      (by rw [card_erase_of_mem hi, card_erase_of_mem hk, h])
    let g := e.trans (Equiv.swap (e i) k)
    have gi : g i = k := Equiv.swap_apply_left _ _
    have ge j (hj : j ∈ r.erase i) : g j = e j :=
      Equiv.swap_apply_of_ne_of_ne (e.injective.ne (mem_erase.mp hj).1)
        (mem_erase.mp (he j hj)).1
    have hg j (hj : j ∈ r) : g j ∈ s := by
      by_cases hji : j = i
      · rwa [hji, gi]
      · have hj' := mem_erase.mpr ⟨hji, hj⟩
        rw [ge j hj']
        exact (mem_erase.mp (he j hj')).2
    refine ⟨g, hg, ?_⟩
    intro x a hx M hM hm j hj
    have hc : (1 : ℝ) ≤ Fintype.card J := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨k⟩)
    by_cases ha : σ k ≤ a
    · exact (hm j hj ((hkmax _ (hg j hj)).trans ha)).trans
        (le_mul_of_one_le_left hM (one_le_pow₀ hc))
    have hx' l (hl : b.repr x l ≠ 0) : l ∈ s.erase k ∧ σ l ≤ a :=
      let ⟨hl₁, hl₂⟩ := hx l hl
      ⟨mem_erase.mpr ⟨fun h' ↦ ha (h' ▸ hl₂), hl₁⟩, hl₂⟩
    have hb := he' x a hx' M hM fun l hl hla ↦
      hm l (mem_erase.mp hl).2 ((ge l hl) ▸ hla)
    rw [← card_erase_add_one hk, pow_succ', mul_assoc]
    by_cases hji : j = i
    · rw [hji]
      exact hdrop x (fun l hl ↦ (hx' l hl).1) _ (by positivity) hb
    · exact (hb j (mem_erase.mpr ⟨hji, hj⟩)).trans
        (le_mul_of_one_le_left (by positivity) hc)

omit [DecidableEq J] in
lemma row_match {w : J → ℝ} (hw : ∀ j, 0 < w j) (σ : J → ℝ) :
    ∃ e : Equiv.Perm J,
      ∀ (x : V) (a : ℝ), (∀ j, b.repr x j ≠ 0 → σ j ≤ a) →
      ∀ M : ℝ, 0 ≤ M → (∀ j, σ (e j) ≤ a → w j * ‖T j x‖ ≤ M) →
      ∀ j, w j * ‖T j x‖ ≤ Real.exp ((Fintype.card J : ℝ) ^ Fintype.card J) * M := by
  classical
  obtain ⟨e, -, h⟩ := row_match_aux b T hw σ univ univ rfl
  simp only [mem_univ, true_and, true_implies, card_univ] at h
  refine ⟨e, fun x a hx M hM hm j ↦ (h x a hx M hM hm j).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)) hM

end OAI.NumberTheory.Transcendence.CurvePeriods.Reduction
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Reduction_Gap
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qFinPlace_resPrime _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gaps give no intermediate rate

Given a graded basis at critical slopes with a top gap, clip that
last slope (it saves a gap in total cost). Subtract the clipped slopes
from the archimedean weights, assigning rows to columns as in `row_match`.
Any vector has a top occupied slope, and its archimedean norm was
controlled on rows whose weight is reduced by at most that (clipped)
slope. We can therefore propagate **lower** bounds on heights to
these new systems. Then `obstruction_centered` applies. This is a
version of the Davenport step not requiring lattice rounding in a
triangular basis.

Composing with complementary compounds gives the Plücker conclusion.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Reduction
open Arith Matrix Module Filter
open Real (exp log)
open Set (powersetCard)
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K}
  {n : Type} [Fintype n] [DecidableEq n] {c : Comparison K n}
  (i : RootI K)

variable (B : Betti S c)

lemma total_cost :
    (sys i B).cost ⊤ = ∑ v, v.val.weight * ∑ j, B.wt v j :=
  (B.system i).cost

lemma mass_pos (S : Marks K) : 0 < S.mass := by
  obtain ⟨w⟩ : Nonempty (NumberField.InfinitePlace K) := inferInstance
  exact Finset.sum_pos (fun v _ ↦ v.val.weight_pos)
    ⟨S.inf w, Finset.mem_univ _⟩

section
open Finset

private lemma iu_nonneg (v : S) : 0 ≤ iu v :=
  S.elim (motive := fun v ↦ 0 ≤ iu v) (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) v

private lemma iu_sum : ∑ v : S, v.val.weight * iu v = 1 := by
  rw [S.sum]
  simp [iu, Place.sum_weight_inf]

variable (τ : n → ℝ) (f : S → ℝ) (e : S → Equiv.Perm n)

private lemma mod_local (v : S) :
    ∑ j, (modified B τ f e).wt v j =
      (∑ j, B.wt v j) - (f v * Fintype.card n + iu v * ∑ j, τ j) := by
  simp only [modified]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, Equiv.sum_comp (e v),
    sum_const, card_univ, nsmul_eq_mul, mul_comm (f v)]

private lemma mod_cost {g : ℝ} (hc : (sys i B).cost ⊤ = g + ∑ j, τ j) :
    (sys i (modified B τ f e)).cost ⊤ = g - Fintype.card n * ∑ v, v.val.weight * f v := by
  rw [total_cost]
  simp_rw [mod_local, mul_sub, mul_add, ← mul_assoc]
  rw [sum_sub_distrib, ← total_cost i, hc, sum_add_distrib, ← sum_mul, ← sum_mul, iu_sum]
  ring

private lemma choose_center [Nonempty n] {g : ℝ} (hg : 0 < g)
    (hc : (sys i B).cost ⊤ = g + ∑ j, τ j) :
    ∃ (f : S → ℝ) (κ : ℝ), 0 < κ ∧
      (0 < ∑ v, v.val.weight * f v) ∧
      ∀ e v, κ * Fintype.card n ≤ ∑ j, (modified B τ f e).wt v j := by
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨κ, hκ, hκg⟩ := exists_between (div_pos hg (mul_pos hn (mass_pos S)))
  rw [lt_div_iff₀ (mul_pos hn (mass_pos S)), ← mul_assoc] at hκg
  let f (v : S) :=
    ((∑ j, B.wt v j) - iu v * ∑ j, τ j) / Fintype.card n - κ
  have hf e v : ∑ j, (modified B τ f e).wt v j = κ * Fintype.card n := by
    rw [mod_local]
    dsimp only [f]
    rw [sub_mul, div_mul_cancel₀ _ hn.ne']
    ring
  refine ⟨f, κ, hκ, ?_, fun e v ↦ (hf e v).ge⟩
  have he := mod_cost i B τ f (fun _ ↦ Equiv.refl _) hc
  rw [total_cost] at he
  simp_rw [hf] at he
  rw [← sum_mul, ← Marks.mass, mul_comm] at he
  have h := sub_pos.mpr (he ▸ hκg)
  rwa [sub_sub_cancel, mul_pos_iff_of_pos_left hn] at h

private lemma permute (t : ℝ) (ht : 0 ≤ t) (b : Basis n K (n → K)) :
    ∃ e, ∀ x : n → K, x ≠ 0 → ∀ a, (∀ j, b.repr x j ≠ 0 → τ j ≤ a) →
      (sys i B).ht t x ≤ (sys i (modified B τ f e)).ht t x +
        (S.mass * (Fintype.card n : ℝ) ^ Fintype.card n +
          ((∑ v, v.val.weight * f v) + a) * t) := by
  choose e he using fun v ↦ row_match b (obs i B v) (fun j ↦ Real.exp_pos (B.wt v j * t)) τ
  refine ⟨e, fun x hx a ha ↦ ?_⟩
  let C := (Fintype.card n : ℝ) ^ Fintype.card n
  let B' := modified B τ f e
  have heq : ∑ v : S, v.val.weight * (C + (f v + iu v * a) * t) =
      S.mass * C + ((∑ v, v.val.weight * f v) + a) * t := by
    simp_rw [mul_add, ← mul_assoc]
    rw [sum_add_distrib, ← sum_mul, ← sum_mul]
    simp_rw [mul_add, ← mul_assoc]
    rw [sum_add_distrib, ← sum_mul, iu_sum, one_mul]
    rfl
  rw [← heq]
  apply TestSystem.ht_le_of_marked hx
  intro v
  let m := (loc i B' v).mag t x
  have hm : 0 < m := loc_pos i B' v t hx
  rw [Real.exp_add, mul_assoc]
  refine loc_le (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le hm.le)) ?_
  refine he v x a ha _ (mul_nonneg (Real.exp_pos _).le hm.le) ?_
  intro j hj
  have hw : B.wt v j ≤ (f v + iu v * a) + B'.wt v j := by
    change _ ≤ _ + (B.wt v j - (f v + iu v * τ (e v j)))
    linear_combination mul_le_mul_of_nonneg_left hj (iu_nonneg v)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (obs_le i B' v j x t) (Real.exp_pos _).le)
  rw [← mul_assoc, ← Real.exp_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw ht))
    (norm_nonneg _)

end

variable {i B}

/-- A full slope budget with a unique top index is enough.
We express everything with *lower* bounds on heights of vectors
in terms of active basis coefficients. -/
lemma obstruction_graded [GeometryResults]
    (key : Key i c) {v : S} (hv : Allowed c v)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    {b : ℕ → Basis n K (n → K)}
    {σ : n → ℝ}
    (lo : ∀ δ : ℝ, 0 < δ → ∀ᶠ s in atTop, ∀ x j, (b s).repr x j ≠ 0 →
      (σ j - δ) * t s ≤ (sys i B).ht (t s) x)
    (sum : (sys i B).cost ⊤ = ∑ j, σ j)
    {k : n} (top : ∀ j ≠ k, σ j < σ k)
    {a : ℝ} (ha : 0 < a) (A : ℝ) :
    ∀ᶠ s in atTop, NoBand (a * t s) (A * t s) (normal i B v (b s) k) := by
  have : Nonempty n := ⟨k⟩
  obtain ⟨g, hg, gap⟩ : ∃ g, 0 < g ∧ ∀ j ≠ k, σ j ≤ σ k - g := by
    have h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j ≠ k, σ j ≤ σ k - r := by
      rw [eventually_all]
      intro j
      rw [eventually_all]
      intro hj
      simp_rw [le_sub_comm]
      exact (eventually_le_nhds (sub_pos.mpr (top j hj))).filter_mono nhdsWithin_le_nhds
    exact ((eventually_mem_nhdsWithin.and h).exists)
  let τ j := σ j - if j = k then g else 0
  have hc : (sys i B).cost ⊤ = g + ∑ j, τ j := by
    simp [sum, τ, Finset.sum_sub_distrib]
  have tk : τ k = σ k - g := by simp [τ]
  have tmax j : τ j ≤ τ k := by
    by_cases hj : j = k
    · rw [hj]
    · simpa [τ, hj] using gap j hj
  obtain ⟨f, κ, hκ, hd, hm⟩ := choose_center i B τ hg hc
  let d := ∑ v, v.val.weight * f v
  have hn : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨ε, hε, hεd, hεg⟩ :
      ∃ ε, 0 < ε ∧ Fintype.card n * ε < d ∧ Fintype.card n * ε < g := by
    simpa only [lt_div_iff₀' hn, lt_min_iff] using
      exists_between (div_pos (lt_min hd hg) hn)
  have obstruction := eventually_all.mpr fun e ↦ ht.eventually
    (obstruction_centered key hv hκ (hm e) (mod_cost i B τ f e hc)
      hε.le hεd hεg ha A)
  let C := S.mass * (Fintype.card n : ℝ) ^ Fintype.card n
  filter_upwards [ht.eventually (eventually_ge_atTop 0), lo _ (half_pos hε),
    ht.eventually (eventually_add_lt_slope (half_lt_self hε) C), obstruction] with
    s ht₀ hlow herr hobs
  obtain ⟨e, he⟩ := permute i B τ f (t s) ht₀ (b s)
  refine hobs e k (b s) ?_ ?_
  · intro x hx
    have hne : ((b s).repr x).support.Nonempty :=
      Finsupp.support_nonempty_iff.mpr ((map_ne_zero_iff _ (b s).repr.injective).mpr hx)
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ τ hne
    have high := he x hx (τ j) (fun l hl ↦ hmax l (Finsupp.mem_support_iff.mpr hl))
    have hjσ : τ j ≤ σ j := sub_le_self _ (by split <;> positivity)
    dsimp only [C] at herr
    linear_combination high + hlow x j (Finsupp.mem_support_iff.mp hj) + herr.le
      + mul_le_mul_of_nonneg_right hjσ ht₀
  · intro x hxk
    have hx : x ≠ 0 := by rintro rfl; simp at hxk
    have high := he x hx (τ k) (fun j _ ↦ tmax j)
    rw [tk] at high
    dsimp only [C] at herr
    linear_combination high + hlow x k hxk + herr.le

/-! ### Exterior systems -/

variable (i B)

variable (k : ℕ)

lemma wt_wedge (v : S) (I) :
    (wedge B k).wt v I = ∑ j ∈ I.val, B.wt v j := rfl

lemma test_wedge (v : S) :
    (wedge B k).test i v = (B.test i v).compound k := by
  induction v using S.elim with
  | arch v =>
    simp only [Betti.test_inf, Betti.chart, Matrix.compound_map, Comparison.mat_compound,
      wedge, Matrix.compound_mul, Matrix.compound_transpose]
  | nonarch p =>
    simp only [Betti.test_fin, Matrix.compound_map, wedge]

lemma sys_wedge :
    sys i (wedge B k) = ((B.system i).compound k).toTest := by
  apply congrArg BasisSystem.toTest
  simp only [Betti.system, BasisSystem.compound]
  congr 1
  exact funext (test_wedge i B k)

lemma eval_wedge (v : S) (b : Basis n K (n → K)) :
    (wedge B k).eval i v (basisMat (compoundBasis k b)) =
      (B.eval i v (basisMat b)).compound k := by
  rw [Betti.eval, basisMat_compoundBasis, test_wedge, ← Matrix.compound_map,
    ← Matrix.compound_mul]
  rfl

lemma obs_wedge (v : S) (b : Basis n K (n → K)) (I J : powersetCard n k) :
    obs i (wedge B k) v I (compoundBasis k b J) =
      (B.eval i v (basisMat b)).compound k I J := by
  rw [← eval_wedge]
  exact obs_col i _ v (basisMat (compoundBasis k b)) I J

variable {i B k}

omit [DecidableEq n] in
lemma Allowed.compound {v : S} (hv : Allowed c v) (k : ℕ) :
    Allowed (c.compound k) v :=
  Or.imp id (fun h ↦ by rw [h, Comparison.compound_one]) hv

lemma norm_sign {F : Type} [NormedField F] (u : ℤˣ) :
    ‖((u : ℤ) : F)‖ = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Complementary compounds. -/
lemma NoBand.jacobi {v : S} {b : Basis n K (n → K)}
    {l : ℕ} (h : l + k = Fintype.card n) {K₀ : powersetCard n k}
    {a A : ℝ} (hb : NoBand a A (normal i (wedge B k) v (compoundBasis k b) K₀)) :
    NoBand a A (fun I ↦ ‖obs i (wedge B l) v I (compoundBasis l b (powersetCard.compl h K₀))‖) := by
  have hu := (isUnit_iff_isUnit_det _).mp (B.unit_eval i v (basisMat_unit b))
  refine (hb.pullback (powersetCard.compl h).symm.surjective).scale
    (norm_nonneg (B.eval i v (basisMat b)).det) ?_
  intro I
  obtain ⟨J, rfl⟩ := (powersetCard.compl h).surjective I
  rw [Function.comp_apply, Equiv.symm_apply_apply, normal, eval_wedge,
    ← Matrix.compound_inv k hu, obs_wedge, ← Matrix.compound_inv_apply h hu, norm_mul, norm_mul]
  rw [norm_sign, one_mul]

open Finset in
private lemma separation_sum {s : n → ℝ} {d : ℝ} {I : powersetCard n k}
    (lo : ∀ j ∉ I.val, s j ≤ d) (hi : ∀ j ∈ I.val, d < s j) :
    ∀ J : powersetCard n k, J ≠ I → ∑ j ∈ J.val, s j < ∑ j ∈ I.val, s j := by
  intro J h
  obtain ⟨i, hiI, hiJ⟩ : ∃ i ∈ I.val, i ∉ J.val :=
    (powersetCard.exists_mem_notMem_iff_ne ..).mp h.symm
  have hh :
      (∑ j, if j ∈ J.val then s j - d else 0) <
        ∑ j, if j ∈ I.val then s j - d else 0 := by
    refine sum_lt_sum (fun j _ ↦ ?_) ⟨i, mem_univ _, ?_⟩
    · split_ifs with hm hm' hm'
      · exact le_rfl
      · exact sub_nonpos.mpr (lo _ hm')
      · exact sub_nonneg.mpr (hi _ hm').le
      · exact le_rfl
    · rw [ite_eq_right hiJ, ite_eq_left hiI]
      exact sub_pos.mpr (hi _ hiI)
  simpa [sum_ite_mem, sum_sub_distrib] using hh

/-! ### Evaluation along profiles -/

variable {t : ℕ → ℝ}

namespace Rate
variable {f g : ℕ → ℝ} {a b : ℝ}

lemma pos (h : Rate t f a) : ∀ᶠ s in atTop, 0 < t s :=
  h.times.eventually (eventually_gt_atTop _)

lemma lower (h : Rate t f a) (hb : b < a) : ∀ᶠ s in atTop, b * t s < f s := by
  filter_upwards [h.pos, (tendsto_order.mp h.tendsto).1 _ hb] with s hs
  exact (lt_div_iff₀ hs).mp

lemma upper (h : Rate t f a) (hb : a < b) : ∀ᶠ s in atTop, f s < b * t s := by
  filter_upwards [h.pos, (tendsto_order.mp h.tendsto).2 _ hb] with s hs
  exact (div_lt_iff₀ hs).mp

lemma mono (h : Rate t f a) (h' : Rate t g b) (hle : ∀ᶠ s in atTop, f s ≤ g s) :
    a ≤ b := by
  apply le_of_tendsto_of_tendsto h.tendsto h'.tendsto
  filter_upwards [h.pos, hle] with s hs hfg
  exact div_le_div_of_nonneg_right hfg hs.le

lemma const (ht : Tendsto t atTop atTop) (C : ℝ) : Rate t (fun _ ↦ C) 0 :=
  ⟨ht, tendsto_const_nhds.div_atTop ht⟩

lemma slope (ht : Tendsto t atTop atTop) (a : ℝ) : Rate t (fun s ↦ a * t s) a := by
  refine ⟨ht, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with s hs
  exact (mul_div_cancel_right₀ a hs.ne').symm

lemma add (h : Rate t f a) (h' : Rate t g b) : Rate t (fun s ↦ f s + g s) (a + b) :=
  ⟨h.times, by simp_rw [add_div]; exact h.tendsto.add h'.tendsto⟩

lemma add_const (h : Rate t f a) (C : ℝ) : Rate t (fun s ↦ f s + C) a := by
  simpa only [add_zero] using h.add (const h.times C)

lemma sub_const (h : Rate t f a) (C : ℝ) : Rate t (fun s ↦ f s - C) a := by
  simp_rw [sub_eq_add_neg]
  exact h.add_const _

lemma sum {J : Type} (ht : Tendsto t atTop atTop)
    {s : Finset J} {f : J → ℕ → ℝ} {a : J → ℝ} (h : ∀ j ∈ s, Rate t (f j) (a j)) :
    Rate t (fun r ↦ ∑ j ∈ s, f j r) (∑ j ∈ s, a j) := by
  refine ⟨ht, ?_⟩
  simp_rw [Finset.sum_div]
  exact tendsto_finsetSum s (fun j hj ↦ (h j hj).tendsto)

lemma bounded_error (h : Rate t f a) (C : ℝ)
    (hg : ∀ᶠ s in atTop, f s - C ≤ g s ∧ g s ≤ f s + C) :
    Rate t g a := by
  refine ⟨h.times, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (h.sub_const C).tendsto (h.add_const C).tendsto ?_ ?_⟩
  · filter_upwards [h.pos, hg] with s hs h
    exact div_le_div_of_nonneg_right h.1 hs.le
  · filter_upwards [h.pos, hg] with s hs h
    exact div_le_div_of_nonneg_right h.2 hs.le

end Rate

variable (i B t)

variable {i B t} {α : ℕ → ℝ} {F : CmpFamily K}

namespace Run

lemma nonempty [GeometryResults] (h : (sys i B).Profile t α) :
    Nonempty (Run i B t α) := by
  choose b hb using fun s ↦ GeometryResults.minimizing (sys i B) (t s) (Fintype.equivFin n)
  exact ⟨⟨h, _, b, hb⟩⟩

variable (r : Run i B t α)

lemma rate (j : n) :
    Rate t (fun s ↦ (sys i B).minimum (t s) (r.e j).val) (r.slope j) :=
  ⟨r.profile.times, r.profile.tendsto _ (r.e j).isLt⟩

lemma pl_ne (I : powersetCard n k) (s : ℕ) : r.pl I s ≠ 0 :=
  (compoundBasis k _).ne_zero I

lemma sum_pw :
    (sys i (wedge B k)).cost ⊤ = ∑ I : powersetCard n k, r.pw I := by
  simp only [pw]
  rw [sys_wedge, BasisSystem.cost_compound, sum_sum_powersetCard]
  have he := r.profile.sum
  rw [ordinate_card _ r.e] at he
  unfold slope
  rw [he]

private lemma rate_pw (I : powersetCard n k) :
    Rate t (fun s ↦ ∑ j ∈ I.val, (sys i B).minimum (t s) (r.e j).val) (r.pw I) :=
  Rate.sum r.profile.times (fun j _ ↦ r.rate j)

variable [GeometryResults]

lemma rate_pl (I : powersetCard n k) :
    Rate t (fun s ↦ (sys i (wedge B k)).ht (t s) (r.pl I s)) (r.pw I) := by
  obtain ⟨C, hC⟩ := GeometryResults.wedge (B.system i) k
  rw [sys_wedge]
  refine (r.rate_pw I).bounded_error C ?_
  filter_upwards [(r.rate_pw I).pos] with s hs
  have h := hC (t s) hs.le _ _ (r.minimizes s)
  exact ⟨h.lower I _ (by simp [pl]), h.upper I⟩

private lemma lo (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ s in atTop, ∀ x I, (compoundBasis k (r.b s)).repr x I ≠ 0 →
      (r.pw I - δ) * t s ≤ (sys i (wedge B k)).ht (t s) x := by
  obtain ⟨C, hC⟩ := GeometryResults.wedge (B.system i) k
  rw [sys_wedge]
  filter_upwards [r.profile.times.eventually (eventually_ge_atTop 0),
    eventually_all.mpr (fun I : powersetCard n k ↦
      ((r.rate_pw I).sub_const C).lower (sub_lt_self _ hδ))] with s hs hall x I hx
  exact (hall I).le.trans ((hC (t s) hs _ _ (r.minimizes s)).lower I x hx)

/-- Plücker coordinate conclusion (paper's lem:plucker). Tilt at
a finite place is included if the comparison is trivial. -/
lemma noBand (key : Keys i F) (hc : F.mem c)
    {I : powersetCard n k} (cut : r.Cut I)
    {v : S} (hv : Allowed c v)
    {a : ℝ} (ha : 0 < a) (A : ℝ) :
    ∀ᶠ s in atTop, NoBand (a * t s) (A * t s)
      (fun J ↦ ‖obs i (wedge B k) v J (r.pl I s)‖) := by
  let l := Fintype.card n - k
  have h : k + l = Fintype.card n :=
    Nat.add_sub_of_le (I.property ▸ Finset.card_le_univ I.val)
  obtain ⟨K₀, rfl⟩ := (powersetCard.compl h).surjective I
  obtain ⟨d, hlo, hhi⟩ := cut
  have top : ∀ J ≠ K₀, r.pw J < r.pw K₀ := by
    refine separation_sum (d := d) (fun j hj ↦ hlo j (powersetCard.mem_compl.mpr hj)) ?_
    exact fun j hj ↦ hhi j (fun h' ↦ powersetCard.mem_compl.mp h' hj)
  filter_upwards [obstruction_graded (key _ _ (F.compound l hc)) (hv.compound l)
    r.profile.times r.lo r.sum_pw top ha A] with s hs
  exact hs.jacobi h

end Run

/-! ### Convergence criterion -/

lemma rate_minimum [GeometryResults] (h : (sys i B).Profile t α) (hk : k ≤ Fintype.card n) :
    Rate t (fun s ↦ (sys i (wedge B k)).minimum (t s) 0) (ordinate α k) := by
  have hh : Rate t (fun s ↦ ordinate ((sys i B).minimum (t s)) k) (ordinate α k) :=
    Rate.sum h.times (fun j hj ↦
      ⟨h.times, h.tendsto j ((Finset.mem_range.mp hj).trans_le hk)⟩)
  obtain ⟨C, hC⟩ := GeometryResults.wedge_min (B.system i) k hk
  rw [sys_wedge]
  apply hh.bounded_error C
  filter_upwards [hh.pos] with s hs
  have hbound := abs_le.mp (hC (t s) hs.le)
  rw [sub_le_iff_le_add', neg_le_sub_iff_le_add, ← sub_le_iff_le_add] at hbound
  exact hbound

lemma convergence_of_cut [GeometryResults]
    (h : ∀ t α (r : Run i B t α) k (I : powersetCard n k),
      r.Cut I → ∀ u β, Rate u (fun s ↦ (sys i (wedge B k)).minimum (u s) 0) β →
        β ≤ r.pw I) :
    (sys i B).Converges := by
  by_contra hn
  obtain ⟨t, u, α, β, k, ht, hu, -, hk, hgap, hlt⟩ := GeometryResults.divergence _ hn
  obtain ⟨r⟩ := Run.nonempty ht
  let I : powersetCard n k := ⟨initialFinset r.e k, card_initialFinset r.e hk.le⟩
  have cut : r.Cut I := by
    refine ⟨α (k - 1), ?_, ?_⟩
    · intro j hj
      have hltj := mem_initialFinset.mp hj
      exact ht.mono (r.e j).isLt ((Nat.sub_le k 1).trans_lt hk) (by omega)
    · intro j hj
      have hj' := not_lt.mp (mt mem_initialFinset.mpr hj)
      exact hgap.trans_le (ht.mono hk (r.e j).isLt hj')
  exact hlt.not_ge ((h t α r k I cut u _ (rate_minimum hu hk.le)).trans_eq
    (sum_initialFinset r.e α hk.le))

end OAI.NumberTheory.Transcendence.CurvePeriods.Reduction
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Reduction_Intensity
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.radius_span _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qFinPlace_resPrime _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Controlling very small coefficients in the Plücker argument

To streamline the two-stage persistence in the paper, we first prove
a Liouville-type bound for any one row. This uses the no-tilt result
with a system assigning a weight exclusively to that row. A point
violating the bound has small ordinary height on the time scale of its
tilt; it lands in the span of the basis indices with nonpositive slopes.
The corresponding Plücker vector has no exponentially tilted entry.
Thus minors using our distinguished row would have to be
super-exponentially small, but determinant expansion then rules out
the tilt of our point too.

Applied back to the Plücker vectors in the general system, this rules out
the super-exponential regime altogether for nonzero coordinates at the
eligible places. So the gap argument proceeds without any stopping time.

We finish both assertions of `Reduction`. For trivial comparisons use the
no-tilt argument simultaneously at all places (`controls_all`), so there
is no need to input the classical algebraic Subspace Theorem. To pass to the
general case we do use an algebraic proxy. Instead of restricting to a
minimal fixed subspace as in the paper, we break archimedean rows into
their ground-field components, thus staying on the same ambient space.
We can compare *limits* of exterior minima with those for the proxy, and do not
need stabilization or an argument about escaping sets in the reduction.
All the limits are qualitative.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Reduction
open Arith Matrix Module Filter
open Real (exp log)
open Set (powersetCard)
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K}
  {n : Type} [Fintype n] [DecidableEq n] {c : Comparison K n}
  (i : RootI K)

/-! ### Exchange estimate -/

section
variable {L : Type} [NormedField L] {k : ℕ}

omit [Fintype n] [DecidableEq n]

private lemma minor_le (X : Matrix n n L) (I : powersetCard n k) (y : n) {C : ℝ}
    (hC : 0 ≤ C)
    (hm : ∀ J : powersetCard n k, y ∈ J → ‖X.compound k J I‖ ≤ C)
    (r : Fin k → n) (hy : y ∈ Set.range r) :
    ‖(X.submatrix r (enumSub I)).det‖ ≤ C := by
  by_cases hr : Function.Injective r
  · let J := powersetCard.ofFinEmb _ _ ⟨r, hr⟩
    have hJ : (J : Set n) = Set.range r := powersetCard.coe_ofFinEmb _ _ _
    have hrange (a) : ∃ b, enumSub J b = r a := by
      change r a ∈ Set.range (enumSub J)
      rw [range_enumSub, hJ]
      exact Set.mem_range_self _
    choose f hf using hrange
    let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h ↦ hr ((hf a).symm.trans ((congrArg _ h).trans (hf b))), rfl⟩)
    have hx : X.submatrix r (enumSub I) =
        (X.submatrix (enumSub J) (enumSub I)).submatrix e id := by
      ext a b
      rw [Matrix.submatrix_apply, ← hf]
      rfl
    rw [hx, Matrix.det_permute, norm_mul, norm_sign, one_mul]
    exact hm J (by rw [← hJ] at hy; exact hy)
  · obtain ⟨a, b, he, hne⟩ := Function.not_injective_iff.mp hr
    rw [det_zero_of_row_eq hne, norm_zero]
    · exact hC
    · funext j
      simp only [Matrix.submatrix_apply, he]

private lemma exchange (X : Matrix n n L) (I : powersetCard n k)
    (u : Fin k → L) (z : n → L)
    (hz : ∀ y, z y = (fun a ↦ X y (enumSub I a)) ⬝ᵥ u)
    {M : ℝ} (hzM : ∀ j, ‖z j‖ ≤ M)
    (y : n) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ J : powersetCard n k, y ∈ J → ‖X.compound k J I‖ ≤ C)
    (J : powersetCard n k) :
    ‖X.compound k J I‖ * ‖z y‖ ≤ k * (C * M) := by
  let A := X.submatrix (enumSub J) (enumSub I)
  let f a := X y (enumSub I a)
  have h : A.det * z y = (Aᵀ.cramer f) ⬝ᵥ (A *ᵥ u) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_cramer, det_transpose,
        smul_dotProduct, hz]
    rfl
  change ‖A.det‖ * _ ≤ _
  rw [← norm_mul, h, dotProduct, ← nsmul_eq_mul, ← Fin.sum_const]
  refine norm_sum_le_of_le _ (fun a _ ↦ ?_)
  rw [norm_mul, cramer_transpose_apply]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) hC
  · let r := Function.update (enumSub J : Fin k → n) a y
    have he : A.updateRow a f = X.submatrix r (enumSub I) := by
      ext b d
      simp only [updateRow_apply, submatrix_apply, r, Function.update_apply]
      split <;> rfl
    rw [he]
    exact minor_le X I y hC hm r ⟨a, Function.update_self ..⟩
  · have hh : z (enumSub J a) = (A *ᵥ u) a := hz _
    rw [← hh]
    exact hzM _

end

variable (B : Betti S c)

lemma peak_pos (v : S) {x : n → K} (hx : x ≠ 0) : 0 < peak i B v x :=
  loc_pos i B v _ hx

lemma peak_attained (v : S) {x : n → K} (hx : x ≠ 0) :
    ∃ j, ‖obs i B v j x‖ = peak i B v x := by
  have : Nonempty n := by
    by_contra! h
    exact hx (Subsingleton.elim _ _)
  obtain ⟨j, hj⟩ := Finite.exists_max (fun j ↦ ‖obs i B v j x‖)
  exact ⟨j, le_antisymm (obs_le_zeroTime ..) (loc_le_zeroTime (norm_nonneg _) hj)⟩

variable {i B}

lemma NoBand.le_peak {a A : ℝ} {v : S} {x : n → K} (hx : x ≠ 0)
    (h : NoBand a A (fun j ↦ ‖obs i B v j x‖)) (y : n)
    (hy : exp (-A) * peak i B v x ≤ ‖obs i B v y x‖) :
    exp (-a) * peak i B v x ≤ ‖obs i B v y x‖ := by
  obtain ⟨j, hj⟩ := peak_attained i B v hx
  have hh := h y j (fun l ↦ (obs_le_zeroTime ..).trans_eq hj.symm)
    ((peak_pos i B v hx).trans_eq hj.symm)
  simp only [hj] at hh
  exact hh hy

private lemma exchange_le {k : ℕ} (v : S) {x : n → K} {b : Basis n K (n → K)}
    {I : powersetCard n k} (hx : ∀ j, b.repr x j ≠ 0 → j ∈ I.val)
    (y : n) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ J : powersetCard n k, y ∈ J →
      ‖obs i (wedge B k) v J (compoundBasis k b I)‖ ≤
        C * peak i (wedge B k) v (compoundBasis k b I)) :
    ‖obs i B v y x‖ ≤ (k * C) * peak i B v x := by
  have he : x = ∑ a, b.repr x (enumSub I a) • b (enumSub I a) := by
    rw [sum_enumSub I (fun j ↦ b.repr x j • b j)]
    refine (b.sum_repr x).symm.trans (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro j _ hj
    rw [not_not.mp (mt (hx j) hj), zero_smul]
  let X := B.eval i v (basisMat b)
  let u a := algebraMap K v.val.Completion (b.repr x (enumSub I a))
  have hx' j : obs i B v j x = (fun a ↦ X j (enumSub I a)) ⬝ᵥ u := by
    conv_lhs => rw [he]
    rw [map_sum, dotProduct]
    refine Finset.sum_congr rfl (fun a _ ↦ ?_)
    rw [map_smul, Algebra.smul_def, mul_comm]
    exact congrArg (· * u a) (obs_col i B v (basisMat b) j _)
  have hp := (compoundBasis k b).ne_zero I
  obtain ⟨J, hJ⟩ := peak_attained i (wedge B k) v hp
  have hp' := peak_pos i (wedge B k) v hp
  apply le_of_mul_le_mul_left _ hp'
  simp_rw [obs_wedge] at hm hJ
  have hh := exchange X I u _ hx' (fun j ↦ obs_le_zeroTime i B v j x) y
    (mul_nonneg hC hp'.le) hm J
  unfold X at hh
  rw [hJ] at hh
  exact hh.trans_eq (by ring)

/-! ### Comparing with the unweighted height -/

lemma ht_lower {x : n → K} (hx : x ≠ 0) {t : ℝ} (f : S → ℝ)
    (h : ∀ v, exp (f v) * peak i B v x ≤ (loc i B v).mag t x) :
    (sys i B).ht 0 x + (∑ v, v.val.weight * f v) ≤ (sys i B).ht t x := by
  rw [← le_sub_iff_add_le', TestSystem.ht_sub_ht]
  refine Finset.sum_le_sum (fun v _ ↦ mul_le_mul_of_nonneg_left ?_ v.val.weight_pos.le)
  have hh := Real.log_le_log (mul_pos (Real.exp_pos _) (peak_pos i B v hx)) (h v)
  rw [Real.log_mul (Real.exp_ne_zero _) (peak_pos i B v hx).ne', Real.log_exp] at hh
  exact le_sub_iff_add_le.mpr hh

lemma ht_zero_lower (i : RootI K) (B : Betti S c) : ∃ C, ∀ x, -C ≤ (sys i B).ht 0 x := by
  obtain ⟨C, -, hC⟩ := (sys i B).ht_compare 0
  exact ⟨C, fun x ↦ ((abs_le.mp (hC x)).1).trans (sub_le_self _ (projHt_nonneg x))⟩

private lemma thin {x : n → K} (hx : x ≠ 0) {v : S} {t : ℝ} (ht : 0 ≤ t)
    (hw : ∀ u j, 0 ≤ B.wt u j)
    (hn : NoBand (1/2 * t) (2 * t) (fun j ↦ ‖obs i B v j x‖))
    (hc : (sys i B).ht t x < (sys i B).ht 0 x + v.val.weight * (1/2 * t))
    (j : n) (hj : 1 ≤ B.wt v j) :
    ‖obs i B v j x‖ ≤ exp (-(2 * t)) * peak i B v x := by
  classical
  by_contra! h
  have hv := hn.le_peak hx j h.le
  apply hc.not_ge
  let f (u : S) := if u = v then 1/2 * t else 0
  rw [show v.val.weight * (1/2 * t) = ∑ u, u.val.weight * f u by simp [f, mul_ite]]
  apply ht_lower hx
  intro u
  unfold f
  split
  · next he =>
      subst u
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans
        (obs_le i B v j x t))
      rw [← mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ (peak_pos i B v hx).le
      rw [Real.exp_le_exp]
      linear_combination mul_le_mul_of_nonneg_right hj ht
  · obtain ⟨l, hl⟩ := peak_attained i B u hx
    rw [← hl]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_nonneg (hw _ _) ht))
      (norm_nonneg _)).trans (obs_le i B u l x t)

variable {t : ℕ → ℝ} {F : CmpFamily K}

section
variable [Gauge.MinkowskiLaws.{0,0}]

private lemma Run.le_of_repr {α : ℕ → ℝ} (r : Run i B t α)
    {x : n → K} {s : ℕ} {j} (hne : (r.b s).repr x j ≠ 0) :
    (sys i B).minimum (t s) (r.e j).val ≤ (sys i B).ht (t s) x := by
  rw [TestSystem.minimum_eq]
  refine ((sys i B).discrete _).minimum_le_of_repr ((r.b s).reindex r.e)
    (fun _ ↦ (Set.mem_univ _)) ?_ (Set.mem_univ _) ?_
  · intro q
    rw [Basis.reindex_apply, r.minimizes s, Equiv.apply_symm_apply, TestSystem.minimum_eq]
  · simpa using hne

variable [GeometryResults]

private lemma no_tilt_low (key : Keys i F) (hc : F.mem c)
    (hw : ∀ u j, 0 ≤ B.wt u j)
    {v : S} (hv : Allowed c v) {y} (hy : 1 ≤ B.wt v y)
    (ht : Tendsto t atTop atTop)
    {x : ℕ → n → K} (hx : ∀ s, x s ≠ 0)
    (low : ∀ δ, 0 < δ → ∀ᶠ s in atTop, (sys i B).ht (t s) (x s) ≤ δ * t s)
    (row : ∀ s, exp (-(t s)) * peak i B v (x s) ≤ ‖obs i B v y (x s)‖) :
    False := by
  obtain ⟨φ, hφ, α, hα⟩ := GeometryResults.profile (sys i B) ht
  obtain ⟨r⟩ := Run.nonempty hα
  let s₀ := Finset.univ.filter (fun j ↦ r.slope j ≤ 0)
  let k := s₀.card
  let I : powersetCard n k := ⟨s₀, rfl⟩
  have mem j : j ∈ I.val ↔ r.slope j ≤ 0 := by simp [I, s₀]
  have cut : r.Cut I :=
    ⟨0, fun j ↦ (mem j).mp, fun j hj ↦ not_le.mp (mt (mem j).mpr hj)⟩
  have nonpos : r.pw I ≤ 0 := Finset.sum_nonpos (fun j hj ↦ (mem j).mp hj)
  have band := r.noBand key hc cut hv (show (0 : ℝ) < 1/2 by norm_num) 2
  have supp : ∀ᶠ s in atTop, ∀ j, (r.b s).repr (x (φ s)) j ≠ 0 → j ∈ I.val := by
    refine eventually_all.mpr (fun j ↦ ?_)
    by_cases hj : j ∈ I.val
    · exact Eventually.of_forall (fun _ _ ↦ hj)
    obtain ⟨δ, hδ, hδ'⟩ := exists_between (not_le.mp (mt (mem j).mpr hj))
    filter_upwards [(r.rate j).lower hδ', hφ.tendsto_atTop.eventually (low δ hδ)] with
      s h1 h2 h3
    exact False.elim (h1.not_ge ((r.le_of_repr h3).trans h2))
  obtain ⟨C, hC⟩ := ht_zero_lower i (wedge B k)
  have hup := ((r.rate_pl I).add_const C).upper (nonpos.trans_lt
    (mul_pos v.val.weight_pos (show (0 : ℝ) < 1/2 by norm_num)))
  obtain ⟨s, hsupp, hn, hc', ht₀, ht'⟩ := (supp.and (band.and (hup.and
    ((hα.times.eventually (eventually_ge_atTop 0)).and
     ((Real.tendsto_exp_atTop.comp hα.times).eventually
       (eventually_gt_atTop (k : ℝ))))))).exists
  have hk : (k : ℝ) * exp (-(2 * (t ∘ φ) s)) < exp (-((t ∘ φ) s)) := by
    refine (mul_lt_mul_of_pos_right ht' (Real.exp_pos _)).trans_eq ?_
    rw [Function.comp_apply, ← Real.exp_add]
    congr 1
    ring
  exact (mul_lt_mul_of_pos_right hk (peak_pos i B v (hx (φ s)))).not_ge
    ((row (φ s)).trans (exchange_le v hsupp y (Real.exp_pos _).le (by
      intro J hJ
      refine thin (r.pl_ne I s) ht₀ ?_ hn ?_ J ?_
      · intro u M
        rw [wt_wedge]
        exact Finset.sum_nonneg (fun j _ ↦ hw u j)
      · rw [mul_assoc] at hc'
        linear_combination hc' + (hC (r.pl I s))
      · rw [wt_wedge]
        exact hy.trans (Finset.single_le_sum (fun j _ ↦ hw v j) hJ))))
end

/-! ### Liouville estimate at allowed rows -/

section
open scoped Classical
variable {v : S}

private lemma sole_exists (i : RootI K) (B : Betti S c)
    (hv : Allowed c v) (y : n) :
    ∃ D : Betti S c, (∀ u j, D.wt u j = if u = v ∧ j = y then 1 else 0) ∧
      (∀ u j, obs i D u j = obs i B u j) := by
  refine ⟨{
    r := B.r
    unit := B.unit
    wt u j := if u = v ∧ j = y then 1 else 0
    compat := ?_ }, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  intro p w
  rcases hv with h | h
  · have hne : S.fin p ≠ v := by rintro rfl; simp at h
    intro j k hjk
    simp [hne] at hjk
  · subst c
    rw [Comparison.mat_one, transpose_one, mul_one, mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp (B.unit_r_map _ _))]
    exact RespectsWeight.one

private lemma sole_ht {y : n}
    (h : ∀ u j, B.wt u j = if u = v ∧ j = y then 1 else 0)
    {x : n → K} (hx : x ≠ 0) {t : ℝ}
    (hy : ‖obs i B v y x‖ = exp (-t) * peak i B v x) :
    (sys i B).ht t x ≤ (sys i B).ht 0 x := by
  have hloc u : (loc i B u).mag t x ≤ exp 0 * peak i B u x := by
    rw [Real.exp_zero, one_mul]
    refine loc_le (peak_pos i B u hx).le (fun j ↦ ?_)
    rw [h]
    split
    · next hh =>
        obtain ⟨rfl,rfl⟩ := hh
        rw [hy, one_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    · rw [zero_mul, Real.exp_zero, one_mul]
      exact obs_le_zeroTime ..
  simpa only [mul_zero, Finset.sum_const_zero, add_zero] using TestSystem.ht_le_of_marked
    (A := sys i B) (B := sys i B) (t := t) (u := 0) (C := fun _ ↦ 0) hx hloc

private lemma peak_eq {D : Betti S c} (h : ∀ u j, obs i D u j = obs i B u j)
    (u : S) (x : n → K) : peak i D u x = peak i B u x := by
  refine le_antisymm (loc_le_zeroTime (Tests.mag_nonneg ..) (fun j ↦ ?_))
    (loc_le_zeroTime (Tests.mag_nonneg ..) (fun j ↦ ?_))
  · rw [h]
    exact obs_le_zeroTime ..
  · rw [← h]
    exact obs_le_zeroTime ..

variable [Gauge.MinkowskiLaws.{0,0}] [GeometryResults]

/-- At an allowed place no row, if nonzero, can be smaller relative
to the other rows than exponentially in ordinary height. -/
lemma intensity (B : Betti S c) (key : Keys i F) (hc : F.mem c)
    (hv : Allowed c v) (y : n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, obs i B v y x ≠ 0 →
      exp (-(C * (projHt x + 1))) * peak i B v x ≤ ‖obs i B v y x‖ := by
  obtain ⟨D, hw, ho⟩ := sole_exists i B hv y
  simp_rw [← peak_eq ho, ← ho]
  by_contra! h
  choose x hn hl using fun s : ℕ ↦ h (s + 1) (by positivity)
  have hx s : x s ≠ 0 := by
    intro he
    exact hn s (by rw [he, _root_.map_zero])
  let t s := -log (‖obs i D v y (x s)‖ / peak i D v (x s))
  have row s : ‖obs i D v y (x s)‖ = exp (-(t s)) * peak i D v (x s) := by
    have hp := peak_pos i D v (hx s)
    unfold t
    rw [neg_neg, Real.exp_log (div_pos (norm_pos_iff.mpr (hn s)) hp),
      div_mul_cancel₀ _ hp.ne']
  have lb s : ((s : ℕ) + 1 : ℝ) * (projHt (x s) + 1) < t s := by
    have hh := hl s
    rw [row s, mul_lt_mul_iff_of_pos_right (peak_pos i D v (hx s)),
      Real.exp_lt_exp, neg_lt_neg_iff] at hh
    exact hh
  refine no_tilt_low (B := D) key hc ?_ hv (y := y) ?_ (t := t) ?_ hx ?_ (fun s ↦ (row s).ge)
  · intro u j
    rw [hw]
    split <;> positivity
  · simp [hw]
  · apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro s
    exact (le_add_of_nonneg_right zero_le_one).trans ((le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (projHt_nonneg (x s)))).trans (lb s).le)
  · obtain ⟨C, -, hC⟩ := (sys i D).ht_compare 0
    intro δ hδ
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (max 1 C / δ))] with s hs
    have hd : max 1 C ≤ δ * (s + 1 : ℝ) :=
      (div_le_iff₀' hδ).mp (hs.trans (le_add_of_nonneg_right zero_le_one))
    obtain ⟨hd₁, hdC⟩ := max_le_iff.mp hd
    refine (sole_ht hw (hx s) (row s)).trans ?_
    linear_combination (abs_le.mp (hC (x s))).2 + hdC +
      mul_le_mul_of_nonneg_right hd₁ (projHt_nonneg (x s)) +
      mul_le_mul_of_nonneg_left (lb s).le hδ.le

end

section
variable [Gauge.MinkowskiLaws.{0,0}] [GeometryResults]

lemma Run.bright {α : ℕ → ℝ} (r : Run i B t α)
    (key : Keys i F) (hc : F.mem c)
    {k : ℕ} {I : powersetCard n k} (cut : r.Cut I)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ s in atTop, ∀ v : S, Allowed c v →
      Bright i (wedge B k) (r.pl I s) v (a * t s) := by
  simp only [Bright, eventually_all]
  intro v hv y
  obtain ⟨C, hC, hI⟩ := intensity (wedge B k) key (F.compound _ hc) (hv.compound k) y
  obtain ⟨D, -, hD⟩ := (sys i (wedge B k)).ht_compare_linear
  obtain ⟨p, hp⟩ := exists_gt (r.pw I)
  filter_upwards [r.noBand key hc cut hv ha (C * (p + D + 1)),
    (r.rate_pl I).upper hp, r.profile.times.eventually (eventually_ge_atTop 1)] with
    s hn ht ht₁
  intro hy
  refine hn.le_peak (r.pl_ne I s) y (le_trans ?_ (hI _ hy))
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (peak_pos i _ _ (r.pl_ne I s)).le
  rw [neg_le_neg_iff, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  linear_combination (abs_le.mp (hD _ ht₁ (r.pl I s))).1 + ht.le + ht₁

/-! ### Finishing the case where all places are allowed -/

lemma convergence_of_controls
    (B : Betti S c) (key : Keys i F) (hc : F.mem c)
    (P : S → Prop) (hp : ∀ v, P v → Allowed c v)
    (h : ∀ k, Controls i (wedge B k) P) :
    (sys i B).Converges := by
  apply convergence_of_cut
  intro t α r k I cut u β hβ
  exact h k u β hβ t _ _ (r.rate_pl I) (r.pl_ne I) fun _ ha ↦
    (r.bright key hc cut ha).mono (fun _ hb v hv ↦ hb v (hp _ hv))

end

lemma remove_loss {a b : ℝ} (S : Marks K) (h : ∀ δ, 0 < δ → a ≤ b + S.mass * δ) :
    a ≤ b := by
  by_contra! hn
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (div_pos (sub_pos.mpr hn) (mass_pos S))
  rw [lt_div_iff₀' (mass_pos S), lt_sub_iff_add_lt'] at hδ'
  exact hδ'.not_ge (h δ hδ)

private lemma max_active (i : RootI K) (B : Betti S c) (v : S) {x : n → K} (hx : x ≠ 0) :
    ∃ j, obs i B v j x ≠ 0 ∧ ∀ l, obs i B v l x ≠ 0 → B.wt v l ≤ B.wt v j := by
  obtain ⟨j, hj⟩ := peak_attained i B v hx
  exact Set.exists_max_image {l | obs i B v l x ≠ 0} (B.wt v) (Set.toFinite _)
    ⟨j, norm_pos_iff.mp (hj.symm ▸ peak_pos i B v hx)⟩

section
variable [GeometryResults]

private lemma bright_estimate {u : ℕ → ℝ} {β : ℝ}
    (hβ : Rate u (fun s ↦ (sys i B).minimum (u s) 0) β)
    {x : n → K} (hx : x ≠ 0) {t a : ℝ} (ht : 0 ≤ t)
    (hb : ∀ v, Bright i B x v (a * t)) :
    (sys i B).ht 0 x + (β - S.mass * a) * t ≤ (sys i B).ht t x := by
  choose y hy hmax using fun v ↦ max_active i B v hx
  let d := ∑ v, v.val.weight * B.wt v (y v)
  have hβd : β ≤ d := by
    apply hβ.mono ((Rate.slope hβ.times d).add_const ((sys i B).ht 0 x))
    filter_upwards [hβ.pos] with s hs
    refine (GeometryResults.shortest _ _ hx).trans ?_
    dsimp only [d]
    rw [add_comm, Finset.sum_mul]
    simp_rw [mul_assoc]
    refine TestSystem.ht_le_of_marked hx (fun v ↦ ?_)
    have hp := peak_pos i B v hx
    refine loc_le (mul_pos (Real.exp_pos _) hp).le (fun j ↦ ?_)
    by_cases hj : obs i B v j x = 0
    · rw [hj, norm_zero, mul_zero]
      exact mul_nonneg (Real.exp_pos _).le hp.le
    · exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hmax v _ hj) hs.le))
        (obs_le_zeroTime ..) (norm_nonneg _) (Real.exp_pos _).le
  refine le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (sub_le_sub hβd le_rfl) ht)) ?_
  have he : (d - S.mass * a) * t = ∑ v, v.val.weight * (B.wt v (y v) * t + -(a * t)) := by
    simp_rw [mul_add, mul_neg, ← mul_assoc]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, sub_mul]
    rfl
  rw [he]
  refine ht_lower hx _ (fun v ↦ ?_)
  rw [Real.exp_add, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hb v _ (hy v)) (Real.exp_pos _).le).trans
    (obs_le i B v (y v) x t)

lemma controls_all (i : RootI K) (B : Betti S c) : Controls i B (fun _ ↦ True) := by
  intro u β hβ t γ x hγ hx hb
  refine remove_loss S (fun a ha ↦ ?_)
  rw [← sub_le_iff_le_add]
  obtain ⟨C, hC⟩ := ht_zero_lower i B
  apply ((Rate.slope hγ.times _).add_const (-C)).mono hγ
  filter_upwards [hγ.pos, hb a ha] with s hs hs'
  rw [add_comm]
  exact (add_le_add (hC (x s)) le_rfl).trans
    (bright_estimate hβ (hx s) hs.le (fun v ↦ hs' v True.intro))
end

lemma converge_trivial [Gauge.MinkowskiLaws.{0,0}] [GeometryResults]
    (key : ∀ (n : Type) [Fintype n] [DecidableEq n], Key i (1 : Comparison K n)) :
    BettiConverge i S (1 : Comparison K n) := by
  intro B
  have key' : Keys i (CmpFamily.trivial K) := by
    intro d _ _ cmp hc
    rw [(CmpFamily.trivial_mem cmp).mp hc]
    exact key d
  exact convergence_of_controls B key' rfl (fun _ ↦ True)
    (fun _ _ ↦ Or.inr rfl) (fun _ ↦ controls_all i _)

/-! ### Algebraic proxy -/

private lemma expand_rows {F L V : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : Tests F L V) (hT : T.Spans) :
    ∃ T' : Tests F L V, T'.Spans ∧ T'.DefinedOver ⊥ ∧ T'.Pulls T LinearMap.id ∧
      ∀ j, ∃ k, T'.wt j = T.wt k ∧ ∀ x, T.row k x = 0 → T'.row j x = 0 := by
  let b (k) := Module.finBasis F (LinearMap.range (T.row k))
  let T' : Tests F L V := {
    ι := (k : T.ι) × Fin (finrank F (LinearMap.range (T.row k)))
    row j := Algebra.linearMap F L ∘ₗ (b j.1).coord j.2 ∘ₗ (T.row j.1).rangeRestrict
    wt j := T.wt j.1 }
  have pull : T'.Pulls T LinearMap.id := by
    intro k
    have he : T.row k = ∑ r, (b k r).val • T'.row ⟨k, r⟩ := by
      ext x
      have hx := congrArg Subtype.val ((b k).sum_repr ((T.row k).rangeRestrict x)).symm
      rw [Submodule.coe_sum] at hx
      rw [LinearMap.sum_apply]
      refine hx.trans (Finset.sum_congr rfl (fun r _ ↦ ?_))
      rw [Submodule.coe_smul_of_tower, Algebra.smul_def, LinearMap.smul_apply, smul_eq_mul,
        mul_comm]
      rfl
    rw [LinearMap.comp_id, he]
    exact Submodule.sum_mem _ (fun r _ ↦
      Submodule.smul_mem _ _ (T'.row_mem_flag ⟨k, r⟩))
  refine ⟨T', ?_, ?_, pull, ?_⟩
  · refine top_unique (hT.ge.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨k, rfl⟩
    have hflag : T'.flag (T.wt k) ≤ Submodule.span L (Set.range T'.row) :=
      Tests.flag_le_iff.mpr (fun j _ ↦ Submodule.subset_span (Set.mem_range_self j))
    exact hflag (pull k)
  · rintro ⟨k, r⟩ x
    exact IntermediateField.mem_bot.mpr ⟨(b k).coord r ((T.row k).rangeRestrict x), rfl⟩
  · rintro ⟨k, r⟩
    refine ⟨k, rfl, fun x hx ↦ ?_⟩
    have h : (T.row k).rangeRestrict x = 0 := Subtype.ext hx
    change algebraMap F L ((b k).coord r ((T.row k).rangeRestrict x)) = 0
    rw [h, map_zero, map_zero]

private lemma proxy_row (i : RootI K) (B : Betti S c) (v : S) :
    ∃ (T' : Tests K v.val.Completion (n → K)) (C : ℝ), T'.Spans ∧ T'.DefinedOver ⊥ ∧
      T'.Pulls (loc i B v) LinearMap.id ∧
      ∀ (x) (r : ℝ), 0 ≤ r → (v.val.IsInf → Bright i B x v r) →
        ∀ time, T'.mag time x ≤ exp (C + r) * (loc i B v).mag time x := by
  by_cases hv : v.val.IsInf
  · obtain ⟨T', hs, hd, hp, hw⟩ := expand_rows (loc i B v) ((sys i B).spans v)
    choose c' hc using fun j ↦ ((sys i B).spans v).bound 0 (T'.row j)
    obtain ⟨C, hC⟩ := Finite.exists_le c'
    refine ⟨T', C, hs, hd, hp, fun x r _ hb t ↦ ?_⟩
    have hn : 0 ≤ exp (C + r) * (loc i B v).mag t x :=
      mul_nonneg (Real.exp_pos _).le (Tests.mag_nonneg ..)
    refine Tests.mag_le hn (fun j ↦ ?_)
    obtain ⟨k, he, hk⟩ := hw j
    by_cases hz : obs i B v k x = 0
    · rw [hk x hz, norm_zero, mul_zero]
      exact hn
    have hpx : peak i B v x ≤ exp r * ‖obs i B v k x‖ := by
      have h := hb hv k hz
      rwa [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h
    have hrow : ‖T'.row j x‖ ≤ exp (C + r) * ‖obs i B v k x‖ := by
      rw [Real.exp_add, mul_assoc]
      exact (hc j x).trans (mul_le_mul (Real.exp_le_exp.mpr (hC j)) hpx
        (Tests.mag_nonneg ..) (Real.exp_pos _).le)
    rw [he]
    refine (mul_le_mul_of_nonneg_left hrow (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (obs_le i B v k x t) (Real.exp_pos _).le
  · refine ⟨loc i B v, 0, (sys i B).spans v, ?_, Tests.Pulls.refl _, fun x r hr _ t ↦
      le_mul_of_one_le_left (Tests.mag_nonneg ..)
        (Real.one_le_exp (add_nonneg le_rfl hr))⟩
    induction v using S.elim with
    | arch _ => simp at hv
    | nonarch p =>
      refine (Tests.ofMatrix_definedOver (B.test i (S.fin p)) _).mpr (fun j k ↦ ?_)
      rw [← B.map_finiteTest_test]
      exact IntermediateField.mem_bot.mpr ⟨_, rfl⟩

lemma controls_arch [GeometryResults] (i : RootI K) (B : Betti S c)
    (proxy : AllConverge (⊥ : LocalCoeff S)) :
    Controls i B (fun v ↦ v.val.IsInf) := by
  intro u β hβ t γ x hγ hx hb
  have : Nonempty n := by
    by_contra! hn
    exact hx 0 (Subsingleton.elim _ _)
  have hn : 0 < Fintype.card n := Fintype.card_pos
  choose T C hs hd hp hw using proxy_row i B
  let A : TestSystem S n := ⟨T, hs⟩
  obtain ⟨α, hα⟩ := proxy n A hd
  have ha {z : ℕ → ℝ} (hz : Tendsto z atTop atTop) :
      Rate z (fun s ↦ A.minimum (z s) 0) (α 0) :=
    ⟨hz, (hα 0 hn).comp hz⟩
  have hβα : β ≤ α 0 := by
    obtain ⟨D, hD⟩ := (show A.Pulls (sys i B) LinearMap.id from hp).ht_le
    refine hβ.mono ((ha hβ.times).add_const D) ?_
    filter_upwards [hβ.pos] with s hu
    let e := Fintype.equivFin n
    obtain ⟨b, hb⟩ := GeometryResults.minimizing A (u s) e
    have h0 := hb (e.symm ⟨0, hn⟩)
    rw [Equiv.apply_symm_apply] at h0
    change _ = A.minimum (u s) 0 at h0
    rw [← h0]
    exact (GeometryResults.shortest _ _ (b.ne_zero _)).trans
      (hD _ hu.le _ (b.ne_zero _))
  refine hβα.trans (remove_loss S (fun δ hδ ↦ ?_))
  let D := ∑ v, v.val.weight * C v
  refine (ha hγ.times).mono ((hγ.add_const D).add (Rate.slope hγ.times _)) ?_
  filter_upwards [hγ.pos, hb δ hδ] with s ht hb
  refine (GeometryResults.shortest _ _ (hx s)).trans ?_
  have h := TestSystem.ht_le_of_marked (A := A) (B := sys i B) (t := t s) (u := t s)
    (C := fun v ↦ C v + δ * t s) (hx s)
    (fun v ↦ hw v _ _ (mul_pos hδ ht).le (hb v) _)
  simp_rw [mul_add] at h
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Marks.mass,
    ← mul_assoc, ← add_assoc] at h
  exact h

theorem assemblyStep [GeometryResults] [Gauge.MinkowskiLaws.{0,0}] : Reduction where
  trivial _ _ key _ _ _ := converge_trivial key
  general i _ _ key proxy _ _ _ _ hc B :=
    convergence_of_controls B key hc (fun v ↦ v.val.IsInf)
      (fun _ hv ↦ Or.inl hv) (fun _ ↦ controls_arch i _ proxy)

end OAI.NumberTheory.Transcendence.CurvePeriods.Reduction
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Proofs_PolynomialApproximation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial Approximation -/

section

theorem OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.assembled.{«u», «v»} :
    OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.assemblyStep.{«u», «v»}

theorem OAI.NumberTheory.Transcendence.CurvePeriods.GeometryResults.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.GeometryResults :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.GeometryResults.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.assembled.{0, 0})

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Reduction.assembled_q847_oai :
    OAI.NumberTheory.Transcendence.CurvePeriods.Reduction :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Reduction.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.GeometryResults.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.Gauge.MinkowskiLaws.assembled.{0, 0})
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.Reduction.assembled_q847_oai := @OAI.NumberTheory.Transcendence.CurvePeriods.Reduction.assembled_q847_oai
