-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiTranscendental.assembled_q847
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T01:34:44.290275+00:00
-- url     : https://prove2.me/submissions/306926d2-adf9-4f46-972a-c9454e6304ce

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
import Definitions.hex_ce.hex_65.Def_OAIQ847CP057
import Theorems.hex_d8.hex_28.Thm_OAI_NumberTheory_Transcendence_Exponential_ME_ec60404_4710_1_9617_q847
import Theorems.hex_06.hex_96.Thm_OAI_NumberTheory_Transcendence_Exponential_ME_ec60404_5613_1_3709_q847

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_AlgHeight_Degree
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree for families of algebraic numbers

The tuples need not be finite so long as their range is, allowing for example
families of all coefficients of sparse polynomials.

In applications over subfields of ℂ one may find
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom`
helps align `Algebra ℚ` instances.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

variable {ι κ : Type*}

open IntermediateField

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
  {x : ι → K} {y : κ → K}

lemma jointField_const [Nonempty ι] (x : K) :
    jointField (fun _ : ι ↦ x) = ℚ⟮x⟯ := by
  rw [jointField, Set.range_const]

lemma jointDegree_const_of_isAlgebraic [Nonempty ι] {x : K} (hx : IsAlgebraic ℚ x) :
    jointDegree (fun _ : ι ↦ x) = (minpoly ℚ x).natDegree := by
  rw [jointDegree_eq, jointField_const, adjoin.finrank hx.isIntegral]

variable [Algebra.IsAlgebraic ℚ K]

lemma jointDegree_const [Nonempty ι] (x : K) :
    jointDegree (fun _ : ι ↦ x) = (minpoly ℚ x).natDegree :=
  jointDegree_const_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic x)

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

end Place

end OAI.NumberTheory.Transcendence.Arith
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
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Budget
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fin_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.inf_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qFinPlace_resPrime _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.supNormAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height budgets and denominators in number fields

* `Place.logHeight_eq`: rewrite Mathlib's logarithmic height per degree as
  a sum with the absolute weights.
* `Place.exists_denominator'`: simultaneous archimedean and denominator
  bounds for a tuple.
-/

section
noncomputable section


open NumberField Function Filter
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

lemma dvd_finprod {M : Type*} [CommMonoid M] {f : ι → M}
    (hf : HasFiniteMulSupport f) (i : ι) : f i ∣ ∏ᶠ j, f j := by
  by_cases hi : f i = 1
  · rw [hi]; exact one_dvd _
  rw [finprod_eq_prod f hf]
  exact Finset.dvd_prod_of_mem f (hf.mem_toFinset.mpr hi)

namespace FinPlace

variable (w : FinPlace K)

lemma exists_nat_pow {x : K} (hx : 1 ≤ w.abv x) : ∃ n : ℕ, w.abv x = w.step ^ n := by
  have hx0 : x ≠ 0 := w.abv.pos_iff.mp (zero_lt_one.trans_le hx)
  rw [w.abv_eq_step hx0] at hx ⊢
  have hn := (one_le_zpow_iff_right₀ w.one_lt_step).mp hx
  exact ⟨_, by rw [← zpow_natCast, Int.toNat_of_nonneg hn]⟩

lemma exists_nat_denom {r : ℝ} (hr : 1 ≤ r) (hx : ∃ x, w.abv x = r) :
    ∃ d : ℕ, (d:ℝ) = r ^ w.deg ∧ w.abv d * r ≤ 1 := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨n, hn⟩ := w.exists_nat_pow hr
  have hd : w.abv x ^ w.deg = ((w.resPrime.val : ℝ) ^ w.f) ^ n := by
    rw [hn, ←pow_mul, Nat.mul_comm, pow_mul, step_pow_deg, absNorm_eq, Nat.cast_pow]
  refine ⟨(w.resPrime.val ^ w.f) ^ n, by rw [hd, Nat.cast_pow, Nat.cast_pow], ?_⟩
  rw [Nat.cast_pow, Nat.cast_pow, map_pow, map_pow, abv_resPrime,
    inv_pow, inv_pow, ← hd]
  rw [inv_mul_le_iff₀ (pow_pos (zero_lt_one.trans_le hr) _), mul_one]
  exact le_self_pow₀ hr w.deg_pos.ne'

lemma exists_nat_denom_all {R : FinPlace K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ w, 1 ≤ R w)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R w) :
    ∃ D : ℕ, 0 < D ∧ (D:ℝ) = ∏ᶠ w, R w ^ w.deg ∧
      ∀ w : FinPlace K, w.abv D * R w ≤ 1 := by
  choose d hd hd' using fun w => exists_nat_denom w (hR w) (hx w)
  have hdF : HasFiniteMulSupport d := by
    refine hf.subset ?_
    intro w hw (he : R w = 1)
    exact hw (by simpa [he] using hd w)
  have e : ((∏ᶠ w, d w):ℕ) = (∏ᶠ w, R w ^ w.deg : ℝ) := by
    rw [Nat.cast_finprod']
    exact finprod_congr hd
  refine ⟨_, ?_, e, fun w => ?_⟩
  · have h : 1 ≤ ∏ᶠ w, R w ^ w.deg :=
      one_le_finprod (fun w => one_le_pow₀ (hR w))
    exact_mod_cast e.symm ▸ zero_lt_one.trans_le h
  · obtain ⟨n, hn⟩ := dvd_finprod hdF w
    rw [hn, Nat.cast_mul, map_mul, mul_right_comm]
    exact (mul_le_of_le_one_left (w.abv.nonneg _) (hd' w)).trans
      (w.isNonarchimedean.apply_natCast_le_one)

end FinPlace

namespace Place

lemma exists_nat_denom {R : Place K → ℝ}
    (hf : HasFiniteMulSupport R) (hR : ∀ v, 1 ≤ R v)
    (hx : ∀ w : FinPlace K, ∃ x, w.abv x = R (fin w)) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * R (inf z) ≤ ∏ᶠ v, R v ^ v.deg) ∧
      ∀ w : FinPlace K, w.abv D * R (fin w) ≤ 1 := by
  obtain ⟨D,hD,e,h⟩ := FinPlace.exists_nat_denom_all
    (hf.comp_of_injective fin_injective) (fun w => hR (fin w)) hx
  refine ⟨D, hD, fun z => ?_, h⟩
  have hfp : HasFiniteMulSupport fun v => R v ^ v.deg :=
    hf.subset fun v hv (he : R v = 1) => hv (by simp [he])
  change _ = ∏ᶠ w, R (fin w) ^ (fin w).deg at e
  rw [finprod_split hfp, ← e, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z)]
  exact (le_self_pow₀ (hR _) (inf z).deg_pos.ne').trans
    (le_mul_of_one_le_right ((one_le_pow₀ (hR _)).trans' zero_le_one)
      (Finset.one_le_prod fun _ _ => one_le_pow₀ (hR _)))

variable (v : Place K) {x : ι → K}

lemma log_abvMax_le_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    Real.log (v.abvMax x) ≤ Height.logHeight x := by
  rw [logHeight_eq_finsum hx]
  have h' (w : Place K) := Real.log_nonneg (h w)
  refine le_trans ?_ (single_le_finsum v
    ((hasFiniteSupport_log_abvMax hx).mul_right fun w => (w.deg : ℝ))
    (fun w => mul_nonneg (by positivity) (h' w)))
  exact le_mul_of_one_le_left (h' v) (by exact_mod_cast v.deg_pos)

lemma abvMax_le_exp_logHeight (hx : (Set.range x).Finite)
    (h : ∀ w : Place K, 1 ≤ w.abvMax x) :
    v.abvMax x ≤ Real.exp (Height.logHeight x) :=
  (Real.log_le_iff_le_exp (zero_lt_one.trans_le (h v))).mp
    (v.log_abvMax_le_logHeight hx h)

lemma exp_logHeight_eq (hx : (Set.range x).Finite) (hx0 : x ≠ 0) :
    Real.exp (Height.logHeight x) = ∏ᶠ v : Place K, v.abvMax x ^ v.deg := by
  rw [Height.logHeight, mulHeight_eq hx hx0, Real.exp_log]
  rw [finprod_eq_prod _ (hasFiniteMulSupport_abvMax_pow hx hx0)]
  exact Finset.prod_pos fun v _ => pow_pos (v.abvMax_pos hx hx0) _

lemma exists_denominator' [Nonempty ι] (hx : (Set.range x).Finite)
    (h : ∀ v : Place K, 1 ≤ v.abvMax x) :
    ∃ D : ℕ, 0 < D ∧
      (∀ z : InfinitePlace K, D * (inf z).abvMax x ≤ Real.exp (Height.logHeight x)) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply not_le_of_gt (zero_lt_one (α := ℝ))
    simpa using h (inf (Classical.ofNonempty : InfinitePlace K))
  obtain ⟨D,hD,h₁,h₂⟩ := exists_nat_denom (hasFiniteMulSupport_abvMax hx hx0) h (by
    intro w
    obtain ⟨i,hi⟩ := (fin w).exists_eq_abvMax hx
    exact ⟨_,hi⟩)
  rw [exp_logHeight_eq hx hx0]
  refine ⟨D, hD, h₁, fun i => ?_⟩
  rw [FinPlace.isIntegral_iff]
  intro w
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left ((fin w).le_abvMax hx i) (w.abv.nonneg _)).trans (h₂ w)

omit [Field K] [NumberField K] in
lemma finite_range_elim (hx : (Set.range x).Finite) (a : K) :
    (Set.range fun o => Option.elim o a x).Finite := by
  apply (hx.insert a).subset
  rintro _ ⟨(_|i),rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i,rfl⟩

lemma one_le_abvMax_elim (hx : (Set.range x).Finite) :
    1 ≤ v.abvMax fun o => Option.elim o 1 x := by
  simpa using v.le_abvMax (finite_range_elim hx 1) none

lemma abv_le_exp_logHeight (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) :=
  (v.le_abvMax (finite_range_elim hx 1) (some i)).trans
    (v.abvMax_le_exp_logHeight (finite_range_elim hx 1) (fun w => w.one_le_abvMax_elim hx))

lemma exists_denominator (x : ι → K) (hx : (Set.range x).Finite) :
    ∃ D : ℕ, 0 < D ∧
      (D:ℝ) ≤ Real.exp (Height.logHeight fun o => Option.elim o 1 x) ∧
      ∀ i, IsIntegral ℤ ((D:K) * x i) := by
  obtain ⟨D,hD,h₁,h₂⟩ := exists_denominator' (finite_range_elim hx 1)
    (fun v => v.one_le_abvMax_elim hx)
  refine ⟨D, hD, ?_, fun i => h₂ (some i)⟩
  exact (le_mul_of_one_le_right (Nat.cast_nonneg D) (one_le_abvMax_elim _ hx)).trans
    (h₁ Classical.ofNonempty)

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_AlgHeight_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of algebraic numbers

* `{projectiveHeight,affineHeight,height}_map`: invariance under embeddings.
* `{projectiveHeight,affineHeight,height}_eq`: computation in any number field via
  Mathlib.
* `Emb.mean_logs`, `Emb.mean_logsAff`: mean local logs.
* `Emb.{projectiveHeight,affineHeight}_le`: height upper bounds via light
  majorants.
* `exists_nat_denom`, `Emb.abv_le`: denominator and (any-place) norm upper
  bounds.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real
variable {ι K L : Type*} [Field K] [Field L]

section

variable [CharZero K] {x : ι → K}

variable [CharZero L] {F : Type*} [FunLike F K L] [RingHomClass F K L]

lemma affineHeight_map (f : F) (x : ι → K) :
    affineHeight (fun i ↦ f (x i)) = affineHeight x := by
  unfold affineHeight
  rw [← projectiveHeight_map f]
  refine congrArg projectiveHeight (funext ?_)
  rintro (_ | i)
  · exact (map_one f).symm
  · rfl

end

section

variable [NumberField K] {x : ι → K}

lemma projectiveHeight_eq (hx : (Set.range x).Finite) :
    projectiveHeight x = Height.logHeight x / Module.finrank ℚ K := by
  have := numberField_jointField hx
  rw [projectiveHeight_joint hx]
  exact (Place.normalized_logHeight_comp (algebraMap (jointField x) K)
    (finiteRange_jointRep hx)).symm

lemma affineHeight_eq (hx : (Set.range x).Finite) :
    affineHeight x =
      Height.logHeight (fun o ↦ Option.elim o 1 x) / Module.finrank ℚ K :=
  projectiveHeight_eq (finiteRange_option hx 1)

end

/-! ## Mean logs -/

variable [CharZero K]

lemma height_nonneg (x : K) : 0 ≤ height x := affineHeight_nonneg _

/-! ## Local bounds and denominators -/

variable [Algebra.IsAlgebraic ℚ K] {x : ι → K}

private lemma rel_affineHeight (hx : (Set.range x).Finite) [NumberField (jointField x)] :
    jointDegree x * affineHeight x =
      Height.logHeight (fun o ↦ Option.elim o 1 (jointRep x)) := by
  have ha : affineHeight x = affineHeight (jointRep x) :=
    affineHeight_map (algebraMap (jointField x) K) (jointRep x)
  rw [ha, affineHeight_eq (finiteRange_jointRep hx), jointDegree_eq]
  exact mul_div_cancel₀ _ (by exact_mod_cast (jointDegree_pos hx).ne')

lemma Emb.abv_le_affineHeight (v : Emb K) (hx : (Set.range x).Finite) (i : ι) :
    v.abv (x i) ≤ exp (jointDegree x * affineHeight x) := by
  have := numberField_jointField hx
  rw [rel_affineHeight hx]
  have h := (v.comap (algebraMap (jointField x) K)).place.abv_le_exp_logHeight
    (finiteRange_jointRep hx) i
  rw [Emb.place_abv] at h
  exact h

lemma Emb.abv_le (v : Emb K) (a : K) :
    v.abv a ≤ exp ((minpoly ℚ a).natDegree * height a) := by
  rw [← jointDegree_const (ι := Unit)]
  exact v.abv_le_affineHeight Set.finite_range_const ()

lemma norm_map_le (f : K →+* ℂ) (a : K) :
    ‖f a‖ ≤ exp ((minpoly ℚ a).natDegree * height a) :=
  Emb.abv_le ⟨none, f⟩ a

lemma exists_nat_denom (hx : (Set.range x).Finite) :
    ∃ d : ℕ, 0 < d ∧ d ≤ exp (jointDegree x * affineHeight x) ∧
      ∀ i, IsIntegral ℤ ((d : K) * x i) := by
  have := numberField_jointField hx
  rw [rel_affineHeight hx]
  obtain ⟨d, hd, hd', hd''⟩ := Place.exists_denominator (jointRep x) (finiteRange_jointRep hx)
  refine ⟨d, hd, hd', fun i ↦ ?_⟩
  have h := (hd'' i).map (algebraMap (jointField x) K).toIntAlgHom
  rw [map_mul, map_natCast] at h
  exact h

lemma exists_nat_denom_single (a : K) :
    ∃ d : ℕ, 0 < d ∧ d ≤ exp ((minpoly ℚ a).natDegree * height a) ∧
      IsIntegral ℤ ((d : K) * a) := by
  obtain ⟨d, hd, hd', hd''⟩ := exists_nat_denom (Set.finite_range (fun _ : Unit ↦ a))
  rw [jointDegree_const] at hd'
  exact ⟨d, hd, hd', hd'' ()⟩

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Scl_Pack
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Farkas certificates by Kronecker packing

We want to derive a real linear inequality from a finite family of
inequalities (or equalities), by linear combination. Write everything
as nonnegativity (or positivity) conditions on linear expressions.
It remains to show that some *linear expression* evaluates to zero.
We'll do this by Kronecker packing: substitute powers of a sufficiently
large natural number and compute.

* `Slots`: an environment of real variables, annotated by the
  corresponding powers of the base.
* `Word e x k`: in environment e there's a not-too-big linear form
  evaluating to x, whose Kronecker encoding is congruent to k
  modulo the *next* power ("cap"). Think of k as produced by a
  signed evaluation with a positive bias — each occurrence of a
  variable or its negation contributes at least cap. Thus k also
  bounds coefficient sizes.
* `Pass e k s`: a valid nonnegativity assertion (strict if s) about a word
  of score k.
* Certificate theorems in `Pack`, building from slots to words to
  nonnegativity to conclusion. Numeric index is a **single** natural,
  usually computed by an addition. Score expressions are built symbolically and only reduced
  at the final check.
* Meta API: `Farkas.emit`.

Proof heart of this module: `digits`, that coefficients less than
the base in absolute value can't give a zero below the next power
without all vanishing (hence evaluation at the variables is zero too).
Applied for decoding as follows. Our word vouches that score k
is congruent to the Kronecker encoding z modulo the next power c,
and that each coefficient has modulus ≤ k / c. If the score is a
multiple of c less than c times the base, then z is also a multiple
of c; by `digits`, the latter forces zero, as desired.

At the meta level we expect to hit these decoding conditions because:
the score is computed on syntax (distribute signs through, turn each
signed variable of weight d into 2*c ± d, and apply nonnegative scalings
and addition). Thus if there's exact linear cancellation, we expect
score exactly 2*c times the "mass" (total absolute weight of all
occurrences, before any cancellation); set base larger than twice the mass.

Part of the `scl` tactic; may also be useful independently.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

namespace Pack
open RealTerm

variable {b c : Nat}

private theorem reps_zero (s : Slots b c) (m : Nat) : Reps s m 0 0 := by
  induction s with
  | nil => simp [Reps]
  | cons d y t ih => rw [Reps]; exact ⟨0, by simp, by simpa⟩

private theorem reps_add (s : Slots b c) (m n : Nat) (x x' : ℝ) (z z' : ℤ)
    (h : Reps s m x z) (k : Reps s n x' z') :
    Reps s (m + n) (x + x') (z + z') := by
  induction s generalizing x x' z z' with
  | nil =>
    simp only [Reps] at *
    simp [h.1, h.2, k.1, k.2]
  | cons d y t ih =>
    rw [Reps] at h k ⊢
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨a', ha', k⟩ := k
    refine ⟨a + a', ?_, ?_⟩
    · rw [Nat.cast_add]
      exact (abs_add_le ..).trans (add_le_add ha ha')
    · rw [Int.cast_add, add_mul, add_mul, add_sub_add_comm, add_sub_add_comm z]
      exact ih _ _ _ _ h k

private theorem digits (s : Slots b c) (m : Nat) (hm : m ≤ b) (x : ℝ) (z : ℤ)
    (h : Reps s m x z) :
    |z| < c ∧ (z = 0 → x = 0) := by
  induction s generalizing x z with
  | nil =>
    rw [Reps] at h
    simp [h.1, h.2]
  | cons d y t ih =>
    rw [Reps] at h
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨hsmall, hzero⟩ := ih _ _ h
    constructor
    · calc |z|
        _ ≤ |z - a * d| + |a * d| := by simpa using abs_add_le (z - a * d) (a * d)
        _ < d + (b : ℤ) * d := by
          refine add_lt_add_of_lt_of_le hsmall ?_
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg d)]
          exact mul_le_mul_of_nonneg_right (ha.trans (by exact_mod_cast hm)) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
        _ = _ := by
          change _ = ((b.succ * d : Nat) : ℤ)
          simp [add_mul, add_comm]
    · intro hz
      rw [hz, zero_sub, abs_neg, abs_mul, abs_of_nonneg (Int.natCast_nonneg d)] at hsmall
      have : a = 0 := by
        by_contra h
        exact hsmall.not_ge (le_mul_of_one_le_left (by simp) (by have := abs_pos.mpr h; omega))
      simpa [hz, this] using hzero

private theorem decode (e : Env) (x : ℝ) (k : Nat) (h : Word e x k)
    (hk : check e.b e.cap k = true) : x = 0 := by
  obtain ⟨m, z, r, d, hm⟩ := h
  unfold check at hk
  rw [Bool.and_eq_true] at hk
  have hk' : k < e.b.succ * e.cap := Nat.le_of_ble_eq_true hk.1
  have hdiv : e.cap ∣ k := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hk.2)
  obtain ⟨hz, h⟩ := digits e.slots m
    (Nat.lt_succ_iff.mp (lt_of_mul_lt_mul_right' (hm.trans_lt hk'))) x z r
  have dz : (e.cap : ℤ) ∣ z := by
    simpa using dvd_sub (show (e.cap : ℤ) ∣ (k : ℤ) by exact_mod_cast hdiv) d
  apply h
  by_contra h
  exact hz.not_ge (Int.le_of_dvd (abs_pos.mpr h)
    (by rcases abs_choice z with e|e <;> simpa [e]))

theorem full (b c : Nat) (s : Slots b c) : Suffix s s :=
  ⟨le_rfl, fun _ _ _ => id⟩

private theorem smaller (b d : Nat) : d ≤ up b d :=
  Nat.le_mul_of_pos_left d (Nat.succ_pos b)

section
variable (b c : Nat) (s : Slots b c) (d : Nat) (x : ℝ) (t : Slots b d)
variable (h : Suffix s (.cons d x t))
include h

theorem tail : Suffix s t :=
  ⟨(smaller b d).trans h.1, fun m y z r => h.2 m y z (by
    rw [Reps]; exact ⟨0, by simp, by simpa⟩)⟩

theorem atomP : Word ⟨b, c, s⟩ x (pos c d) := by
  refine ⟨1, d, h.2 1 x d ?_, ?_, ?_⟩
  · rw [Reps]; exact ⟨1, by simp, by simp [reps_zero]⟩
  · change (c : ℤ) ∣ ((c + c + d : Nat) : ℤ) - d
    rw [Nat.cast_add, add_sub_cancel_right, Nat.cast_add]
    exact dvd_add dvd_rfl dvd_rfl
  · change 1 * c ≤ c + c + d; omega

theorem atomM : Word ⟨b, c, s⟩ (RealTerm.neg x) (neg c d) := by
  have := (smaller b d).trans h.1
  refine ⟨1, -d, h.2 1 (-x) (-d) ?_, ?_, ?_⟩
  · rw [Reps]; exact ⟨-1, by simp, by simp [reps_zero]⟩
  · change (c : ℤ) ∣ ((c + c - d : Nat) : ℤ) - -d
    rw [Nat.cast_sub (by omega), sub_neg_eq_add, sub_add_cancel, Nat.cast_add]
    exact dvd_add dvd_rfl dvd_rfl
  · change 1 * c ≤ c + c - d; omega

end

section
variable (e : Env)

theorem zeroP : Word e RealTerm.zero 0 :=
  ⟨0, 0, reps_zero _ _, by simp, by simp⟩

theorem zeroM : Word e (RealTerm.neg RealTerm.zero) 0 := by
  rw [RealTerm.neg, RealTerm.zero, neg_zero]; exact zeroP e

theorem negM (x : ℝ) (k : Nat) (h : Word e x k) :
    Word e (RealTerm.neg (RealTerm.neg x)) k := by simpa

theorem addP (x y : ℝ) (k l : Nat) (h : Word e x k) (g : Word e y l) :
    Word e (add x y) (Nat.add k l) := by
  obtain ⟨m, z, r, d, b⟩ := h
  obtain ⟨n, z', r', d', b'⟩ := g
  refine ⟨m + n, z + z', reps_add _ _ _ _ _ _ _ r r', ?_, ?_⟩
  · change _ ∣ ((k + l : Nat) : ℤ) - _
    rw [Nat.cast_add, add_sub_add_comm]
    exact dvd_add d d'
  · rw [add_mul]
    exact Nat.add_le_add b b'

theorem addM (x y : ℝ) (k l : Nat) (h : Word e (RealTerm.neg x) k) (g : Word e (RealTerm.neg y) l) :
    Word e (RealTerm.neg (add x y)) (Nat.add k l) := by
  rw [RealTerm.neg, add, neg_add]
  exact addP e _ _ k l h g

theorem scaleP (x : ℝ) (k n : Nat) (h : Word e x k) :
    Word e (scale n x) (Nat.mul n k) := by
  change Word e (n * x) (n * k)
  induction n with
  | zero => simpa using zeroP e
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Nat.succ_mul]
    exact addP e _ _ _ _ ih h

theorem scaleM (x : ℝ) (k n : Nat) (h : Word e (RealTerm.neg x) k) :
    Word e (RealTerm.neg (scale n x)) (Nat.mul n k) := by
  simpa using scaleP e (-x) k n h

section
variable (x y : ℝ) (k l : Nat) (h : Word e (RealTerm.neg x) k) (g : Word e y l)
include h g

theorem ofLE (p : x ≤ y) : Pass e (Nat.add k l) false :=
  ⟨-x + y, addP e _ _ _ _ h g, by change 0 ≤ -x + y; simpa using add_le_add_right p (-x)⟩

theorem ofLT (p : x < y) : Pass e (Nat.add k l) true :=
  ⟨-x + y, addP e _ _ _ _ h g, by change 0 < -x + y; simpa using add_lt_add_right p (-x)⟩

theorem ofEq (p : x = y) : Pass e (Nat.add k l) false :=
  ofLE e x y k l h g p.le

theorem ofEqRev (p : y = x) : Pass e (Nat.add k l) false :=
  ofLE e x y k l h g p.ge

end

theorem sum (k l : Nat) (s t : Bool) (h : Pass e k s) (g : Pass e l t) :
    Pass e (Nat.add k l) (s || t) := by
  obtain ⟨x, r, p⟩ := h
  obtain ⟨y, r', p'⟩ := g
  refine ⟨x + y, addP e _ _ _ _ r r', ?_⟩
  cases s <;> cases t
  · exact add_nonneg p p'
  · exact add_pos_of_nonneg_of_pos p p'
  · exact add_pos_of_pos_of_nonneg p p'
  · exact add_pos p p'

theorem mul (k : Nat) (s : Bool) (n : Nat) (h : Pass e k s) :
    Pass e (Nat.mul n.succ k) s := by
  obtain ⟨x, r, p⟩ := h
  refine ⟨_, scaleP e x k n.succ r, ?_⟩
  have pos : (0:ℝ) < n.succ := Nat.cast_pos.mpr n.succ_pos
  cases s
  · exact mul_nonneg pos.le p
  · exact mul_pos pos p

end

section
variable (b c : Nat) (slots : Slots b c)

theorem finish (k : Nat) (h : Pass ⟨b, c, slots⟩ k true)
    (d : check b c k = true) : False := by
  obtain ⟨x, r, p⟩ := h
  exact (show 0 < x from p).ne' (decode _ x k r d)

variable (k : Nat) (x y : ℝ) (kx ky : Nat)
variable (hx : Word ⟨b, c, slots⟩ x kx) (hy : Word ⟨b, c, slots⟩ (RealTerm.neg y) ky)
variable (n : Nat) (d : check b c (Nat.add k (Nat.mul n.succ (Nat.add ky kx))) = true)
include hx hy d

theorem concludeLE (s : Bool) (h : Pass ⟨b, c, slots⟩ k s) : x ≤ y := by
  by_contra! p
  cases s <;> exact finish b c slots _
    (sum _ _ _ _ true h (mul _ _ true n (ofLT _ _ _ _ _ hy hx p))) d

theorem concludeLT (h : Pass ⟨b, c, slots⟩ k true) : x < y := by
  by_contra! p
  exact finish b c slots _
    (sum _ _ _ true false h (mul _ _ false n (ofLE _ _ _ _ _ hy hx p))) d

end

end Pack

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

private theorem den_ge (b : Bool) : 69 / 100 < den b := by
  cases b
  · norm_num [den]
  · simpa [den] using lt_trans (by norm_num) Real.log_two_gt_d9

private theorem den_pos (b : Bool) : 0 < den b := lt_trans (by norm_num) (den_ge b)

theorem L_neg (b : Bool) (x : ℝ) : L b (-x) = L b x := by rw [L_eq, L_eq, Real.log_neg_eq_log]

private theorem L_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    L b (x * y) = L b x + L b y := by simp [L_eq, Real.log_mul hx hy, add_div]

private theorem L_le (hx : 0 < x) (h : x ≤ y) : L b x ≤ L b y := by
  rw [L_eq, L_eq]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx h) (den_pos b).le

private theorem L_lt (hx : 0 < x) (h : x < y) : L b x < L b y := by
  rw [L_eq, L_eq]
  exact (div_lt_div_iff_of_pos_right (den_pos b)).mpr (Real.log_lt_log hx h)

private theorem swell_pos (n : Nat) (x : ℝ) : 0 < swell n x ↔ 0 < x := by
  unfold swell; cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true]; try rfl
  · exact mul_pos_iff_of_pos_left (by positivity)

private theorem L_swell (b neg : Bool) (n : Nat) (x : ℝ) (hx : 0 < sgn neg x) :
    L b (swell n (sgn neg x)) = amount b n x := by
  have e : L b (sgn neg x) = L b x := by cases neg <;> simp [sgn, L_neg]
  unfold amount swell
  cases n.beq 0 <;> simp only [Bool.cond_false, Bool.cond_true] <;> try rfl
  · rw [L_mul (by positivity) hx.ne', e]
    push_cast
    simp [L_eq, Real.log_pow, mul_div_assoc, add_comm]

  · exact e
theorem compareLe (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) ≤ swell n (sgn sy y)) :
    amount b m x ≤ amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans_le h))]
  exact L_le h0 h

theorem compareLt (b sx sy : Bool) (m n : Nat) (x y : ℝ)
    (hx : 0 < sgn sx x) (h : swell m (sgn sx x) < swell n (sgn sy y)) :
    amount b m x < amount b n y := by
  have h0 := (swell_pos m _).mpr hx
  rw [← L_swell _ _ _ _ hx, ← L_swell _ _ _ _ ((swell_pos _ _).mp (h0.trans h))]
  exact L_lt h0 h

theorem compareEq (b : Bool) (x y : ℝ) (e : x = y) : L b x = L b y := e ▸ rfl

local infixl:65 " +ₗ " => RealTerm.add
local prefix:75 "-ₗ " => RealTerm.neg
local infix:70 " ⋆ₗ " => RealTerm.scale

private theorem L_bound (hx : 0 ≤ x) : 65536 * L b x < x + 1048576 := by
  rcases eq_or_lt_of_le hx with h|h
  · simp [← h, L_eq]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < x / 2 ^ 17 by positivity)
  rw [Real.log_div h.ne' (by norm_num), Real.log_pow] at hlog
  rw [L_eq]
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ (den_pos _)).mpr
  push_cast at hlog
  nlinarith [den_ge b, Real.log_two_lt_d9]

-- The shape of the following lemmas is used by a light-weight rule parser.
section

theorem log_rules (b : Bool) (x : ℝ) :
    (x ≤ 0 → 0 ≤ x → L b x = 0) ∧
    (0 ≤ x → 65536 ⋆ₗ L b x < x +ₗ (1048576 ⋆ₗ 1)) ∧
    (x ≤ 0 → 65536 ⋆ₗ L b x < (-ₗ x) +ₗ (1048576 ⋆ₗ 1)) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · intro h g; simp [le_antisymm h g, L_eq]
  · simpa [RealTerm.add, RealTerm.scale] using L_bound (b := b) h
  · simpa [RealTerm.add, RealTerm.scale, RealTerm.neg, L_neg] using L_bound (b := b) (neg_nonneg.mpr h)

theorem one_rule : (0 : ℝ) < 1 := by norm_num
theorem log_one_rule (b : Bool) : L b 1 = 0 := by simp [L_eq]

theorem add_rule (x y : ℝ) : x + y = x +ₗ y := rfl
theorem sub_rule (x y : ℝ) : x - y = x +ₗ (-ₗ y) := sub_eq_add_neg x y

theorem mul_rules (b : Bool) (x y : ℝ) :
    (0 < x → 0 < y → 0 < x * y) ∧
    (0 < x → y < 0 → x * y < 0) ∧
    (x < 0 → 0 < y → x * y < 0) ∧
    (x < 0 → y < 0 → 0 < x * y) ∧
    (0 ≤ x → 0 ≤ y → 0 ≤ x * y) ∧
    (0 ≤ x → y ≤ 0 → x * y ≤ 0) ∧
    (x ≤ 0 → 0 ≤ y → x * y ≤ 0) ∧
    (x ≤ 0 → y ≤ 0 → 0 ≤ x * y) ∧
    (0 ≤ x → x ≤ 0 → x * y = 0) ∧
    (0 ≤ y → y ≤ 0 → x * y = 0) ∧
    (0 < x * y → L b (x * y) = L b x +ₗ L b y) ∧
    (x * y < 0 → L b (x * y) = L b x +ₗ L b y) := by
  have h (e : x * y ≠ 0) := L_mul (b := b) (left_ne_zero_of_mul e) (right_ne_zero_of_mul e)

  exact ⟨mul_pos, mul_neg_of_pos_of_neg, mul_neg_of_neg_of_pos, mul_pos_of_neg_of_neg,
    mul_nonneg, mul_nonpos_of_nonneg_of_nonpos, mul_nonpos_of_nonpos_of_nonneg,
    mul_nonneg_of_nonpos_of_nonpos,
    fun p q => by simp [le_antisymm q p], fun p q => by simp [le_antisymm q p],
    fun p => h p.ne', fun p => h p.ne⟩

theorem inv_rules (b : Bool) (x : ℝ) :
    L b (x⁻¹) = -ₗ L b x ∧
    (0 < x → 0 < x⁻¹) ∧ (x < 0 → x⁻¹ < 0) ∧
    (0 ≤ x → 0 ≤ x⁻¹) ∧ (x ≤ 0 → x⁻¹ ≤ 0) := by
  exact ⟨by simp [L_eq, RealTerm.neg, neg_div], inv_pos.mpr, inv_neg''.mpr,
    inv_nonneg.mpr, inv_nonpos.mpr⟩

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem nat (n : Nat) : Scale n 1 false n 1 := by simp [Scale, sgn]

theorem inv (x : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale x⁻¹ 1 s d n := by
  unfold Scale at *
  rw [h]
  cases s <;> simp [sgn]

theorem left (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale (x * y) y s n d := by
  unfold Scale at *; rw [h]; cases s <;> simp [sgn]
theorem right (x y : ℝ) (s : Bool) (n d : Nat) (h : Scale y 1 s n d) :
    Scale (x * y) x s n d := by rw [mul_comm]; exact left _ _ _ _ _ h

private theorem coeff_eq (n : Nat) (x : ℝ) : coeff n x = n * x := by
  by_cases h : n = 1
  · simp [h]; rfl
  · have : n.beq 1 = false := Bool.eq_false_iff.mpr (fun h' => h (Nat.eq_of_beq_eq_true h'))
    rw [coeff, this]; rfl

theorem linear (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n (d + 1)) :
    coeff (d + 1) z = sgn s (coeff n x) := by
  unfold Scale at h
  rw [coeff_eq, h, coeff_eq]
  cases s <;> simp only [sgn, Bool.cond_true, Bool.cond_false, mul_neg, ← mul_assoc,
    mul_div_cancel₀ _ (show ((d + 1 : Nat):ℝ) ≠ 0 by positivity)]

theorem zeroLinear (z x : ℝ) (s : Bool) (d : Nat) (h : Scale z x s 0 d) : z = 0 := by
  unfold Scale at h
  rw [h]; cases s <;> simp [sgn]

end Scale

theorem log_two_false :
    69 ⋆ₗ 1 < 100 ⋆ₗ L false 2 ∧ 100 ⋆ₗ L false 2 < 70 ⋆ₗ 1 := by
  simp [RealTerm.scale, L_eq, den]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem exp_false (x : ℝ) : 0 < Real.exp x ∧ L false (Real.exp x) = x := by simp [L_eq, den, Real.exp_pos]

theorem npowLog (b : Bool) (x : ℝ) (n : ℕ) :
    L b (x ^ n) = (n : ℝ) * L b x := by
  rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]

theorem npowLit (b : Bool) (x : ℝ) (n : ℕ) (hn : Nat.ble 1 n = true) :
    (0 ≤ x → 0 ≤ x ^ n) ∧ (0 < x → 0 < x ^ n) ∧
    L b (x ^ n) = (n ⋆ₗ L b x) ∧
    (0 ≤ x → x ≤ 0 → x ^ n = 0) :=
  ⟨fun p => pow_nonneg p n, fun p => pow_pos p n, npowLog b x n,
    fun p q => by rw [le_antisymm q p, zero_pow (show 0 < n from Nat.le_of_ble_eq_true hn).ne']⟩

theorem pow_rules (b : Bool) (x : ℝ) (n : ℕ) :
    (0 ≤ x → 0 ≤ x ^ n) ∧ (0 < x → 0 < x ^ n) ∧
    L b (x ^ n) = (n : ℝ) * L b x ∧
    ((n : ℝ) ≤ 0 → x ^ n = 1) ∧
    (0 ≤ x → x ≤ 0 → 0 < (n : ℝ) → x ^ n = 0) := by
  refine ⟨fun h => pow_nonneg h _, fun h => pow_pos h _, ?_, ?_, ?_⟩
  · rw [L_eq, L_eq, Real.log_pow, mul_div_assoc]
  · simp +contextual
  · intro h k l
    rw [le_antisymm k h, zero_pow (Nat.cast_pos.mp l).ne']

theorem powEven (k : ℕ) : Even (k + k) := ⟨_, rfl⟩

theorem powEvenRules (x : ℝ) (n : ℕ) (hn : Even n) :
    0 ≤ x ^ n ∧ (x < 0 → 0 < x ^ n) :=
  ⟨hn.pow_nonneg x, fun h => lt_of_le_of_ne (hn.pow_nonneg x) (pow_ne_zero n h.ne).symm⟩

section Natural
variable (m n : ℕ)

theorem nat_rules : 0 ≤ (m : ℝ) ∧ (0 < (m : ℝ) → 1 ≤ (m : ℝ)) := by simp; omega
theorem nat_mul : ((m * n : ℕ):ℝ) = m * n := Nat.cast_mul ..
theorem nat_pow : ((m ^ n : ℕ):ℝ) = (m : ℝ) ^ n := Nat.cast_pow ..
end Natural

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

noncomputable section
section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Asym
open Filter Asymptotics

universe u v w

variable (b : Bool) (t : ℝ) (n : ℕ)

theorem wideHead (x : ℝ) (h : Wide b t n x) : t < x := by
  cases n <;> unfold Wide at h
  · exact h
  · exact h.1

theorem wideTail (x : ℝ) (h : Wide b t (n + 1) x) : Wide b t n (Rules.L b x) := by
  rw [Wide] at h
  exact h.2

theorem costSpecs (t : ℝ) (n : ℕ) (x : ℝ) (h : costOf n x ≤ t) :
    RealTerm.scale n x ≤ t ∧ RealTerm.scale n (RealTerm.neg x) ≤ t := by
  refine ⟨(le_abs_self _).trans h, ?_⟩
  rw [RealTerm.scale, RealTerm.neg, mul_neg]
  exact (neg_le_abs _).trans h

theorem envelopeLeft (t x y : ℝ) (h : envelope x y ≤ t) : x ≤ t :=
  (le_max_left x y).trans h
theorem envelopeRight (t x y : ℝ) (h : envelope x y ≤ t) : y ≤ t :=
  (le_max_right x y).trans h

-- Plain comparisons, including negated comparisons (for goals)
theorem realNLe (a b : ℝ) (h : ¬a ≤ b) : b < a := lt_of_not_ge h
theorem natLt (a b : ℕ) (h : a < b) : (a : ℝ) < b ∧ RealTerm.add a 1 ≤ b := by
  refine ⟨by exact_mod_cast h, ?_⟩
  rw [RealTerm.add]
  exact_mod_cast (show a + 1 ≤ b by omega)

end OAI.NumberTheory.Transcendence.Arith.Scl.Asym
end
end

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

noncomputable section
section
namespace RealTerm

theorem notLe (a b : ℝ) (h : a ≤ b → False) : b < a := lt_of_not_ge h

theorem reflex (a : ℝ) : a ≤ a := le_refl _
theorem weaken (a b : ℝ) (h : a < b) : a ≤ b := le_of_lt h
theorem eqLe (a b : ℝ) (h : a = b) : a ≤ b := h.le
theorem eqGe (a b : ℝ) (h : a = b) : b ≤ a := h.ge

end RealTerm
end
end

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generating the log-linear diagram for `scl`

Given real comparisons, introduce LP variables for real expressions occurring
in them and for auxiliary expressions including logarithms. Add guarded
linear constraints (rules) by applying theorems about supported operations.

* `Gen.M`: builder monad. Intern real expressions as variables. Some light
  head normalization by *definitional* equality. Otherwise syntactic,
  except that definitional equality is also tried on apparent matches up to
  implicit/proof arguments.
* `lemmaAt`: apply rule theorem(s) based on the syntax. We assume standard
  instances, numerals etc. Proof checking up to Lean as usual.
* `visit`: emit rules based on the syntax, which can introduce more terms.
  E.g., a product will generally introduce logs — important for cancellation
  across inequalities with common factors. `close`: breadth-first expansion.
* Numerical coefficients: recognize some syntax trees as syntactically
  evaluating to rational numbers and shortcut this expansion (for speed
  and simplicity). In particular, multiplying by the coefficient gives
  a linear equation, recorded without conditions or auxiliary quantities.
  Preserve the log aspect too, with approximation of logs of constants.
* `deepen`: heuristically add more logs, increasing coverage where log
  cuts could help.
* `Monomial`: short AC product keys with proofs.
* `Expand`:
  * lift "rewrites" such as x = y + z (a rule on linear terms, possibly
    guarded) to products: from a product involving x add the corresponding
    products involving y and z, and a rule by distributivity. Don't go
    for full expansion; do some of it when it seems affordable.
  * create explicit "gap" terms (`gapsFor`), especially for asymptotics
    with exponents known strictly ordered. E.g., with a < b, this can
    help show that b log x beats a log x by a lot.
-/


/-!
# Distributivity

The diagram already supports scale-separated inequalities through
logs even without using distributivity explicitly. Here we target
tighter ones and exact cancellation, by lifting linear relations
to products. A particularly important case: the law of exponents
`L(x^(a+b)) = (a+b)*Lx = a*Lx + b*Lx`.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

section

namespace Proof

theorem rfl' (x : ℝ) : x = x := rfl
theorem left (x : ℝ) : 1 * x = x := one_mul x
theorem right (x : ℝ) : x * 1 = x := mul_one x
theorem single (x : ℝ) : x = x * 1 := (mul_one x).symm

theorem takeL (x a b c : ℝ) (h : a * b = c) : (x * a) * b = x * c := by rw [mul_assoc, h]
theorem takeR (x a b c : ℝ) (h : a * b = c) : a * (x * b) = x * c := by rw [mul_left_comm, h]
theorem merge (x y a b c : ℝ) (e : x = a) (f : y = b) (h : a * b = c) : x * y = c := by rw [e, f, h]
theorem join (x y z : ℝ) (e : x = z) (f : y = z) : x = y := e.trans f.symm

theorem add (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) : d * (x + y) = a + b := by rw [mul_add, e, f]

theorem dist (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) (h : x = y) : a = b := by rw [← e, h, f]

theorem gapR (d x y a b : ℝ) (e : d * x = a) (f : d * y = b) :
    b = a + d * (y - x) := by rw [mul_sub, e, f]; ring

theorem grew (x y : ℝ) (h : x < y) : 0 < y - x := sub_pos.mpr h

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Scl_Search
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Search backend for `scl`

Input: guarded linear equalities and inequalities among real
quantities. Guards are also linear inequalities on those quantities.
Goal: derive a contradiction. We also add rules dynamically based on
the meaning of quantities (e.g., one is the log of another).

Algorithm overview:

* DPLL-style search, with a heuristic preference for saturating
  (finding consequences *without* case-splitting).
  The procedure is incomplete; it may not find the right cuts or
  may run out of resources.
* All the actual logical steps build (lazy) proofs. At a node, we want
  to prove False assuming all current branch literals. A new assumption
  may already give a conflict; there are also other possibilities, e.g.,
  no immediate effect, or triggering a wave of new inferences.
* `State.lp`: linear relaxation. We push unconditional facts (within
  the current branch) into the simplex engine; not the guarded clauses.
  We can check feasibility and get conflict proofs or a satisfying model
  (rational assignment). In particular this suffices for all the linear
  reasoning when there's no other structure.
* `infer`: exploit a rule for a new linear fact, forward when the guards
  are known, or backward when we can prove the negation of the conclusion
  and all guards but one. This uses an oracle (`prove?`: lookup, bounds,
  optionally LP entailment). Assertions to LP are implied by our problem
  and branch literals — *not* necessarily LP consequences of previous
  assertions.
* `State.known` / bounds: knowledge that should also hold in every model
  of the linear relaxation. We try to keep many guards resolved there
  because it's easier on the search. Much cheaper than making an LP query
  per guard, and more useful than just waiting for the model to suggest
  a cut on that guard. Interval propagation (`Bounds` below) is a
  workhorse.
* `Aliases`: direct equalities, also deriving equalities between
  logarithms by congruence.
* `lift`: when asserting a simple inequality, add a rule to lift it
  to logs (on the positive side). New assertions may in turn be lifted.
  E.g., an inequality on products of positives turns into an inequality
  on sums of logs; simplifying and lifting again might turn it into an
  inequality between logs-of-logs.
* `level`:
  1. Saturation loop (`State.step`) on interval bounds and deterministic
     rule propagation (watches for variables whose intervals/signs have
     changed). This doesn't call LP, so is fast and often incomplete.
  2. LP feasibility check. Try more deterministic inference (`eager`
     plugin and low-priority rules).
  3. The current model looks good so far. Find violated rules
     (`RuleViolated`) and run plugin producing suggested cuts by
     additional rules. Attempt deterministic propagation (`infer`)
     using LP queries as well, on a few high-priority cuts. Any new
     fact from such a propagation will cut off the model.
  4. Still stuck? Propose a case split on an unproved guard.
* `solve`: split and recurse if necessary. Conflict proofs come back
  with dependency information. If a branch wasn't used, we can prune.

Search parameters such as priorities and budget charges are heuristics
tuned to inequality problems from the project. Rank field on facts/rules:

* 0: primary; important also to lift. Through 3: used for cut generation,
  e.g., consider cancellations after lifting.
* 10: less useful for cuts; watch heuristic puts less emphasis on
  backward propagation.
* ≥100: don't watch.
* 200: flag to try after saturation (stored in `State.weak`).

The guardrails against excessive resource use are also heuristics.
-/

/-!
# Interval propagation

A fast but incomplete consequence procedure for the linear part.
We have hundreds of terms, and would like to know not just a feasible
assignment but the implied signs, to enable guarded rules. We propagate
explicit bounds on single variables (relative to our unit variable);
these are less sensitive to the choice of simplex basis.

This is a *finite* saturation: we limit the number of changes to
each endpoint. Sign improvements are prioritized.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

theorem chainWW (a b c : ℝ) (x : a ≤ b) (y : b ≤ c) : a ≤ c := x.trans y
theorem chainWS (a b c : ℝ) (x : a ≤ b) (y : b < c) : a < c := x.trans_lt y
theorem chainSW (a b c : ℝ) (x : a < b) (y : b ≤ c) : a < c := x.trans_le y

end OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Sparse echelon normal form

Used heuristically to select pairs of terms to relate, particularly
when they only come together after cancellation.
-/


/-!
# Search

A small search engine combining sparse linear real arithmetic with
guards and dynamic cut generation. All "known" facts carry proofs,
possibly depending on current case-split hypotheses.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl

section

section
variable (P : Prop) (a b : ℝ)

theorem revLe (f : P → a ≤ b) (x : b < a) (p : P) : False := x.not_ge (f p)
end

end

theorem eqFlip (x y : ℝ) (e : x = y) : y = x := e.symm
theorem eqComp (x y z : ℝ) (e : x = y) (f : y = z) : x = z := e.trans f
theorem liftLe (b : Bool) (x y : ℝ) (h : x ≤ y) (p : 0 < x) : Rules.L b x ≤ Rules.L b y :=
  Rules.compareLe b false false 0 0 x y p h
theorem liftLt (b : Bool) (x y : ℝ) (h : x < y) (p : 0 < x) : Rules.L b x < Rules.L b y :=
  Rules.compareLt b false false 0 0 x y p h

end OAI.NumberTheory.Transcendence.Arith.Scl
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Scl_Cuts
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cut generation for `scl`

Consider the linear relaxation, which has logarithm variables as well
as the original ones, with some interactions (e.g., for an input
inequality we might have the corresponding log inequality; also, products
lead to linear relations among logs).

Imagine that our problem is unsatisfiable *because* of some dominance
situation: a quantity wins by order of magnitude (as seen looking at logs),
but it's required to be no more than some combination of losers. If the LP
has a feasible assignment, look for cuts to move it towards recognizing
such a conflict.

Basic rule, for positive p:
`0 < x → p*x ≤ y → L x + L p ≤ L y`
and variants for strict inequalities and signs. Choices of p (the "grid"):
powers of two, and coefficients from the diagram (helps with precision,
especially near equality).

Where the cuts come from:

* Take a known linear constraint. Consider each losing-side vs winning-side
  comparison that it suggests (using the model to handle signs), say
  `a x ≤ ∑ bᵢ yᵢ` with all positive. Allocate the budget a among
  the payers: try to choose pᵢ on the grid with
  `∑ bᵢ pᵢ ≤ a` such that
  `L yᵢ < L x + L pᵢ` in the model for all i.
  In a genuine solution that would give a contradiction by strict
  monotonicity of log (`yᵢ < pᵢ x`). In the model, at least one
  pair must violate a log comparison rule. Add candidate cuts for such
  comparisons.
* We don't do this exactly as described. E.g., allowing non-strict
  comparison, missing logs, setting some budget aside in case of sign
  changes. We try a uniform allocation first and favor cuts for clear-cut
  dominance situations.
* Cancellation is important. E.g., maybe one doesn't see the dominance
  situation until some other, even larger, terms cancel out. Consider
  not just raw constraints: work in sparse normal form modulo equalities
  (`Span`); also do some sparse Fourier–Motzkin.
* Earlier (`eager`) we also try deriving some log inequalities without
  waiting for a conflict: synchronize intervals (comparing to the unit);
  and look for simple situations involving sums where one can lift a
  comparison losing (say) a factor of two. Useful because in a nested
  situation, such liftings themselves lead to interesting linear constraints
  and we might want to take logs yet again.
* Other ideas include global search for severe discrepancies, and cuts from
  linear algebra on families of products (`Project`).

All heuristic, no expectation of completeness.
-/


/-!
# Perspective cuts

Suppose diagram terms include x and d*x, for a family of x's and
a common d > 0. These two lists should be on the same ray, so any
linear comparison between the x's should hold also between the d*x's
and conversely.

We generate candidates from known linear constraints. To increase
coverage, use linear algebra to test if their normalized forms (mod
known equalities) live in the relevant span.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Project

section
variable (d x y a b : ℝ) (e : d * x = a) (f : d * y = b)
include e f

theorem posLe (p : 0 < d) (h : x ≤ y) : a ≤ b := by rw [← e, ← f]; gcongr
end

end OAI.NumberTheory.Transcendence.Arith.Scl.Project
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Approx_Combine
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sharp approximation for periods: assembly

Apply the generic results to the period fields using the sharp
subspace theorem. Also work out the examples of π, iπ and π+i.
-/

section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

namespace Approx

private theorem I_alg : IsAlgebraic ℚ Complex.I :=
  (IsIntegral.of_pow (n := 4) (by norm_num)
    (by rw [Complex.I_pow_four]; exact isIntegral_one) : IsIntegral ℚ Complex.I).isAlgebraic

private theorem coe_alg {x : ℝ} (h : IsAlgebraic ℚ x) : IsAlgebraic ℚ (x : ℂ) :=
  h.algHom (algebraMap ℝ ℂ).toRatAlgHom

theorem PiTranscendental.assemblyStep (hLW : Exponential.ME.LindemannWeierstrass) :
    PiTranscendental := by
  intro h
  let z : qbar := ⟨2 * Real.pi * Complex.I, mul_mem
    (mul_mem (by simp) (mem_algebraicClosure_iff.mpr (coe_alg h)))
    (mem_algebraicClosure_iff.mpr I_alg)⟩
  have hz : z = 0 := LinearIndependent.injective hLW (by
    change Complex.exp (2 * Real.pi * Complex.I) = Complex.exp 0
    rw [Complex.exp_two_pi_mul_I, Complex.exp_zero])
  have hz' : 2 * Real.pi * Complex.I = 0 := congr_arg Subtype.val hz
  simp [Complex.I_ne_zero, Real.pi_ne_zero] at hz'

end Approx

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_GenericPoint
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Working at a generic point

Shared tactic to organize asymptotic arguments in the project. Think
of it as `filter_upwards` with deferred choice of the filter sets,
or a little bit like working in a nonstandard extension (but **everything here
is just a finite intersection of filter sets**).

Use `generic_point i => ...` to prove a goal `∀ᶠ i in L, P i`. It introduces
`i`; continue proving `P i`. Later in the block, to use an eventual fact
`h : ∀ᶠ i in L, Q i` from the outer context:

* `have hi := event_here i h` gives `hi : Q i`.
* Alternatively use tactic `it_suffices_eventually i` on goal `Q i`; continue
  proving `∀ᶠ i in L, Q i` in the **outer** context.

Example (also import Mathlib.Order.Filter.AtTopBot.Basic):

```
open Filter

example : ∀ᶠ i : ℕ in atTop, ∀ᶠ j : ℕ in atTop, 1 ≤ j := by
  generic_point i =>
    generic_point j =>
      have hi := event_here i (eventually_ge_atTop 1)
      apply hi.trans
      it_suffices_eventually j
      exact eventually_ge_atTop i
```

## Usage details

* `generic_point i` focuses. Finish inside its block. Can nest.
* `event_here i (...)`: term in parentheses **elaborated back in the
  outer context**, where you started `generic_point i`. So beware
  shadowed names. Syntax like `event_here i h` for an identifier.
  Doesn't propagate expected type to the argument in general; make
  sure the event term can be elaborated.
* Use with a goal syntactically `∀ᶠ` and no unsolved metavariables;
  similarly for eventual facts. (Use `show` / `change` as necessary.)
* Calls must be in the active `generic_point` scope, with a local context
  extending the one it introduced. E.g., **avoid cases/revert/subst/clearing
  on the pre-block variables** (can break dependency/access). Prefer
  destructuring them before starting. Usually fine to do cases on variables
  introduced later. Don't rely on elaborate combinations with tactics
  that transform the local context.
* **Bind the result before passing to other tactics.** E.g.:
  `have hi := event_here i h; simp only [hi]`, **not** `simp only [event_here i h]`.
  As with anything assigning existing metavariables, don't use inside
  arguments to tactics which may postpone, use temporary metavariable state,
  discard assignments, etc. E.g. the second form with `simp` can cause kernel
  errors (`simp` elaborates lemmas in temporary state and can discard
  assignments needed to typecheck them). Likewise don't use
  `it_suffices_eventually` (or automation using this API) inside such arguments.
* Slot count: by default 64 calls for the given generic point; can set
  with e.g. `generic_point 128 i => ...`.
* If other trouble interacting with tactics, try moving calls earlier.
  Ultimately you can always use `filter_upwards` explicitly.

## Implementation

Improvement on proving many local estimates as lemmas just to thread
them through `filter_upwards` at the beginning. This tactic works by
preallocating a pool of holes (metavariables for events, i.e., sets
bundled with proofs of filter membership) and doing a `filter_upwards` with
their intersection. Inside the block, we have a local proof (marked
implementation detail) of membership of `i` in that event. To
`event_here` one of our events we assign a free slot and project.
The metavariable mechanism checks scope, plus of course kernel
checking of final proofs.

Storage: balanced binary tree of slots; left child of root is a reserved
slot used for querying the outer scope. Internal tactics inspect this tree to
find the scope and to locate free slots. See `getGenericPoints`,
`Generic.inOuterCtx`, `Generic.takeEvent`.
-/

namespace OAI.NumberTheory.Transcendence.Shared.GenericPoint

section

open Filter

universe u

namespace Internal

section

variable {α : Type u} {l : Filter α}

/-- The entry point rule. -/
theorem enter {p : α → Prop} (events : Event l)
    (proof : ∀ i, At events i → p i) : l.Eventually p :=
  events.proof.mono fun i hi => proof i ⟨hi⟩

/-- Like `id`. Keeps the event input syntactically in the returned proof term
(e.g. for metavariable collection). -/
theorem here {p : α → Prop} (_ : l.Eventually p) (i : α) (h : p i) : p i :=
  h

end

end Internal


end

end OAI.NumberTheory.Transcendence.Shared.GenericPoint
end

section
-- module Solutions.OAIQ847CP.Transcendence_Exponential_ME_Transfer
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Analytic transfer

This is the source-to-endpoint transfer in ME, for Tate as well as CM targets.

Conceptually one wants to move exponential-polynomial jets from the source
point α to the endpoint 0, compensating for the factor exp(α). Fourier
coefficients at the source can be imposed arithmetically under the binomial
hypothesis; Taylor extrapolation makes the endpoint tests tiny beside a cusp.

Here we dualize the transfer: rather than translating a function in the
time variable explicitly, approximate the test monomial at the endpoint
by a short linear combination of source tests. The error is estimated by
Taylor's series of an exponential (one variable); to get smallness of
the resulting combination we then just use high-order Schwarz in q.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open PowerSeries Complex Metric

variable {R : Type*} [CommSemiring R]

/-! ## Source equations -/

namespace Param

/-! ## Fixed-degree quantification from parameter estimates -/

open Filter

private lemma exists_k (Z m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 0 ≤ h) :
    ∃ n ≥ m, h ≤ (k (Z,n) : ℝ) ∧ (k (Z,n) : ℝ) ≤ 4*h + k (Z,m) := by
  classical
  have ex : ∃ n ≥ m, h ≤ (k (Z,n) : ℝ) := by
    obtain ⟨l, hl⟩ := exists_nat_gt h
    refine ⟨m+l, by omega, hl.le.trans (Nat.cast_le.mpr ?_)⟩
    exact (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  let n := Nat.find ex
  obtain ⟨hn, hn'⟩ := Nat.find_spec ex
  change m ≤ n at hn
  refine ⟨n, hn, hn', ?_⟩
  rcases hn.eq_or_lt with eq | lt
  · rw [← eq]
    linarith
  · obtain ⟨l, hl⟩ : ∃ l, n = l+1 := ⟨n-1, by omega⟩
    have hlh : (k (Z,l) : ℝ) < h := lt_of_not_ge fun bad =>
      Nat.find_min ex (show l < n by omega) ⟨by omega, bad⟩
    have hstep : k (Z,n) ≤ 4 * k (Z,l) := by
      rw [hl]
      change (l+1) * 2^(l+1) ≤ 4 * (l * 2^l)
      rw [pow_succ]
      grw [show l+1 ≤ 2*l by omega]
      exact le_of_eq (by ring)
    linarith [show (k (Z,n) : ℝ) ≤ 4 * k (Z,l) by exact_mod_cast hstep]

lemma select {Q : Param → Prop} (hq : ∀ᶠ p in large, Q p) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 ≤ h → ∃ p, Q p ∧ h ≤ p.budget ∧
      Real.exp (-C * (1+h)) * B ≤ p.precision := by
  obtain ⟨Z, hq', hz⟩ := ((eventually_curry_iff.mp hq).and (eventually_ge_atTop 1)).exists
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hq'.and (eventually_ge_atTop 1))
  have hz' : 0 < (Z : ℝ) := by exact_mod_cast hz
  refine ⟨(Z:ℝ)^44 * (4*Z^54 + k (Z,m)) + |B|, by positivity, fun h hh => ?_⟩
  obtain ⟨n, hn, hn1, hn2⟩ := exists_k Z m (hm m le_rfl).2 (h * Z^54) (by positivity)
  refine ⟨(Z,n), (hm n hn).1, (le_div_iff₀ (pow_pos hz' _)).mpr hn1, ?_⟩
  have hb : B ≤ Real.exp |B| := (le_abs_self _).trans (Real.add_one_le_exp _ |>.trans' (by linarith))
  apply le_trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
  rw [← Real.exp_add, precision, Real.exp_le_exp]
  dsimp
  have hpos : 0 ≤ (Z : ℝ)^44 * k (Z,m) * h + (Z : ℝ)^98 * 4 + |B| * h := by positivity
  linear_combination (Z : ℝ)^44 * hn2 + hpos

end Param

open Filter

end OAI.NumberTheory.Transcendence.Exponential.ME
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_ConjugateSiegel
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Elementary Siegel lemma using finitely many conjugates

We consider integral linear systems over the algebraic numbers. A simple
count at infinity suffices for a small-integer-solution lemma in the case
of bounded degree. We use the complex absolute value on all conjugates,
and get an integer solution, without needing a fixed number field or a
bound involving a discriminant. The point is to allow varying entries of
controlled complexity.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Shared

open Finset

variable {I J : Type*}


lemma exists_galois_list [Fintype I] (x : I → qbar)
    (d : ℕ) (hd : ∏ i, (minpoly ℚ (x i)).natDegree ≤ d) :
    ∃ g : Fin d → GQ, ∀ σ : GQ, ∃ j, ∀ i, σ (x i) = g j (x i) := by
  classical
  let s i := ((minpoly ℚ (x i)).aroots qbar).toFinset
  have hmem (σ : GQ) i : σ (x i) ∈ s i :=
    Multiset.mem_toFinset.mpr (Polynomial.mem_aroots.mpr
      ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),
        minpoly.aeval_algHom ℚ σ.toAlgHom _⟩)
  let f (σ : GQ) (i : I) : ↥(s i) := ⟨σ (x i), hmem _ _⟩
  have hc : Fintype.card ((i : I) → ↥(s i)) ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_pi, Fintype.card_fin]
    refine le_trans (Finset.prod_le_prod' fun i _ => ?_) hd
    rw [Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let y := e ∘ f
  refine ⟨Function.invFun y, fun σ => ⟨y σ, fun i => ?_⟩⟩
  exact congrArg Subtype.val (congrFun (e.injective
    (Function.invFun_eq (f := y) ⟨σ, rfl⟩).symm) i)

lemma finite_galois_range (x : qbar) : (Set.range fun σ : GQ => σ x).Finite := by
  obtain ⟨g,hg⟩ := exists_galois_list (fun _ : Unit => x) _ le_rfl
  refine (Set.finite_range fun i => g i x).subset ?_
  rintro _ ⟨σ, rfl⟩
  obtain ⟨i,h⟩ := hg σ
  exact ⟨i, (h ()).symm⟩

lemma intCast_of_galois_fixed {x : qbar} (hx : IsIntegral ℤ x)
    (hf : ∀ σ : GQ, σ x = x) : ∃ n : ℤ, (n : qbar) = x := by
  obtain ⟨q,rfl⟩ := IntermediateField.mem_bot.mp
    ((InfiniteGalois.mem_bot_iff_fixed x).mpr hf)
  obtain ⟨n,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.tower_bot (algebraMap ℚ qbar).injective hx)
  exact ⟨n, by simp⟩

lemma zero_of_conjugates_small {x : qbar} (hx : IsIntegral ℤ x)
    (h : ∀ σ : GQ, ‖σ x‖ < 1) : x = 0 := by
  let S := (finite_galois_range x).toFinset
  have mem y : y ∈ S ↔ ∃ σ : GQ, σ x = y := (finite_galois_range x).mem_toFinset
  have stable (σ : GQ) (y) (hy : y ∈ S) : σ y ∈ S := by
    obtain ⟨τ, rfl⟩ := (mem y).mp hy
    exact (mem _).mpr ⟨σ * τ, rfl⟩
  by_contra hx0
  have nz y (hy : y ∈ S) : y ≠ 0 := by
    obtain ⟨σ,rfl⟩ := (mem y).mp hy
    exact (map_ne_zero _).mpr hx0
  have hp : IsIntegral ℤ (∏ y ∈ S, y) := IsIntegral.prod _ (by
    intro y hy
    obtain ⟨σ,rfl⟩ := (mem y).mp hy
    exact hx.map σ)
  have hf (σ : GQ) : σ (∏ y ∈ S, y) = ∏ y ∈ S, y := by
    rw [map_prod]
    exact Finset.prod_bij' (fun y _ => σ y) (fun y _ => σ.symm y)
      (stable _) (stable _) (fun _ _ => σ.symm_apply_apply _)
      (fun _ _ => σ.apply_symm_apply _) (fun _ _ => rfl)
  obtain ⟨n, hn⟩ := intCast_of_galois_fixed hp hf
  have hu : ‖(n : qbar)‖ < 1 := by
    rw [hn, norm_prod, ← Finset.prod_const_one (s := S)]
    refine Finset.prod_lt_prod (fun y hy => norm_pos_iff.mpr (nz y hy)) ?_
      ⟨x, (mem _).mpr ⟨1, rfl⟩, h 1⟩
    intro y hy
    obtain ⟨σ,rfl⟩ := (mem y).mp hy
    exact (h σ).le
  change ‖qbar.val (n : qbar)‖ < 1 at hu
  rw [map_intCast, Complex.norm_intCast] at hu
  have : n = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hu)
  rw [this, Int.cast_zero] at hn
  exact (Finset.prod_ne_zero_iff.mpr nz) hn.symm

end OAI.NumberTheory.Transcendence.Shared
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Exponential_ME_Source
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Arithmetic at the source

For fixed a, and candidate algebraic approximation κ to exp(a)/θ
of bounded degree and within-budget height, construct a small integral
solution to the source equations.

The entries are controlled at every conjugate and we exhibit a single
integer denominator for the whole matrix. Hence the elementary Siegel
lemma applies.

This file also connects the implication steps for the Auxiliary and
Tate separation results. The numerical parameter inequalities are
handled separately.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter

namespace Param

variable (p : Param) {a κ : qbar}

lemma norm_qbar_natCast (n : ℕ) : ‖(n : qbar)‖ = (n : ℝ) := by
  change ‖qbar.val _‖ = _
  rw [map_natCast, Complex.norm_natCast]

end Param

/-! ## Combination -/

open scoped Real

end OAI.NumberTheory.Transcendence.Exponential.ME
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Exponential_ME_Lindemann
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Hermite argument and Lindemann–Weierstrass

An integral exponential linear form and all its conjugate linear forms
cannot simultaneously be too small.

Use Hermite–Padé approximants to exp obtained from polynomials vanishing
to high order at the exponent nodes. Allowing the polynomial extra degree
less than the number of nodes gives a simple rank property. This avoids
any need for primes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME

theorem HeightInput.assemblyStep : HeightInput := by
  refine ⟨Arith.height_nonneg, fun a d hd b hb => ?_⟩
  have hn := Arith.height_nonneg a
  have hb0 := hn.trans hb
  have le : Real.exp ((minpoly ℚ a).natDegree * Arith.height a) ≤
      Real.exp ((d + 1 : ℝ) * b) := by
    gcongr
    exact (Nat.cast_le.mpr hd).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨m,h,hle,hi⟩ := Arith.exists_nat_denom_single a
  exact ⟨hd, Real.one_le_exp_iff.mpr (by positivity), fun σ =>
      (Arith.norm_map_le (qbar.val.toRingHom.comp σ.toAlgHom.toRingHom) a).trans le,
    m, h, hle.trans le, hi⟩

end OAI.NumberTheory.Transcendence.Exponential.ME

namespace OAI.NumberTheory.Transcendence.Exponential.ME.LW

open Polynomial Finset Module
open scoped Nat

variable (S : Finset qbar) (D L : ℕ)

variable {S D L}

lemma basePoly_ne (hd : 0 < D) : basePoly S D L ≠ 0 :=
  prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (mul_ne_zero
    (C_ne_zero.mpr (Nat.cast_ne_zero.mpr hd.ne')) (X_sub_C_ne_zero a))

lemma basePoly_degree : (basePoly S D L).natDegree ≤ S.card * L := by
  unfold basePoly
  apply (natDegree_prod_le _ _).trans
  apply le_trans _ (show ∑ _a ∈ S, L ≤ S.card * L from by simp)
  refine sum_le_sum fun a _ => ?_
  rw [natDegree_pow]
  refine (Nat.mul_le_mul_left L (natDegree_C_mul_le _ _)).trans ?_
  rw [natDegree_X_sub_C, mul_one]

lemma basePoly_dvd {a : qbar} (ha : a ∈ S) :
    (X - C a)^L ∣ basePoly S D L := by
  unfold basePoly
  apply dvd_trans _ (dvd_prod_of_mem _ ha)
  rw [mul_pow]
  exact dvd_mul_left _ _

lemma rank_bound {P : qbar[X]} (hp : P ≠ 0)
    (hm : ∀ a ∈ S, (X - C a)^L ∣ P)
    (hz : ∀ a ∈ S, (sumIDeriv P).eval a = 0) :
    S.card * (L+1) ≤ P.natDegree := by
  classical
  let U := sumIDeriv P
  have e : derivative U = U - P := by
    exact eq_sub_of_add_eq' (sumIDeriv_eq_self_add P).symm
  have hu : U ≠ 0 := by
    intro h
    rw [h, map_zero, zero_sub] at e
    exact hp (neg_eq_zero.mp e.symm)
  calc
    _ = ∑ _a ∈ S, (L+1) := by simp
    _ ≤ ∑ a ∈ S, U.roots.count a := by
      refine sum_le_sum fun a ha => ?_
      rw [count_roots]
      apply lt_rootMultiplicity_of_isRoot_iterate_derivative hu
      intro n hn
      induction n with
      | zero => exact hz a ha
      | succ n ih =>
        rw [Function.iterate_succ_apply, e, iterate_derivative_sub, IsRoot, eval_sub]
        exact sub_eq_zero.mpr ((ih (Nat.le_of_succ_le hn)).trans
          (isRoot_iterate_derivative_of_lt_rootMultiplicity
            (Nat.lt_of_lt_of_le hn ((le_rootMultiplicity_iff hp).mpr (hm a ha)))).symm)
    _ ≤ U.roots.card := by
      rw [← Multiset.toFinset_sum_count_eq]
      apply sum_le_sum_of_subset
      intro a ha
      exact Multiset.mem_toFinset.mpr ((mem_roots hu).mpr (hz a ha))
    _ ≤ U.natDegree := card_roots' _
    _ ≤ _ := by
      unfold U
      rw [sumIDeriv_apply]
      exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (natDegree_iterate_derivative _ _).trans (Nat.sub_le _ _)

lemma reach (hd : 0 < D) (v : S → qbar) (L : ℕ) :
    ∃ Q : degreeLT qbar S.card,
      ∀ a : S, (sumIDeriv (basePoly S D L * Q.val)).eval a.val = v a := by
  let f : (degreeLT qbar S.card) →ₗ[qbar] S → qbar :=
    { toFun := fun Q a => (sumIDeriv (basePoly S D L * Q.val)).eval a.val
      map_add' := fun _ _ => by ext; simp [mul_add]
      map_smul' := fun _ _ => by ext; simp }
  suffices Function.Surjective f by
    obtain ⟨Q,h⟩ := this v
    exact ⟨Q, congrFun h⟩
  let e := degreeLTEquiv qbar S.card
  let : FiniteDimensional qbar (degreeLT qbar S.card) :=
    FiniteDimensional.of_injective e.toLinearMap (fun x y h => e.injective h)
  have hdim : finrank qbar (degreeLT qbar S.card) = finrank qbar (S → qbar) := by
    rw [e.finrank_eq, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card,
      Fintype.card_fin, Fintype.card_coe]
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro Q hQ
    apply Subtype.ext
    change Q.val = 0
    by_contra ne
    have a := rank_bound (mul_ne_zero (basePoly_ne hd (L := L)) ne)
      (fun a ha => dvd_mul_of_dvd_left (basePoly_dvd ha) _)
      (S := S) (L := L) (fun a ha => congrFun hQ ⟨a,ha⟩)
    have deg : Q.val.natDegree < S.card := by
      have := mem_degreeLT.mp Q.2
      rwa [degree_eq_natDegree ne, Nat.cast_lt] at this
    rw [mul_add, mul_one] at a
    exact (add_lt_add_of_le_of_lt basePoly_degree deg).not_ge (a.trans natDegree_mul_le)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (K := qbar) (V := degreeLT qbar S.card) (V₂ := S → qbar) hdim (f := f)).mp hinj

variable {J : Type} [Fintype J]

lemma nonvanish {μ t : J → qbar} (hs : ∀ j, μ j ∈ S)
    (uniq : ∃ j, t j ≠ 0 ∧ ∀ k, t k ≠ 0 → μ k = μ j → k = j)
    (hd : 0 < D) (L : ℕ) :
    ∃ r < S.card, ∑ j, t j * (sumIDeriv (auxPoly S D L r)).eval (μ j) ≠ 0 := by
  classical
  by_contra! hall
  obtain ⟨j,hj,uniq⟩ := uniq
  obtain ⟨Q,hQ⟩ := reach hd (fun a : S => if a.val = μ j then 1 else 0) L
  have ne : ∑ k, t k * (sumIDeriv (basePoly S D L * Q.val)).eval (μ k) ≠ 0 := by
    rw [sum_eq_single j]
    · rw [hQ ⟨_, hs j⟩]
      simpa
    · intro k _ hk
      rw [hQ ⟨_, hs k⟩]
      by_cases h : t k = 0
      · rw [h, zero_mul]
      · rw [ite_eq_right (mt (uniq k h) hk), mul_zero]
    · simp
  apply ne
  by_cases qz : Q.val = 0
  · simp [qz]
  have deg := mem_degreeLT.mp Q.2
  rw [degree_eq_natDegree qz, Nat.cast_lt] at deg
  rw [Q.val.as_sum_range_C_mul_X_pow' deg, Finset.mul_sum, map_sum]
  simp_rw [eval_finsetSum, Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro r hr
  let c := Q.val.coeff r / D^r
  have e : basePoly S D L * (C (Q.val.coeff r) * X^r) = c • auxPoly S D L r := by
    rw [auxPoly, ← mul_smul_comm, smul_eq_C_mul, mul_pow,
      ← mul_assoc (C c), ← map_pow, ← map_mul, div_mul_cancel₀]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne')
  rw [e, map_smul]
  simp_rw [eval_smul, smul_eq_mul, mul_left_comm (t _) c]
  rw [← Finset.mul_sum, hall r (mem_range.mp hr), mul_zero]

lemma integral_coeff (h : ∀ a ∈ S, IsIntegral ℤ ((D:qbar) * a))
    {a : qbar} (ha : a ∈ S) (L r n : ℕ) :
    IsIntegral ℤ ((taylor a (auxPoly S D L r)).coeff n) := by
  let f := (integralClosure ℤ qbar).val.toRingHom
  suffices taylorAlgHom a (auxPoly S D L r) ∈ lifts f by
    obtain ⟨x,hx⟩ := (lifts_iff_coeff_lifts _).mp this n
    change x.val = (taylor a _).coeff n at hx
    rw [← hx]
    exact x.property
  have int {x : qbar} (hx : IsIntegral ℤ x) : C x ∈ lifts f :=
    C'_mem_lifts ⟨⟨x,hx⟩,rfl⟩
  have intx : C (D:qbar) * X ∈ lifts f :=
    mul_mem (int (isIntegral_natCast D)) (X_mem_lifts f)
  rw [auxPoly, basePoly, map_mul, map_pow, map_prod]
  apply mul_mem
  · refine prod_mem fun b hb => ?_
    rw [map_pow]
    apply pow_mem
    change taylor a _ ∈ _
    rw [taylor_mul, taylor_C, map_sub, taylor_X, taylor_C, add_sub_assoc,
      mul_add, mul_sub, ← map_mul, ← map_mul, ← map_sub]
    exact add_mem intx (int ((h _ ha).sub (h _ hb)))
  · apply pow_mem
    change taylor a _ ∈ _
    rw [taylor_mul, taylor_C, taylor_X, mul_add, ← map_mul]
    exact add_mem intx (int (h _ ha))

lemma integral_entry (h : ∀ a ∈ S, IsIntegral ℤ ((D:qbar) * a))
    {a : qbar} (ha : a ∈ S) (L r : ℕ) :
    IsIntegral ℤ ((sumIDeriv (auxPoly S D L r)).eval a / L !) := by
  by_cases hz : auxPoly S D L r = 0
  · rw [hz, map_zero, eval_zero, zero_div]
    exact isIntegral_zero
  rw [sumIDeriv_apply, eval_finsetSum, Finset.sum_div]
  apply IsIntegral.sum
  intro n _
  rcases lt_or_ge n L with hn|hn
  · have hmul : L ≤ rootMultiplicity a (auxPoly S D L r) :=
      (le_rootMultiplicity_iff hz).mpr (dvd_mul_of_dvd_left (basePoly_dvd ha) _)
    have := isRoot_iterate_derivative_of_lt_rootMultiplicity (hn.trans_le hmul)
    unfold IsRoot at this
    rw [this, zero_div]
    exact isIntegral_zero
  · obtain ⟨m,hm⟩ := Nat.factorial_dvd_factorial hn
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, ← taylor_coeff,
      nsmul_eq_mul, hm, Nat.cast_mul, mul_assoc, mul_div_cancel_left₀ _
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L))]
    exact (isIntegral_natCast _).mul (integral_coeff h ha L r n)

lemma norm_at_zero {P : ℂ[X]} {R H : ℝ} (hr : 1 ≤ R)
    (hp : ∀ z : ℂ, ‖z‖ ≤ R → ‖P.eval z‖ ≤ H)
    {M : ℕ} (hM : P.natDegree < M) :
    ‖(sumIDeriv P).eval 0‖ ≤ M * ((M:ℝ)^M * H) := by
  rw [sumIDeriv_apply_of_lt hM, eval_finsetSum]
  apply le_trans (norm_sum_le_of_le _ (n := fun _ => (M:ℝ)^M * H) _) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  intro n hn
  have e (k : ℕ) : iteratedDeriv k (fun z => P.eval z) =
      fun z => (derivative^[k] P).eval z := by
    induction k with
    | zero => rw [iteratedDeriv_zero, Function.iterate_zero_apply]
    | succ k ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      funext z
      exact (Polynomial.hasDerivAt _ _).deriv
  rw [← congrFun (e n)]
  apply (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n one_pos
    (f := fun z => P.eval z) P.differentiable.diffContOnCl
    (fun z hz => hp z ((show ‖z‖ = 1 from by simpa using hz).le.trans hr))).trans
  rw [one_pow, div_one]
  exact mul_le_mul_of_nonneg_right (by
    exact_mod_cast (Nat.factorial_le (mem_range.mp hn).le).trans (Nat.factorial_le_pow M))
    ((norm_nonneg _).trans (hp 0 (by rw [norm_zero]; exact zero_le_one.trans hr)))

lemma err_at {P : ℂ[X]} {R H : ℝ}
    (hp : ∀ z : ℂ, ‖z‖ ≤ R → ‖P.eval z‖ ≤ H)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖(sumIDeriv P).eval z - Complex.exp z * (sumIDeriv P).eval 0‖ ≤
      Real.exp R * R * (Real.exp R * H) := by
  have e : Complex.exp z * (sumIDeriv P).eval 0 - (sumIDeriv P).eval z =
      Complex.exp z * z *
        ∫ x in 0..1, Complex.exp (-(x • z)) * P.eval (x • z) := by
    rw [mul_assoc, _root_.LindemannWeierstrass.integral_exp_mul_eval,
      mul_add, mul_neg, ← mul_assoc, ← Complex.exp_add]
    simp [sub_eq_add_neg, add_comm]
  rw [norm_sub_rev, e, norm_mul, norm_mul, Complex.norm_exp]
  have : 0 ≤ R := (norm_nonneg _).trans hz
  gcongr
  · exact (Complex.re_le_norm _).trans hz
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.exp R * H) _) (by simp)
  intro x hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  have h : ‖x • z‖ ≤ R := by
    rw [norm_smul, Real.norm_of_nonneg hx.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans hz
  rw [norm_mul, Complex.norm_exp]
  gcongr
  · exact (Complex.re_le_norm _).trans (by rwa [norm_neg])
  · exact hp _ h

lemma weighted {P : ℂ[X]} {R H T tiny : ℝ} (hr : 1 ≤ R)
    (hp : ∀ z : ℂ, ‖z‖ ≤ R → ‖P.eval z‖ ≤ H)
    {M : ℕ} (hM : P.natDegree < M) {z t : J → ℂ}
    (hz : ∀ j, ‖z j‖ ≤ R) (ht : ∀ j, ‖t j‖ ≤ T)
    (bad : ‖∑ j, t j * Complex.exp (z j)‖ ≤ tiny) :
    ‖∑ j, t j * (sumIDeriv P).eval (z j)‖ ≤ cost (Fintype.card J) M H R T tiny := by
  apply le_trans (norm_le_insert' _ ((∑ j, t j * Complex.exp (z j)) * (sumIDeriv P).eval 0))
  apply add_le_add
  · rw [norm_mul]
    exact mul_le_mul bad (norm_at_zero hr hp hM) (norm_nonneg _) ((norm_nonneg _).trans bad)
  · rw [Finset.sum_mul, ← sum_sub_distrib, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [mul_assoc, ← mul_sub, norm_mul]
    exact mul_le_mul (ht j) (err_at hp (hz j)) (norm_nonneg _) ((norm_nonneg _).trans (ht j))

lemma auxPoly_norm {R : ℝ} (hr : 1 ≤ R) (hd : 0 < D)
    (f : qbar →+* ℂ) (h : ∀ a ∈ S, ‖f a‖ ≤ R)
    {r M : ℕ} (hm : S.card * L + r ≤ M)
    (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖((auxPoly S D L r).map f).eval z‖ ≤ (D * (2*R)) ^ M := by
  apply le_trans _ (pow_le_pow_right₀ (by
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd)
      (by linarith)) hm)
  rw [pow_add, mul_comm S.card, pow_mul, ← prod_const]
  unfold auxPoly basePoly
  simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow, map_C,
    Polynomial.map_sub, map_X, eval_mul, eval_prod, eval_pow, eval_C, eval_sub, eval_X,
    norm_mul, norm_prod, norm_pow]
  simp only [map_natCast, Complex.norm_natCast]
  gcongr with a ha
  · exact (norm_sub_le _ _).trans (by linarith [h a ha])
  · linarith

lemma auxPoly_degree (r : ℕ) :
    (auxPoly S D L r).natDegree ≤ S.card * L + r := by
  apply natDegree_mul_le.trans
  apply add_le_add basePoly_degree
  rw [natDegree_pow]
  refine (Nat.mul_le_mul_left r (natDegree_C_mul_le _ _)).trans ?_
  rw [natDegree_X, mul_one]

/-- All-conjugates lower bound. -/
lemma absurd_small {R T tiny : ℝ} (hr : 1 ≤ R) (hd : 0 < D)
    (small : Small (Fintype.card J) D L R T tiny)
    (μ t : J → qbar)
    (uniq : ∃ j, t j ≠ 0 ∧ ∀ k, t k ≠ 0 → μ k = μ j → k = j)
    (intμ : ∀ j, IsIntegral ℤ ((D:qbar) * μ j))
    (intt : ∀ j, IsIntegral ℤ (t j))
    (refμ : ∀ σ : GQ, ∀ j, ‖σ (μ j)‖ ≤ R)
    (reft : ∀ σ : GQ, ∀ j, ‖σ (t j)‖ ≤ T)
    (bad : ∀ σ : GQ, ‖∑ j, (σ (t j) : ℂ) * Complex.exp (σ (μ j))‖ ≤ tiny) :
    False := by
  classical
  let S := univ.image μ
  have mem j : μ j ∈ S := mem_image_of_mem _ (mem_univ j)
  have hs : S.card ≤ Fintype.card J := card_image_le.trans card_univ.le
  obtain ⟨r,hrr,ne⟩ := nonvanish mem uniq hd L
  apply div_ne_zero ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L))
  apply Shared.zero_of_conjugates_small
  · rw [Finset.sum_div]
    apply IsIntegral.sum
    intro j _
    rw [mul_div_assoc]
    apply (intt j).mul
    refine integral_entry ?_ (mem j) _ _
    simpa [S] using intμ
  intro σ
  let f := qbar.val.toRingHom.comp σ.toAlgHom.toRingHom
  have hm : S.card * L + r < (Fintype.card J + 1) * (L+1) := by
    rw [mul_add, mul_one]
    exact add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ_of_le hs))
      (hrr.trans_le (Nat.le_succ_of_le hs))
  change ‖f _‖ < 1
  rw [map_div₀, map_natCast, norm_div, Complex.norm_natCast, div_lt_one
    (Nat.cast_pos.mpr (Nat.factorial_pos L)), map_sum]
  simp_rw [map_mul, ← eval_map_apply, ← sumIDeriv_map]
  refine lt_of_le_of_lt (weighted hr (auxPoly_norm hr hd f ?_ hm.le)
    (lt_of_le_of_lt (natDegree_map_le.trans (auxPoly_degree r)) hm)
    (refμ σ) (reft σ) (bad σ)) small
  intro a ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp ha
  exact refμ σ j

end OAI.NumberTheory.Transcendence.Exponential.ME.LW
/-! # Lindemann–Weierstrass

A fixed-exponent lower bound for linear forms in exponentials with
coefficients of bounded degree, exponential in their log height.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Finset Filter

namespace LW

variable {I : Type} [Fintype I] {K : ℕ}

lemma expand (g : Fin K → GQ) (a c : I → qbar) (σ : GQ) :
    form (node g a) (weight g c) σ = ∏ l, form a c (σ * g l) := by
  unfold form
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [weight, node, map_prod, map_sum, IntermediateField.coe_sum,
    IntermediateField.coe_prod, Complex.exp_sum, prod_mul_distrib]
  rfl

lemma unique (g : Fin K → GQ) {a c : I → qbar} (ha : Function.Injective a)
    (hc : ∃ i, c i ≠ 0) :
    ∃ j, weight g c j ≠ 0 ∧
      ∀ k, weight g c k ≠ 0 → node g a k = node g a j → k = j := by
  classical
  let S := univ.filter fun i => c i ≠ 0
  have hs : S.Nonempty := by simpa [S, Finset.Nonempty]
  have wt j : weight g c j ≠ 0 ↔ ∀ l, j l ∈ S := by
    simp [weight, prod_ne_zero_iff, S]
  let f : qbar →+ Lex (ℝ × ℝ) :=
    { toFun := fun z => toLex ((z:ℂ).re, (z:ℂ).im)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Complex.ext (congrArg (Prod.fst ∘ ofLex) h)
      (congrArg (Prod.snd ∘ ofLex) h))
  choose j hj best using fun l => exists_max_image S (fun i => f (g l (a i))) hs
  refine ⟨j, (wt j).mpr hj, fun k hk e => ?_⟩
  replace e := congrArg f e
  rw [node, node, map_sum, map_sum, sum_eq_sum_iff_of_le
    (fun l _ => best l _ ((wt k).mp hk l))] at e
  exact funext fun l => ha ((g l).injective (inj (e l (mem_univ _))))

lemma symm_bound (g : Fin K → GQ) {a c : I → qbar} {B T ε : ℝ} {D L : ℕ}
    (hb : 1 ≤ B) (ht : 0 ≤ T) (hd : 0 < D)
    (ha : Function.Injective a)
    (inta : ∀ i, IsIntegral ℤ ((D:qbar) * a i))
    (refa : ∀ i, ∀ σ : GQ, ‖σ (a i)‖ ≤ B)
    (intc : ∀ i, IsIntegral ℤ (c i))
    (refc : ∀ i, ∀ σ : GQ, ‖σ (c i)‖ ≤ T)
    (hc : ∃ i, c i ≠ 0)
    (hit : ∀ σ : GQ, ∃ l, ‖form a c (σ * g l)‖ ≤ ε)
    (small : Small ((Fintype.card I)^K) D L (1 + K*B) (T^K)
      (ε * (crude (Fintype.card I) B T)^K)) :
    False := by
  have card : Fintype.card (Fin K → I) = (Fintype.card I)^K := by
    simp
  apply absurd_small (le_add_of_nonneg_right (by positivity)) hd (card.symm ▸ small)
    (node g a) (weight g c) (unique g ha hc)
  · intro j
    rw [node, Finset.mul_sum]
    apply IsIntegral.sum
    intro l _
    exact (by simpa only [map_mul, map_natCast] using (inta (j l)).map (g l))
  · intro j
    exact IsIntegral.prod _ fun l _ => (intc _).map (g l)
  · intro σ j
    rw [node, map_sum]
    apply le_trans (norm_sum_le_of_le _ (n := fun _ => B) _)
    · simp
    · exact fun l _ => refa _ (σ * g l)
  · intro σ j
    rw [weight, map_prod, norm_prod]
    apply le_trans (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun l _ => refc (j l) (σ * g l)))
    simp
  · intro σ
    change ‖form _ _ _‖ ≤ _
    obtain ⟨l,hl⟩ := hit σ
    rw [expand, norm_prod, ← mul_prod_erase _ _ (mem_univ l)]
    refine mul_le_mul hl ?_ (by positivity) ((norm_nonneg _).trans hl)
    apply le_trans (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (g := fun _ => crude (Fintype.card I) B T) _)
    · rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (Nat.sub_le _ _)
    · intro k _
      unfold form crude
      apply le_trans (norm_sum_le_of_le _ (n := fun _ => T * Real.exp B) _)
      · simp
      · intro i _
        rw [norm_mul, Complex.norm_exp]
        exact mul_le_mul (refc i _) (Real.exp_le_exp.mpr
          ((Complex.re_le_norm _).trans (refa i _))) (Real.exp_pos _).le ht

lemma joint_den {d : ℕ} {A : ℝ} {a : I → qbar} (h : ∀ i, HouseDen (a i) d A) :
    ∃ D : ℕ, 0 < D ∧ (D:ℝ) ≤ A^(Fintype.card I) ∧ ∀ i, IsIntegral ℤ ((D:qbar) * a i) := by
  choose m hm hm' hi using fun i => (h i).den
  refine ⟨∏ i, m i, prod_pos (fun i _ => hm i), ?_, fun i => ?_⟩
  · rw [Nat.cast_prod]
    simpa using Finset.prod_le_prod (fun i _ => by positivity) (fun i (_ : i ∈ univ) => hm' i)
  · obtain ⟨n,e⟩ := dvd_prod_of_mem m (mem_univ i)
    rw [e, mul_comm (m i), Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast _).mul (hi i)

lemma fixed_bound {a c : I → qbar} {d D L : ℕ} {B A ε : ℝ}
    (hb : 1 ≤ B) (hd : 0 < D)
    (ha : Function.Injective a)
    (ba : ∀ i, HouseDen (a i) d B)
    (inta : ∀ i, IsIntegral ℤ ((D:qbar) * a i))
    (bc : ∀ i, HouseDen (c i) d A)
    (hc : ∃ i, c i ≠ 0)
    (small : Inequality (Fintype.card I)
      (d^(Fintype.card (I ⊕ I))) D L B A ε) :
    ε ≤ ‖∑ i, (c i : ℂ) * Complex.exp (a i)‖ := by
  obtain ⟨g,hg⟩ := Shared.exists_galois_list (Sum.elim a c)
    (d^(Fintype.card (I ⊕ I))) (by
      rw [← card_univ, ← prod_const]
      apply Finset.prod_le_prod'
      rintro (i|i) _
      · exact (ba i).degree
      · exact (bc i).degree)
  obtain ⟨m,hm,bm,int⟩ := joint_den bc
  obtain ⟨i,hi⟩ := hc
  have : 1 ≤ A := (bc i).one_le
  by_contra! bad
  refine symm_bound g hb ?_ hd ha inta (fun i => (ba i).house)
    (c := fun i => m * c i) int ?_ ?_ ?_ small
  · positivity
  · intro j σ
    rw [map_mul, map_natCast, norm_mul, Param.norm_qbar_natCast]
    exact mul_le_mul bm ((bc j).house σ) (norm_nonneg _) (by positivity)
  · exact ⟨i, mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hi⟩
  · intro σ
    obtain ⟨l,hl⟩ := hg σ.symm
    refine ⟨l, ?_⟩
    have fix j : (σ * g l) (Sum.elim a c j) = Sum.elim a c j :=
      (congrArg σ (hl j).symm).trans (σ.apply_symm_apply _)
    have fixa j : (σ * g l) (a j) = a j := fix (.inl j)
    have fixc j : (σ * g l) (c j) = c j := fix (.inr j)
    simp only [form, fixa, map_mul, map_natCast, fixc, IntermediateField.coe_mul,
      show ((m:qbar):ℂ) = m from map_natCast qbar.val _, mul_assoc,
      ← Finset.mul_sum, norm_mul, Complex.norm_natCast]
    exact mul_le_mul bm bad.le (norm_nonneg _) (by positivity)

lemma finite_bounds (a : I → qbar) :
    ∃ d : ℕ, ∃ H : ℝ, 0 ≤ H ∧
      (∀ i, (minpoly ℚ (a i)).natDegree ≤ d) ∧ (∀ i, Arith.height (a i) ≤ H) := by
  obtain ⟨d,hd⟩ := (Set.finite_range fun i => (minpoly ℚ (a i)).natDegree).bddAbove
  obtain ⟨H,hH⟩ := (Set.finite_range fun i => Arith.height (a i)).bddAbove
  exact ⟨d, max H 0, le_max_right .., fun i => hd (Set.mem_range_self i),
    fun i => le_max_of_le_left (hH (Set.mem_range_self i))⟩

end LW

theorem LWSeparation.assemblyStep (height : HeightInput) (est : LWEstimates) :
    LWSeparation := by
  intro I _ a ha n
  cases isEmpty_or_nonempty I with
  | inl _ => exact ⟨1, one_pos, fun _ _ _ _ _ ⟨i,_⟩ => isEmptyElim i⟩
  | inr _ =>
    obtain ⟨d', H, hH, deg, lev⟩ := LW.finite_bounds a
    let d := d' + n + 1
    have hd : 0 < d := Nat.succ_pos _
    let B := Real.exp ((d+1 : ℝ) * H)
    have hb : 1 ≤ B := Real.one_le_exp_iff.mpr (by positivity)
    have ba i : HouseDen (a i) d B := height.bound _ _ ((deg i).trans (by omega)) _ (lev i)
    obtain ⟨D,hD,_,int⟩ := LW.joint_den ba
    obtain ⟨C,hC,h⟩ := Param.select
      (est (Fintype.card I) (d^(Fintype.card (I ⊕ I))) D d Fintype.card_pos
        (pow_pos hd _) hD hd B hb) 1
    refine ⟨C, hC, fun h' hh c hdeg hlev hc => ?_⟩
    obtain ⟨p, small, lev', le⟩ := h h' hh
    rw [mul_one] at le
    exact le.trans (LW.fixed_bound hb hD ha ba int (fun i =>
      height.bound _ _ ((hdeg i).trans (by omega)) _ ((hlev i).trans lev')) hc small)

theorem LindemannWeierstrass.assemblyStep (sep : LWSeparation) :
    LindemannWeierstrass := by
  apply linearIndependent_iff'.mpr
  intro s g h i hi
  by_contra ne
  obtain ⟨d,H,hH,deg,lev⟩ := LW.finite_bounds (fun j : s => g j)
  obtain ⟨C,_,bound⟩ := sep s Subtype.val Subtype.val_injective d
  have le := bound H hH _ deg lev ⟨⟨i,hi⟩,ne⟩
  rw [← s.sum_attach] at h
  change _ ≤ ‖∑ j ∈ s.attach, g j • Complex.exp (j : qbar)‖ at le
  rw [h, norm_zero] at le
  exact (Real.exp_pos _).not_ge le

end OAI.NumberTheory.Transcendence.Exponential.ME
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Exponential_ME_Estimates
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter Param

private lemma iterated {P : Param → Prop}
    (h : ∀ᶠ z : ℕ in atTop, ∀ᶠ m : ℕ in atTop, P (z,m)) :
    ∀ᶠ p in large, P p := h

private theorem ec60404_4710_1_132 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec60404_4710_1_136 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false

private theorem ec60404_4710_1_146 :
    @AddLeftMono Real (@AddZero.toAdd Real (@AddZeroClass.toAddZero Real (@AddMonoid.toAddZeroClass Real (@AddCommMonoid.toAddMonoid Real Real.instAddCommMonoid)))) (@Preorder.toLE Real Real.instPreorder) :=
  @IsOrderedAddMonoid.toAddLeftMono Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid

private theorem ec60404_4710_1_158 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec60404_4710_1_132 (nat_lit 0)

private theorem ec60404_4710_1_159 :
    ∀ {p : Nat → Prop} (events : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_4710_1_51), (∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec60404_4710_1_51 events i → p i) → @Filter.Eventually Nat p ec60404_4710_1_51 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.enter Nat ec60404_4710_1_51

private theorem ec60404_4710_1_176 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec60404_4710_1_136 (nat_lit 0)

private theorem ec60404_4710_1_178 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec60404_4710_1_51 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec60404_4710_1_51

private theorem ec60404_4710_1_222 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec60404_4710_1_176 (nat_lit 1)

private theorem ec60404_4710_1_223 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec60404_4710_1_158 (nat_lit 1)

private theorem ec60404_4710_1_227 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec60404_4710_1_158 (nat_lit 64)

private theorem ec60404_4710_1_237 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  ec60404_4710_1_132 (nat_lit 1) (nat_lit 0)

private theorem ec60404_4710_1_238 :
    ∀ (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec60404_4710_1_143 n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec60404_4710_1_143) n) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec60404_4710_1_143

private theorem ec60404_4710_1_239 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec60404_4710_1_220 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec60404_4710_1_220) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec60404_4710_1_220) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec60404_4710_1_220

private theorem ec60404_4710_1_252 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec60404_4710_1_220) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec60404_4710_1_220 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec60404_4710_1_220

private theorem ec60404_4710_1_261 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) ec60404_4710_1_172) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_172 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1352) ec60404_4710_1_172

private theorem ec60404_4710_1_263 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_274 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_175 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_276 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s ec60404_4710_1_148 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_281 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_175 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_299 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) ec60404_4710_1_172) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 1352) ec60404_4710_1_172 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1352) ec60404_4710_1_172

private theorem ec60404_4710_1_315 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec60404_4710_1_148 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_317 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) ec60404_4710_1_172) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_172 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1352) ec60404_4710_1_172

private theorem ec60404_4710_1_322 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) ec60404_4710_1_172) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1352) ec60404_4710_1_172

private theorem ec60404_4710_1_323 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 s ec60404_4710_1_175 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_328 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_4710_1_175) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec60404_4710_1_175 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec60404_4710_1_175

private theorem ec60404_4710_1_336 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_348 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) ec60404_4710_1_172), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 s ec60404_4710_1_172 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1352) ec60404_4710_1_172

private theorem ec60404_4710_1_349 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_352 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_4710_1_148) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec60404_4710_1_148

private theorem ec60404_4710_1_431 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_4710_1_273) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12582916) ec60404_4710_1_273 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12582916) ec60404_4710_1_273

private theorem ec60404_4710_1_432 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_4710_1_273) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_273 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12582916) ec60404_4710_1_273

private theorem ec60404_4710_1_433 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_4710_1_273) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12582916) ec60404_4710_1_273

private theorem ec60404_4710_1_494 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec60404_4710_1_393 b → @LT.lt Real Real.instLT b c → @LT.lt Real Real.instLT ec60404_4710_1_393 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec60404_4710_1_393

private theorem ec60404_4710_1_504 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_4710_1_273) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_273 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12582916) ec60404_4710_1_273

private theorem ec60404_4710_1_520 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_4710_1_273), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 s ec60404_4710_1_273 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12582916) ec60404_4710_1_273

private theorem ec60404_4710_1_532 :
    ∀ (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_373 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_373 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_373))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_373 → @LE.le Real Real.instLE ec60404_4710_1_373 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec60404_4710_1_373

private theorem ec60404_4710_1_547 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_593 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s ec60404_4710_1_449 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_643 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_449 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_654 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 83888720) ec60404_4710_1_449 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_659 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_4710_1_449) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_449 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83888720) ec60404_4710_1_449

private theorem ec60404_4710_1_700 :
    @LE.le Real Real.instLE ec60404_4710_1_364 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec60404_4710_1_364 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec60404_4710_1_709 :
    ∀ (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec60404_4710_1_232) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec60404_4710_1_232)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec60404_4710_1_222 ec60404_4710_1_232

private theorem ec60404_4710_1_1139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Inv.inv Real Real.instInv ec60404_4710_1_961) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 1) (nat_lit 4) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec60404_4710_1_961 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4))

private theorem ec60404_4710_1_1268 :
    @LE.le Real Real.instLE ec60404_4710_1_1249 ec60404_4710_1_1249 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec60404_4710_1_1249

private theorem ec60404_4710_1_1276 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec60404_4710_1_980) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec60404_4710_1_232)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec60404_4710_1_980 ec60404_4710_1_232 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec60404_4710_1_1301 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec60404_4710_1_1249 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec60404_4710_1_1249) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec60404_4710_1_1249) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec60404_4710_1_1249 (nat_lit 1048576)

private theorem ec60404_4710_1_1305 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1249 → @LT.lt Real Real.instLT ec60404_4710_1_1249 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1249

private theorem ec60404_4710_1_1306 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec60404_4710_1_1249 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec60404_4710_1_1249 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec60404_4710_1_1249

private theorem ec60404_4710_1_1307 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec60404_4710_1_1249 n x → @LT.lt Real Real.instLT ec60404_4710_1_1249 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec60404_4710_1_1249

private theorem ec60404_4710_1_1329 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_365 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_365 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec60404_4710_1_365 ec60404_4710_1_232 Bool.false (nat_lit 1) ec60404_4710_1_252)

private theorem ec60404_4710_1_1548 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402 ec60404_4710_1_148 ec60404_4710_1_1402 :=
  ec60404_4710_1_276 ec60404_4710_1_1402

private theorem ec60404_4710_1_1555 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_148 d) :=
  ec60404_4710_1_352 ec60404_4710_1_1402

private theorem ec60404_4710_1_1557 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_148 d) :=
  ec60404_4710_1_349 ec60404_4710_1_1402

private theorem ec60404_4710_1_1598 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_214 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464

private theorem ec60404_4710_1_1601 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_168 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421

private theorem ec60404_4710_1_1602 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_168 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421

private theorem ec60404_4710_1_1608 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 ec60404_4710_1_214 ec60404_4710_1_1464 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464

private theorem ec60404_4710_1_1611 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_214 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464

private theorem ec60404_4710_1_1615 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 ec60404_4710_1_1429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 ec60404_4710_1_1429) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_172 d) :=
  ec60404_4710_1_317 ec60404_4710_1_1429

private theorem ec60404_4710_1_1617 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 ec60404_4710_1_168 ec60404_4710_1_1421 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421

private theorem ec60404_4710_1_1618 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 ec60404_4710_1_1429 ec60404_4710_1_172 ec60404_4710_1_1429 :=
  ec60404_4710_1_348 ec60404_4710_1_1429

private theorem ec60404_4710_1_1619 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 ec60404_4710_1_1429 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 ec60404_4710_1_1429) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_172 d) :=
  ec60404_4710_1_261 ec60404_4710_1_1429

private theorem ec60404_4710_1_1621 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1603 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1603 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec60404_4710_1_1603 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_4710_1_1603

private theorem ec60404_4710_1_1635 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1614 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1614 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec60404_4710_1_1614

private theorem ec60404_4710_1_1636 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec60404_4710_1_1603 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec60404_4710_1_1603 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec60404_4710_1_1603

private theorem ec60404_4710_1_1645 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1603 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1603 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_1603

private theorem ec60404_4710_1_1672 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1614 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_1614 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_1614

private theorem ec60404_4710_1_1863 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 ec60404_4710_1_1679 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 ec60404_4710_1_1679) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_175 d) :=
  ec60404_4710_1_281 ec60404_4710_1_1679

private theorem ec60404_4710_1_1866 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 ec60404_4710_1_1679 ec60404_4710_1_175 ec60404_4710_1_1679 :=
  ec60404_4710_1_323 ec60404_4710_1_1679

private theorem ec60404_4710_1_1888 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 ec60404_4710_1_1679 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 ec60404_4710_1_1679) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_175 d) :=
  ec60404_4710_1_274 ec60404_4710_1_1679

private theorem ec60404_4710_1_2047 :
    @LE.le Real Real.instLE ec60404_4710_1_403 ec60404_4710_1_980 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_4710_1_980 ec60404_4710_1_403 ec60404_4710_1_1276

private theorem ec60404_4710_1_2471 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 ec60404_4710_1_2307 ec60404_4710_1_273 ec60404_4710_1_2307 :=
  ec60404_4710_1_520 ec60404_4710_1_2307

private theorem ec60404_4710_1_2480 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 ec60404_4710_1_2307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 ec60404_4710_1_2307) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_273 d) :=
  ec60404_4710_1_432 ec60404_4710_1_2307

private theorem ec60404_4710_1_2484 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 ec60404_4710_1_2307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_4710_1_273 ec60404_4710_1_2307) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_273 d) :=
  ec60404_4710_1_504 ec60404_4710_1_2307

private theorem ec60404_4710_1_2501 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 ec60404_4710_1_2307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 ec60404_4710_1_2307 d t :=
  ec60404_4710_1_433 ec60404_4710_1_2307

private theorem ec60404_4710_1_2506 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_2493 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_2493 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_2493

private theorem ec60404_4710_1_2508 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_2493 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_4710_1_2493 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec60404_4710_1_2493 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec60404_4710_1_2493

private theorem ec60404_4710_1_2989 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_4710_1_148 ec60404_4710_1_1402 ec60404_4710_1_79 ec60404_4710_1_648 :=
  ec60404_4710_1_336 ec60404_4710_1_1402 ec60404_4710_1_79 ec60404_4710_1_980 ec60404_4710_1_648 ec60404_4710_1_1548

private theorem ec60404_4710_1_3090 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec60404_4710_1_172 ec60404_4710_1_1429 ec60404_4710_1_19 ec60404_4710_1_677 :=
  ec60404_4710_1_322 ec60404_4710_1_1429 ec60404_4710_1_19 ec60404_4710_1_1001 ec60404_4710_1_677 ec60404_4710_1_1618

private theorem ec60404_4710_1_3093 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 ec60404_4710_1_0 ec60404_4710_1_637 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 ec60404_4710_1_0 ec60404_4710_1_1001 ec60404_4710_1_637 ec60404_4710_1_1608

private theorem ec60404_4710_1_3096 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 ec60404_4710_1_116 ec60404_4710_1_631 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 ec60404_4710_1_116 ec60404_4710_1_1001 ec60404_4710_1_631 ec60404_4710_1_1617

private theorem ec60404_4710_1_3404 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 ec60404_4710_1_1679 ec60404_4710_1_100 ec60404_4710_1_587 :=
  ec60404_4710_1_263 ec60404_4710_1_1679 ec60404_4710_1_100 ec60404_4710_1_1249 ec60404_4710_1_587 ec60404_4710_1_1866

private theorem ec60404_4710_1_3652 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec60404_4710_1_172 ec60404_4710_1_1429) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_172 (nat_lit 1)) :=
  ec60404_4710_1_1615 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec60404_4710_1_3090

private theorem ec60404_4710_1_3942 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 ec60404_4710_1_2307 ec60404_4710_1_221 ec60404_4710_1_1368 :=
  ec60404_4710_1_2501 ec60404_4710_1_221 ec60404_4710_1_1249 ec60404_4710_1_1368 ec60404_4710_1_2471

private theorem ec60404_4710_1_4325 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_4710_1_273 ec60404_4710_1_2307 ec60404_4710_1_36 ec60404_4710_1_544 :=
  ec60404_4710_1_2501 ec60404_4710_1_36 ec60404_4710_1_980 ec60404_4710_1_544 ec60404_4710_1_3942

private theorem ec60404_4710_1_4703 :
    @LT.lt Real Real.instLT ec60404_4710_1_1091 ec60404_4710_1_357 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec60404_4710_1_214 ec60404_4710_1_1464 (Nat.add ec60404_4710_1_570 ec60404_4710_1_429) ec60404_4710_1_1091 ec60404_4710_1_357 (Nat.mul (nat_lit 10) ec60404_4710_1_465) (Nat.mul (nat_lit 7) ec60404_4710_1_347) (ec60404_4710_1_1635 ec60404_4710_1_1001 ec60404_4710_1_465 (nat_lit 10) (ec60404_4710_1_1598 ec60404_4710_1_0 ec60404_4710_1_1001 ec60404_4710_1_637 ec60404_4710_1_1608)) (ec60404_4710_1_1672 ec60404_4710_1_232 ec60404_4710_1_347 (nat_lit 7) (ec60404_4710_1_1611 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec60404_4710_1_3093)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_4710_1_1614 ec60404_4710_1_1082 ec60404_4710_1_395 ec60404_4710_1_570 ec60404_4710_1_429 (ec60404_4710_1_1672 ec60404_4710_1_1001 ec60404_4710_1_486 (nat_lit 100) (ec60404_4710_1_1611 ec60404_4710_1_0 ec60404_4710_1_1001 ec60404_4710_1_637 ec60404_4710_1_1608)) (ec60404_4710_1_1635 ec60404_4710_1_232 ec60404_4710_1_279 (nat_lit 70) (ec60404_4710_1_1598 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec60404_4710_1_3093)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec60404_4710_1_4710 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_980 :=
  ec60404_4710_1_315 ec60404_4710_1_1402 ec60404_4710_1_1302 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_980 (nat_lit 0) ec60404_4710_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec60404_4710_1_1551) (ec60404_4710_1_1555 ec60404_4710_1_79 ec60404_4710_1_980 ec60404_4710_1_648 ec60404_4710_1_1548) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec60404_4710_1_1551 ec60404_4710_1_713 ec60404_4710_1_957 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec60404_4710_1_1551 ec60404_4710_1_450 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_4710_1_1551 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_285 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec60404_4710_1_1551) (ec60404_4710_1_1557 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec60404_4710_1_2989) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec60404_4710_1_1551 ec60404_4710_1_403 ec60404_4710_1_980 ec60404_4710_1_482 ec60404_4710_1_413 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_1551 ec60404_4710_1_232 ec60404_4710_1_329 (nat_lit 2) (ec60404_4710_1_1555 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec60404_4710_1_2989)) (ec60404_4710_1_1557 ec60404_4710_1_79 ec60404_4710_1_980 ec60404_4710_1_648 ec60404_4710_1_1548) ec60404_4710_1_1276))

private theorem ec60404_4710_1_4718 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec60404_4710_1_168 ec60404_4710_1_1421 (Nat.add ec60404_4710_1_696 ec60404_4710_1_1016) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1001 (nat_lit 0) (ec60404_4710_1_249 ec60404_4710_1_116) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec60404_4710_1_1599) (ec60404_4710_1_1601 ec60404_4710_1_116 ec60404_4710_1_1001 ec60404_4710_1_631 ec60404_4710_1_1617) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec60404_4710_1_1599 ec60404_4710_1_696 ec60404_4710_1_1016 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec60404_4710_1_1599 ec60404_4710_1_462 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec60404_4710_1_1599 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_272 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec60404_4710_1_1599) (ec60404_4710_1_1602 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec60404_4710_1_3096) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_4710_1_1599 ec60404_4710_1_375 ec60404_4710_1_1082 ec60404_4710_1_506 ec60404_4710_1_563 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_1599 ec60404_4710_1_232 ec60404_4710_1_280 (nat_lit 69) (ec60404_4710_1_1601 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec60404_4710_1_3096)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec60404_4710_1_1599 ec60404_4710_1_1001 ec60404_4710_1_457 (nat_lit 100) (ec60404_4710_1_1602 ec60404_4710_1_116 ec60404_4710_1_1001 ec60404_4710_1_631 ec60404_4710_1_1617)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

private theorem ec60404_4710_1_4746 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1249 :=
  ec60404_4710_1_328 ec60404_4710_1_1679 ec60404_4710_1_1297 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1249 (nat_lit 0) ec60404_4710_1_439 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec60404_4710_1_1873) (ec60404_4710_1_1863 ec60404_4710_1_100 ec60404_4710_1_1249 ec60404_4710_1_587 ec60404_4710_1_1866) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec60404_4710_1_1873 ec60404_4710_1_703 ec60404_4710_1_969 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec60404_4710_1_1873 ec60404_4710_1_410 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_4710_1_1873 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_344 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec60404_4710_1_1873) (ec60404_4710_1_1888 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec60404_4710_1_3404) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec60404_4710_1_1873 ec60404_4710_1_379 ec60404_4710_1_1249 ec60404_4710_1_416 ec60404_4710_1_418 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_4710_1_1873 ec60404_4710_1_232 ec60404_4710_1_271 (nat_lit 1048576) (ec60404_4710_1_1863 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec60404_4710_1_3404)) (ec60404_4710_1_1888 ec60404_4710_1_100 ec60404_4710_1_1249 ec60404_4710_1_587 ec60404_4710_1_1866) (ec60404_4710_1_1301 ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec60404_4710_1_1249 ec60404_4710_1_378 ec60404_4710_1_1028 ec60404_4710_1_1268)).1))

private theorem ec60404_4710_1_4747 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1249 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1249 ec60404_4710_1_4746

private theorem ec60404_4710_1_4749 :
    @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec60404_4710_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) ec60404_4710_1_1001) :=
  ec60404_4710_1_709 ec60404_4710_1_1001 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec60404_4710_1_299 ec60404_4710_1_1429 ec60404_4710_1_1413 ec60404_4710_1_232 ec60404_4710_1_1059 ec60404_4710_1_320 ec60404_4710_1_650 ec60404_4710_1_3652 (ec60404_4710_1_1645 ec60404_4710_1_1001 ec60404_4710_1_479 (nat_lit 2) (ec60404_4710_1_1619 ec60404_4710_1_19 ec60404_4710_1_1001 ec60404_4710_1_677 ec60404_4710_1_1618)) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec60404_4710_1_1603 ec60404_4710_1_1092 ec60404_4710_1_708 Bool.true Bool.true (ec60404_4710_1_1636 ec60404_4710_1_1011 Bool.true (nat_lit 1) (ec60404_4710_1_1621 ec60404_4710_1_375 ec60404_4710_1_1082 ec60404_4710_1_476 ec60404_4710_1_688 (ec60404_4710_1_1645 ec60404_4710_1_232 ec60404_4710_1_314 (nat_lit 69) (ec60404_4710_1_1619 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec60404_4710_1_3090)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec60404_4710_1_1603 ec60404_4710_1_1001 ec60404_4710_1_445 (nat_lit 100) (ec60404_4710_1_1615 ec60404_4710_1_19 ec60404_4710_1_1001 ec60404_4710_1_677 ec60404_4710_1_1618)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec60404_4710_1_1636 ec60404_4710_1_467 Bool.true (nat_lit 37) (ec60404_4710_1_1621 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_320 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec60404_4710_1_1603) ec60404_4710_1_3652 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec60404_4710_1_4895 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_199 ec60404_4710_1_1465 ec60404_4710_1_1616) (ec60404_4710_1_199 (ec60404_4710_1_3035 j D R) (ec60404_4710_1_3136 j D R))) (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_3293 j D R) (ec60404_4710_1_3348 j D R)) ec60404_4710_1_152)) z :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ genericMarker.1.2.1.1.1.1

private theorem ec60404_4710_1_4933 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_199 ec60404_4710_1_1465 ec60404_4710_1_1616) (ec60404_4710_1_199 (ec60404_4710_1_3035 j D R) (ec60404_4710_1_3136 j D R))) z :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ (ec60404_4710_1_4895 j D R z genericMarker).1

private theorem ec60404_4710_1_4949 :
    ∀ (z : Nat), @LE.le Real Real.instLE (ec60404_4710_1_4944 z) (ec60404_4710_1_4944 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec60404_4710_1_4944 z)

private theorem ec60404_4710_1_4957 :
    ∀ (z : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4928 z) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4928 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4928 z)

private theorem ec60404_4710_1_4959 :
    ∀ (z : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_4928 z) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4928 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_4928 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (z : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_4928 z)).2.1

private theorem ec60404_4710_1_4960 :
    ∀ (z : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4944 z) → @LT.lt Real Real.instLT (ec60404_4710_1_4944 z) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4944 z)

private theorem ec60404_4710_1_4961 :
    ∀ (z : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec60404_4710_1_4944 z) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec60404_4710_1_4944 z)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec60404_4710_1_4944 z)) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec60404_4710_1_4944 z) (nat_lit 1048576)

private theorem ec60404_4710_1_4962 :
    ∀ (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4944 z) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4944 z) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec60404_4710_1_4944 z)

private theorem ec60404_4710_1_4965 :
    ∀ (z n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4944 z) n x → @LT.lt Real Real.instLT (ec60404_4710_1_4944 z) x :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec60404_4710_1_4944 z)

private theorem ec60404_4710_1_4966 :
    ∀ (z : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_111 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (z : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_111 z)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules z).1

private theorem ec60404_4710_1_4970 :
    ∀ (z : Nat), (@LE.le Real Real.instLE (ec60404_4710_1_4948 z) ec60404_4710_1_384 → False) → @LT.lt Real Real.instLT ec60404_4710_1_384 (ec60404_4710_1_4948 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec60404_4710_1_4948 z) ec60404_4710_1_384

private theorem ec60404_4710_1_4971 :
    ∀ (z : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_4948 z)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_4710_1_4948 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec60404_4710_1_232)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_4710_1_4948 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec60404_4710_1_232) :=
  fun (z : Nat) ↦ ec60404_4710_1_227 (ec60404_4710_1_4948 z) ec60404_4710_1_232

private theorem ec60404_4710_1_4977 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_4963 z) ec60404_4710_1_175 (ec60404_4710_1_4963 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_323 (ec60404_4710_1_4963 z)

private theorem ec60404_4710_1_4978 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_4963 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_4963 z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_175 d) :=
  fun (z : Nat) ↦ ec60404_4710_1_274 (ec60404_4710_1_4963 z)

private theorem ec60404_4710_1_4979 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_4963 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_4963 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_175 d) :=
  fun (z : Nat) ↦ ec60404_4710_1_281 (ec60404_4710_1_4963 z)

private theorem ec60404_4710_1_5005 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_4989 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_4989 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_449 d) :=
  fun (z : Nat) ↦ ec60404_4710_1_643 (ec60404_4710_1_4989 z)

private theorem ec60404_4710_1_5007 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_4989 z) ec60404_4710_1_449 (ec60404_4710_1_4989 z) :=
  fun (z : Nat) ↦ ec60404_4710_1_593 (ec60404_4710_1_4989 z)

private theorem ec60404_4710_1_5008 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_4989 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_4989 z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_449 d) :=
  fun (z : Nat) ↦ ec60404_4710_1_659 (ec60404_4710_1_4989 z)

private theorem ec60404_4710_1_5010 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_4989 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_4989 z) d t :=
  fun (z : Nat) ↦ ec60404_4710_1_547 (ec60404_4710_1_4989 z)

private theorem ec60404_4710_1_5011 :
    ∀ (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5001 z) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5001 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_5001 z)

private theorem ec60404_4710_1_5012 :
    ∀ (z : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5001 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5001 z) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5001 z) (Nat.add k l) Bool.true :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_5001 z)

private theorem ec60404_4710_1_5017 :
    ∀ (z k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5001 z) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5001 z) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5001 z) (Nat.add k l) (Bool.or s t) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_5001 z)

private theorem ec60404_4710_1_5018 :
    ∀ (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5001 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_5001 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_5001 z)

private theorem ec60404_4710_1_5019 :
    ∀ (z k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5001 z) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_5001 z) (Nat.mul (Nat.succ n) k) s :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_5001 z)

private theorem ec60404_4710_1_5051 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec60404_4710_1_1249 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 z)) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_1306 (nat_lit 2) (ec60404_4710_1_111 z) (@id (ec60404_4710_1_1345 (ec60404_4710_1_111 z)) (@ec60404_4710_1_178 ec60404_4710_1_1465 ec60404_4710_1_1616 z (ec60404_4710_1_4933 j D R z genericMarker).1))

private theorem ec60404_4710_1_5057 :
    ∀ (z : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_4948 z) ec60404_4710_1_384 → @LE.le Real Real.instLE (ec60404_4710_1_4980 z) ec60404_4710_1_1303) → @LT.lt Real Real.instLT ec60404_4710_1_1303 (ec60404_4710_1_4980 z) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_4948 z) ec60404_4710_1_384 → False :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_4948 z) ec60404_4710_1_384) (ec60404_4710_1_4980 z) ec60404_4710_1_1303

private theorem ec60404_4710_1_5092 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec60404_4710_1_1249 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4928 z)) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_1306 (nat_lit 1) (ec60404_4710_1_4928 z) (ec60404_4710_1_5051 j D R z genericMarker)

private theorem ec60404_4710_1_5095 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_4710_1_175 (ec60404_4710_1_4963 z) ec60404_4710_1_100 ec60404_4710_1_1387 :=
  fun (z : Nat) ↦ ec60404_4710_1_263 (ec60404_4710_1_4963 z) ec60404_4710_1_100 (ec60404_4710_1_4944 z) ec60404_4710_1_1387 (ec60404_4710_1_4977 z)

private theorem ec60404_4710_1_5118 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_4989 z) ec60404_4710_1_298 ec60404_4710_1_1846 :=
  fun (z : Nat) ↦ ec60404_4710_1_5010 z ec60404_4710_1_298 (ec60404_4710_1_4980 z) ec60404_4710_1_1846 (ec60404_4710_1_5007 z)

private theorem ec60404_4710_1_5126 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_4989 z) ec60404_4710_1_188 ec60404_4710_1_1093 :=
  fun (z : Nat) ↦ ec60404_4710_1_5010 z ec60404_4710_1_188 ec60404_4710_1_1001 ec60404_4710_1_1093 (ec60404_4710_1_5118 z)

private theorem ec60404_4710_1_5135 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_4989 z) ec60404_4710_1_117 ec60404_4710_1_693 :=
  fun (z : Nat) ↦ ec60404_4710_1_5010 z ec60404_4710_1_117 ec60404_4710_1_364 ec60404_4710_1_693 (ec60404_4710_1_5126 z)

private theorem ec60404_4710_1_5144 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_4710_1_449 (ec60404_4710_1_4989 z)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_449 (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_4710_1_5008 z (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec60404_4710_1_5135 z)

private theorem ec60404_4710_1_5162 :
    ∀ (z : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4944 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4944 z) (ec60404_4710_1_328 (ec60404_4710_1_4963 z) ec60404_4710_1_1297 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_4944 z) (nat_lit 0) ec60404_4710_1_439 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_4976 z)) (ec60404_4710_1_4979 z ec60404_4710_1_100 (ec60404_4710_1_4944 z) ec60404_4710_1_1387 (ec60404_4710_1_4977 z)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_4976 z) ec60404_4710_1_703 ec60404_4710_1_969 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_4976 z) ec60404_4710_1_410 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_4976 z) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_1249 (nat_lit 0) ec60404_4710_1_344 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_4976 z)) (ec60404_4710_1_4978 z (nat_lit 1) ec60404_4710_1_1249 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_4710_1_5095 z)) ec60404_4710_1_4746)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_4976 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_4710_1_1249) (ec60404_4710_1_4944 z) ec60404_4710_1_416 ec60404_4710_1_418 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_4976 z) ec60404_4710_1_1249 ec60404_4710_1_271 (nat_lit 1048576) (ec60404_4710_1_4979 z (nat_lit 1) ec60404_4710_1_1249 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_4710_1_5095 z))) (ec60404_4710_1_4978 z ec60404_4710_1_100 (ec60404_4710_1_4944 z) ec60404_4710_1_1387 (ec60404_4710_1_4977 z)) (ec60404_4710_1_4961 z ec60404_4710_1_1249 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec60404_4710_1_4944 z) ec60404_4710_1_1296 (ec60404_4710_1_4932 z) (ec60404_4710_1_4949 z))).1)))

private theorem ec60404_4710_1_5217 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 m)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast m) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_373)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_532 m).2.2.1

private theorem ec60404_4710_1_5219 :
    ∀ (m : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) m (ec60404_4710_1_923 m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast m) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul m (ec60404_4710_1_923 m)

private theorem ec60404_4710_1_5227 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_5000 z) (ec60404_4710_1_5025 z)) (ec60404_4710_1_199 (ec60404_4710_1_5039 j D R z) (ec60404_4710_1_5056 j D R z))) (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_5027 j D R z) (ec60404_4710_1_5040 j D R z)) ec60404_4710_1_152)) m :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ genericMarker.1.2.1.1.1.1

private theorem ec60404_4710_1_5233 :
    ∀ (m : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_111 m)

private theorem ec60404_4710_1_5244 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_4710_1_373 m) :=
  fun (m : Nat) ↦ (ec60404_4710_1_532 m).2.1 ec60404_4710_1_4710

private theorem ec60404_4710_1_5251 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_4710_1_51 (ec60404_4710_1_180 (ec60404_4710_1_199 (ec60404_4710_1_5000 z) (ec60404_4710_1_5025 z)) (ec60404_4710_1_199 (ec60404_4710_1_5039 j D R z) (ec60404_4710_1_5056 j D R z))) m :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ (ec60404_4710_1_5227 j D R z m genericMarker).1

private theorem ec60404_4710_1_5256 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LE.le Real Real.instLE ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_525))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_525))))))))))))) :=
  fun (m : Nat) ↦ ec60404_4710_1_5233 m ec60404_4710_1_525

private theorem ec60404_4710_1_5295 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5256 m).1

private theorem ec60404_4710_1_5301 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (ec60404_4710_1_995 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_995 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_995 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_995 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LE.le Real Real.instLE (ec60404_4710_1_995 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_995 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_995 m)))))))))))))) :=
  fun (m : Nat) ↦ ec60404_4710_1_5233 m (ec60404_4710_1_995 m)

private theorem ec60404_4710_1_5323 :
    ∀ (m : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec60404_4710_1_5222 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5222 m)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5222 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_4710_1_5222 m))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5222 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec60404_4710_1_5222 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5222 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_4710_1_5222 m))) (@LE.le Real Real.instLE (ec60404_4710_1_5222 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec60404_4710_1_5222 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec60404_4710_1_5222 m)

private theorem ec60404_4710_1_5336 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5231 m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5231 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5231 m)

private theorem ec60404_4710_1_5338 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec60404_4710_1_1249 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_4928 z)) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ ec60404_4710_1_5092 j D R z genericMarker

private theorem ec60404_4710_1_5341 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_995 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5301 m).1

private theorem ec60404_4710_1_5342 :
    ∀ (m : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_111 m) → @LE.le Real Real.instLE (ec60404_4710_1_111 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_4710_1_525 → @LE.le Real Real.instLE ec60404_4710_1_525 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_525))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_525))))))))) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5256 m).2.2.2.2

private theorem ec60404_4710_1_5352 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5231 m) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5231 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5231 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_5231 m)).2.1

private theorem ec60404_4710_1_5370 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_5213 m) (ec60404_4710_1_923 m))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_5213 m) (ec60404_4710_1_923 m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5213 m)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_5213 m) (ec60404_4710_1_923 m)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LE.le Real Real.instLE (ec60404_4710_1_5213 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_4710_1_923 m)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_4710_1_5213 m) (ec60404_4710_1_923 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec60404_4710_1_5213 m) (ec60404_4710_1_923 m)).2

private theorem ec60404_4710_1_5388 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec60404_4710_1_5344 m))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec60404_4710_1_5344 m))) (ec60404_4710_1_5344 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec60404_4710_1_5344 m)

private theorem ec60404_4710_1_5400 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5321 m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5321 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5321 m)

private theorem ec60404_4710_1_5408 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec60404_4710_1_5344 m))) (ec60404_4710_1_5344 m) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5388 m).2

private theorem ec60404_4710_1_5409 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5213 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_995 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_4710_1_5213 m) (ec60404_4710_1_995 m) (ec60404_4710_1_238 m)

private theorem ec60404_4710_1_5421 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5321 m) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5321 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5321 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_4710_1_5321 m)).2.1

private theorem ec60404_4710_1_5440 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5257 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5213 m) (ec60404_4710_1_5257 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LT.lt Real Real.instLT (ec60404_4710_1_5257 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5213 m) (ec60404_4710_1_5257 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5213 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5257 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5213 m) (ec60404_4710_1_5257 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5213 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_5257 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5213 m) (ec60404_4710_1_5257 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5257 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5213 m) (ec60404_4710_1_5257 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LE.le Real Real.instLE (ec60404_4710_1_5257 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5213 m) (ec60404_4710_1_5257 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5213 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5257 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5213 m) (ec60404_4710_1_5257 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5213 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5257 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5213 m) (ec60404_4710_1_5257 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5213 m) → @LE.le Real Real.instLE (ec60404_4710_1_5213 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5213 m) (ec60404_4710_1_5257 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5257 m) → @LE.le Real Real.instLE (ec60404_4710_1_5257 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5213 m) (ec60404_4710_1_5257 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5213 m) (ec60404_4710_1_5257 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5213 m) (ec60404_4710_1_5257 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5213 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5257 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5213 m) (ec60404_4710_1_5257 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5213 m) (ec60404_4710_1_5257 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5213 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5257 m)))))))))))))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_5213 m) (ec60404_4710_1_5257 m)

private theorem ec60404_4710_1_5450 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5224 m) → @LE.le Real Real.instLE (ec60404_4710_1_5224 m) (ec60404_4710_1_5232 m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5232 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5224 m) (ec60404_4710_1_5232 m)

private theorem ec60404_4710_1_5464 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_525)) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5342 m).2.2.2.2.2.2.1

private theorem ec60404_4710_1_5468 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5290 m) ec60404_4710_1_1045) (ec60404_4710_1_5290 m) Bool.false (nat_lit 1) (nat_lit 4) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec60404_4710_1_5290 m) ec60404_4710_1_1045 Bool.false (nat_lit 1) (nat_lit 4) ec60404_4710_1_1139

private theorem ec60404_4710_1_5472 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5232 m) → @LE.le Real Real.instLE (ec60404_4710_1_5232 m) (ec60404_4710_1_5257 m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5257 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5232 m) (ec60404_4710_1_5257 m)

private theorem ec60404_4710_1_5490 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) (ec60404_4710_1_995 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_995 m))) :=
  fun (m : Nat) ↦ (ec60404_4710_1_5301 m).2.2.2.2.2.2.2.2.2.2.1

private theorem ec60404_4710_1_5511 :
    ∀ (m : Nat), @LE.le Real Real.instLE (ec60404_4710_1_5224 m) (ec60404_4710_1_5232 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_5232 m) (ec60404_4710_1_5224 m) (ec60404_4710_1_5217 m)

private theorem ec60404_4710_1_5537 :
    ∀ (m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5334 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5278 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5334 m) (ec60404_4710_1_5278 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5334 m) → @LT.lt Real Real.instLT (ec60404_4710_1_5278 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5334 m) (ec60404_4710_1_5278 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5334 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5278 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5334 m) (ec60404_4710_1_5278 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_4710_1_5334 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_4710_1_5278 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5334 m) (ec60404_4710_1_5278 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5334 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5278 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5334 m) (ec60404_4710_1_5278 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5334 m) → @LE.le Real Real.instLE (ec60404_4710_1_5278 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5334 m) (ec60404_4710_1_5278 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5334 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5278 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5334 m) (ec60404_4710_1_5278 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_4710_1_5334 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_4710_1_5278 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5334 m) (ec60404_4710_1_5278 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5334 m) → @LE.le Real Real.instLE (ec60404_4710_1_5334 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5334 m) (ec60404_4710_1_5278 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_4710_1_5278 m) → @LE.le Real Real.instLE (ec60404_4710_1_5278 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5334 m) (ec60404_4710_1_5278 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5334 m) (ec60404_4710_1_5278 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5334 m) (ec60404_4710_1_5278 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5334 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5278 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5334 m) (ec60404_4710_1_5278 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5334 m) (ec60404_4710_1_5278 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5334 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5278 m)))))))))))))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_4710_1_5334 m) (ec60404_4710_1_5278 m)

private theorem ec60404_4710_1_5606 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ec60404_4710_1_4972 z (ec60404_4710_1_111 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ @id (ec60404_4710_1_4972 z (ec60404_4710_1_111 m)) (@ec60404_4710_1_178 (ec60404_4710_1_5000 z) (ec60404_4710_1_5025 z) m (ec60404_4710_1_5251 j D R z m genericMarker).1)

private theorem ec60404_4710_1_5637 :
    ∀ (z m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5222 m) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_365 (ec60404_4710_1_5222 m) ec60404_4710_1_1329 (ec60404_4710_1_239 (ec60404_4710_1_5187 m) (Nat.factorial_pos (ec60404_4710_1_5225 z m))).1

private theorem ec60404_4710_1_5646 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_5213 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_995 m) (ec60404_4710_1_5213 m) (ec60404_4710_1_5244 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_5213 m) (ec60404_4710_1_995 m) (ec60404_4710_1_238 m))

private theorem ec60404_4710_1_5653 :
    ∀ (m : Nat), @LE.le Real Real.instLE (ec60404_4710_1_5232 m) (ec60404_4710_1_5257 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_4710_1_5257 m) (ec60404_4710_1_5232 m) (ec60404_4710_1_5409 m)

private theorem ec60404_4710_1_5691 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4944 z) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_4962 z (nat_lit 2) (ec60404_4710_1_111 m) (ec60404_4710_1_5606 j D R z m genericMarker)

private theorem ec60404_4710_1_5743 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 3) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec60404_4710_1_5360 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec60404_4710_1_5290 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec60404_4710_1_5360 m) (ec60404_4710_1_5290 m) Bool.false (nat_lit 1) (nat_lit 3) (ec60404_4710_1_5468 m)

private theorem ec60404_4710_1_5744 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_4710_1_111 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_4960 z (ec60404_4710_1_111 m) (ec60404_4710_1_5162 z) (ec60404_4710_1_4965 z (nat_lit 3) (ec60404_4710_1_111 m) (ec60404_4710_1_5606 j D R z m genericMarker))

private theorem ec60404_4710_1_5764 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_4710_1_4944 z) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5231 m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_4962 z (nat_lit 1) (ec60404_4710_1_5231 m) (ec60404_4710_1_5691 j D R z m genericMarker)

private theorem ec60404_4710_1_5807 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5295 m (ec60404_4710_1_5744 j D R z m genericMarker) ec60404_4710_1_4718

private theorem ec60404_4710_1_5882 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_111 m) ec60404_4710_1_525)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_111 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_4710_1_525)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_5464 m (ec60404_4710_1_5807 j D R z m genericMarker)

private theorem ec60404_4710_1_5892 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5328 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5288 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_4710_1_5328 m) (ec60404_4710_1_5288 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_4710_1_111 m) (ec60404_4710_1_5213 m) (ec60404_4710_1_995 m) (ec60404_4710_1_5328 m) (ec60404_4710_1_5288 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5328 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_4710_1_5288 m)) (ec60404_4710_1_238 m))

private theorem ec60404_4710_1_5950 :
    ∀ (m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5257 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5224 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_4710_1_5257 m) (ec60404_4710_1_5224 m) (OAI.NumberTheory.Transcendence.Arith.Scl.eqComp (ec60404_4710_1_5257 m) (ec60404_4710_1_5232 m) (ec60404_4710_1_5224 m) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec60404_4710_1_5232 m) (ec60404_4710_1_5257 m) (OAI.NumberTheory.Transcendence.Arith.Scl.eqFlip (ec60404_4710_1_5257 m) (ec60404_4710_1_5232 m) (ec60404_4710_1_5409 m))) (ec60404_4710_1_5217 m))

private theorem ec60404_4710_1_5986 :
    ∀ (z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5334 m) (ec60404_4710_1_5278 m)) :=
  fun (z m : Nat) ↦ (ec60404_4710_1_5537 m).1 ((ec60404_4710_1_5370 m).1 (ec60404_4710_1_5646 m)) ((ec60404_4710_1_5323 m).2.1 (ec60404_4710_1_5637 z m))

private theorem ec60404_4710_1_6085 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec60404_4710_1_1071 (ec60404_4710_1_6078 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec60404_4710_1_1071 (ec60404_4710_1_6078 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1071 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec60404_4710_1_1071 (ec60404_4710_1_6078 m)

private theorem ec60404_4710_1_6087 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec60404_4710_1_1071 (ec60404_4710_1_6078 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec60404_4710_1_1071 (ec60404_4710_1_6078 m) d t :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec60404_4710_1_1071 (ec60404_4710_1_6078 m)

private theorem ec60404_4710_1_6090 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec60404_4710_1_1071 (ec60404_4710_1_6078 m) ec60404_4710_1_1071 (ec60404_4710_1_6078 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec60404_4710_1_1071 (ec60404_4710_1_6078 m)

private theorem ec60404_4710_1_6091 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec60404_4710_1_1071 (ec60404_4710_1_6078 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec60404_4710_1_1071 (ec60404_4710_1_6078 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1071 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec60404_4710_1_1071 (ec60404_4710_1_6078 m)

private theorem ec60404_4710_1_6093 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6089 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6089 m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6089 m) (Nat.add k l) Bool.false :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_6089 m)

private theorem ec60404_4710_1_6095 :
    ∀ (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6089 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6089 m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6089 m) (Nat.add k l) (Bool.or s t) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_6089 m)

private theorem ec60404_4710_1_6096 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6089 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6089 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6089 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_6089 m)

private theorem ec60404_4710_1_6097 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6089 m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6089 m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6089 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_6089 m)

private theorem ec60404_4710_1_6098 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6089 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6089 m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6089 m) (Nat.add k l) Bool.false :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_6089 m)

private theorem ec60404_4710_1_6151 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71362384635297994056782920125723327692236392200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71362384635297994056782920125723327692236392200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71362384635297994056782920125723327692236392200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m) d t :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m)

private theorem ec60404_4710_1_6152 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71362384635297994056782920125723327692236392200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71362384635297994056782920125723327692236392200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71362384635297994056782920125723327692236392200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1280 d) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m)

private theorem ec60404_4710_1_6153 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m)

private theorem ec60404_4710_1_6156 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71362384635297994056782920125723327692236392200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71362384635297994056782920125723327692236392200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71362384635297994056782920125723327692236392200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1280 d) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m)

private theorem ec60404_4710_1_6158 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6149 z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6149 z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6149 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_6149 z m)

private theorem ec60404_4710_1_6160 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6149 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6149 z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) (Nat.add k l) Bool.true :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_6149 z m)

private theorem ec60404_4710_1_6161 :
    ∀ (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) (Nat.mul (Nat.succ n) k) s :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_6149 z m)

private theorem ec60404_4710_1_6162 :
    ∀ (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6149 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6149 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_6149 z m)

private theorem ec60404_4710_1_6163 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6149 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_6149 z m)

private theorem ec60404_4710_1_6164 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6149 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6149 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6149 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_6149 z m)

private theorem ec60404_4710_1_6165 :
    ∀ (z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6149 z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6149 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_6149 z m)

private theorem ec60404_4710_1_6168 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6149 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6149 z m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) (Nat.add k l) Bool.false :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_6149 z m)

private theorem ec60404_4710_1_6169 :
    ∀ (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) (Nat.add k l) (Bool.or s t) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_6149 z m)

private theorem ec60404_4710_1_6170 :
    ∀ (z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6149 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6149 z m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) (Nat.add k l) Bool.false :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_6149 z m)

private theorem ec60404_4710_1_6174 :
    ∀ (z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6149 z m) ec60404_4710_1_232 ec60404_4710_1_1362 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6149 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_4710_1_232) (Nat.mul n ec60404_4710_1_1362) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6165 z m ec60404_4710_1_232 ec60404_4710_1_1362

private theorem ec60404_4710_1_6180 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5213 m) (ec60404_4710_1_5257 m)) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ (ec60404_4710_1_5440 m).1 (ec60404_4710_1_5646 m) (ec60404_4710_1_5472 m (ec60404_4710_1_5450 m (ec60404_4710_1_5807 j D R z m genericMarker) (ec60404_4710_1_5511 m)) (ec60404_4710_1_5653 m))

private theorem ec60404_4710_1_6201 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m) ec60404_4710_1_1088 (ec60404_4710_1_6182 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m)

private theorem ec60404_4710_1_6202 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 152) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 152) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 152) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m) d t :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m)

private theorem ec60404_4710_1_6203 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 152) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 152) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 152) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1088 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m)

private theorem ec60404_4710_1_6204 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 152) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 152) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 152) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_4710_1_1088 d) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m)

private theorem ec60404_4710_1_6208 :
    ∀ (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6206 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6206 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_6206 m)

private theorem ec60404_4710_1_6209 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6206 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6206 m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6206 m) (Nat.add k l) Bool.true :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_6206 m)

private theorem ec60404_4710_1_6210 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6206 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6206 m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6206 m) (Nat.add k l) Bool.false :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_4710_1_6206 m)

private theorem ec60404_4710_1_6211 :
    ∀ (m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6206 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6206 m) (Nat.mul (Nat.succ n) k) s :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_4710_1_6206 m)

private theorem ec60404_4710_1_6212 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6206 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6206 m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6206 m) (Nat.add k l) Bool.false :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_4710_1_6206 m)

private theorem ec60404_4710_1_6213 :
    ∀ (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6206 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6206 m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6206 m) (Nat.add k l) (Bool.or s t) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_4710_1_6206 m)

private theorem ec60404_4710_1_6229 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_4710_1_5213 m) (ec60404_4710_1_5257 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5213 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_4710_1_5257 m))) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ (ec60404_4710_1_5440 m).2.2.2.2.2.2.2.2.2.2.1 (ec60404_4710_1_6180 j D R z m genericMarker)

private theorem ec60404_4710_1_6493 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec60404_4710_1_1071 (ec60404_4710_1_6078 m) ec60404_4710_1_1038 (ec60404_4710_1_6048 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_6087 m ec60404_4710_1_1038 (ec60404_4710_1_5361 m) (ec60404_4710_1_6048 m) (ec60404_4710_1_6090 m)

private theorem ec60404_4710_1_6519 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m) ec60404_4710_1_1242 (ec60404_4710_1_6113 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6151 z m ec60404_4710_1_1242 (ec60404_4710_1_5382 m) (ec60404_4710_1_6113 z m) (ec60404_4710_1_6153 z m)

private theorem ec60404_4710_1_6533 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m) ec60404_4710_1_1032 (ec60404_4710_1_6146 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_6202 m ec60404_4710_1_1032 (ec60404_4710_1_5290 m) (ec60404_4710_1_6146 m) (ec60404_4710_1_6201 m)

private theorem ec60404_4710_1_6625 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec60404_4710_1_1071 (ec60404_4710_1_6078 m) ec60404_4710_1_959 (ec60404_4710_1_6009 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_6087 m ec60404_4710_1_959 (ec60404_4710_1_5395 m) (ec60404_4710_1_6009 m) (ec60404_4710_1_6493 m)

private theorem ec60404_4710_1_6678 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m) ec60404_4710_1_1190 (ec60404_4710_1_6066 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6151 z m ec60404_4710_1_1190 (ec60404_4710_1_5321 m) (ec60404_4710_1_6066 z m) (ec60404_4710_1_6519 z m)

private theorem ec60404_4710_1_6683 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m) ec60404_4710_1_949 (ec60404_4710_1_6127 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_6202 m ec60404_4710_1_949 (ec60404_4710_1_5308 m) (ec60404_4710_1_6127 m) (ec60404_4710_1_6533 m)

private theorem ec60404_4710_1_6684 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec60404_4710_1_1071 (ec60404_4710_1_6078 m) ec60404_4710_1_921 (ec60404_4710_1_5988 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_6087 m ec60404_4710_1_921 ec60404_4710_1_1080 (ec60404_4710_1_5988 m) (ec60404_4710_1_6625 m)

private theorem ec60404_4710_1_6705 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m) ec60404_4710_1_1129 (ec60404_4710_1_6047 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6151 z m ec60404_4710_1_1129 (ec60404_4710_1_5231 m) (ec60404_4710_1_6047 z m) (ec60404_4710_1_6678 z m)

private theorem ec60404_4710_1_6709 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec60404_4710_1_1071 (ec60404_4710_1_6078 m) ec60404_4710_1_842 (ec60404_4710_1_5944 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_6087 m ec60404_4710_1_842 (ec60404_4710_1_5332 m) (ec60404_4710_1_5944 m) (ec60404_4710_1_6684 m)

private theorem ec60404_4710_1_6714 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m)) (ec60404_4710_1_5433 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1088 ec60404_4710_1_907) :=
  fun (m : Nat) ↦ ec60404_4710_1_6203 m ec60404_4710_1_907 (ec60404_4710_1_5433 m) (ec60404_4710_1_6069 m) (ec60404_4710_1_6683 m)

private theorem ec60404_4710_1_6715 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m) ec60404_4710_1_907 (ec60404_4710_1_6069 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_6202 m ec60404_4710_1_907 (ec60404_4710_1_5433 m) (ec60404_4710_1_6069 m) (ec60404_4710_1_6683 m)

private theorem ec60404_4710_1_6719 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m) ec60404_4710_1_1056 (ec60404_4710_1_6030 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6151 z m ec60404_4710_1_1056 (ec60404_4710_1_4944 z) (ec60404_4710_1_6030 z m) (ec60404_4710_1_6705 z m)

private theorem ec60404_4710_1_6721 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec60404_4710_1_1071 (ec60404_4710_1_6078 m) ec60404_4710_1_725 (ec60404_4710_1_5904 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_6087 m ec60404_4710_1_725 (ec60404_4710_1_5232 m) (ec60404_4710_1_5904 m) (ec60404_4710_1_6709 m)

private theorem ec60404_4710_1_6724 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m) ec60404_4710_1_826 (ec60404_4710_1_6038 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_6202 m ec60404_4710_1_826 (ec60404_4710_1_5360 m) (ec60404_4710_1_6038 m) (ec60404_4710_1_6715 m)

private theorem ec60404_4710_1_6727 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec60404_4710_1_1071 (ec60404_4710_1_6078 m) ec60404_4710_1_627 (ec60404_4710_1_5886 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_6087 m ec60404_4710_1_627 ec60404_4710_1_1001 (ec60404_4710_1_5886 m) (ec60404_4710_1_6721 m)

private theorem ec60404_4710_1_6729 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m) ec60404_4710_1_1017 (ec60404_4710_1_6011 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6151 z m ec60404_4710_1_1017 (ec60404_4710_1_4948 z) (ec60404_4710_1_6011 z m) (ec60404_4710_1_6719 z m)

private theorem ec60404_4710_1_6739 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec60404_4710_1_1071 (ec60404_4710_1_6078 m) ec60404_4710_1_426 (ec60404_4710_1_5812 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_6087 m ec60404_4710_1_426 (ec60404_4710_1_5368 m) (ec60404_4710_1_5812 m) (ec60404_4710_1_6727 m)

private theorem ec60404_4710_1_6740 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m) ec60404_4710_1_759 (ec60404_4710_1_5984 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_6202 m ec60404_4710_1_759 (ec60404_4710_1_5461 m) (ec60404_4710_1_5984 m) (ec60404_4710_1_6724 m)

private theorem ec60404_4710_1_6744 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m) ec60404_4710_1_945 (ec60404_4710_1_5981 z m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6151 z m ec60404_4710_1_945 (ec60404_4710_1_4928 z) (ec60404_4710_1_5981 z m) (ec60404_4710_1_6729 z m)

private theorem ec60404_4710_1_6748 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec60404_4710_1_1071 (ec60404_4710_1_6078 m) ec60404_4710_1_337 (ec60404_4710_1_5783 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_6087 m ec60404_4710_1_337 ec60404_4710_1_364 (ec60404_4710_1_5783 m) (ec60404_4710_1_6739 m)

private theorem ec60404_4710_1_6750 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m) ec60404_4710_1_577 (ec60404_4710_1_5961 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_6202 m ec60404_4710_1_577 (ec60404_4710_1_5213 m) (ec60404_4710_1_5961 m) (ec60404_4710_1_6740 m)

private theorem ec60404_4710_1_6757 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m) ec60404_4710_1_888 (ec60404_4710_1_5966 m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6151 z m ec60404_4710_1_888 (ec60404_4710_1_111 z) (ec60404_4710_1_5966 m) (ec60404_4710_1_6744 z m)

private theorem ec60404_4710_1_6758 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec60404_4710_1_1071 (ec60404_4710_1_6078 m) ec60404_4710_1_205 (ec60404_4710_1_5627 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_6087 m ec60404_4710_1_205 (ec60404_4710_1_5470 m) (ec60404_4710_1_5627 m) (ec60404_4710_1_6748 m)

private theorem ec60404_4710_1_6767 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec60404_4710_1_1071 (ec60404_4710_1_6078 m) ec60404_4710_1_123 (ec60404_4710_1_5420 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_6087 m ec60404_4710_1_123 (ec60404_4710_1_5257 m) (ec60404_4710_1_5420 m) (ec60404_4710_1_6758 m)

private theorem ec60404_4710_1_6768 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m) ec60404_4710_1_461 (ec60404_4710_1_5909 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_6202 m ec60404_4710_1_461 (ec60404_4710_1_5335 m) (ec60404_4710_1_5909 m) (ec60404_4710_1_6750 m)

private theorem ec60404_4710_1_6771 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m) ec60404_4710_1_840 (ec60404_4710_1_5939 m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6151 z m ec60404_4710_1_840 ec60404_4710_1_1080 (ec60404_4710_1_5939 m) (ec60404_4710_1_6757 z m)

private theorem ec60404_4710_1_6777 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m) ec60404_4710_1_258 (ec60404_4710_1_5842 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_6202 m ec60404_4710_1_258 (ec60404_4710_1_5345 m) (ec60404_4710_1_5842 m) (ec60404_4710_1_6768 m)

private theorem ec60404_4710_1_6781 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m) ec60404_4710_1_752 (ec60404_4710_1_5890 m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6151 z m ec60404_4710_1_752 (ec60404_4710_1_5332 m) (ec60404_4710_1_5890 m) (ec60404_4710_1_6771 z m)

private theorem ec60404_4710_1_6787 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m) ec60404_4710_1_190 (ec60404_4710_1_5761 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_6202 m ec60404_4710_1_190 (ec60404_4710_1_5391 m) (ec60404_4710_1_5761 m) (ec60404_4710_1_6777 m)

private theorem ec60404_4710_1_6790 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m) ec60404_4710_1_608 (ec60404_4710_1_5864 m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6151 z m ec60404_4710_1_608 ec60404_4710_1_1001 (ec60404_4710_1_5864 m) (ec60404_4710_1_6781 z m)

private theorem ec60404_4710_1_6798 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m) ec60404_4710_1_66 (ec60404_4710_1_5647 m) :=
  fun (m : Nat) ↦ ec60404_4710_1_6202 m ec60404_4710_1_66 (ec60404_4710_1_5328 m) (ec60404_4710_1_5647 m) (ec60404_4710_1_6787 m)

private theorem ec60404_4710_1_6799 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6149 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec60404_4710_1_1001) (Nat.mul (nat_lit 1) ec60404_4710_1_1571) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6165 z m ec60404_4710_1_1001 ec60404_4710_1_1571 (nat_lit 1) (ec60404_4710_1_6156 z m ec60404_4710_1_608 ec60404_4710_1_1001 (ec60404_4710_1_5864 m) (ec60404_4710_1_6781 z m))

private theorem ec60404_4710_1_6801 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m) ec60404_4710_1_475 (ec60404_4710_1_5794 m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6151 z m ec60404_4710_1_475 (ec60404_4710_1_5368 m) (ec60404_4710_1_5794 m) (ec60404_4710_1_6790 z m)

private theorem ec60404_4710_1_6810 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m) ec60404_4710_1_278 (ec60404_4710_1_5760 m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6151 z m ec60404_4710_1_278 ec60404_4710_1_364 (ec60404_4710_1_5760 m) (ec60404_4710_1_6801 z m)

private theorem ec60404_4710_1_6818 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m) ec60404_4710_1_203 (ec60404_4710_1_5566 m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6151 z m ec60404_4710_1_203 (ec60404_4710_1_5470 m) (ec60404_4710_1_5566 m) (ec60404_4710_1_6810 z m)

private theorem ec60404_4710_1_6827 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m)) ec60404_4710_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1280 ec60404_4710_1_72) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6156 z m ec60404_4710_1_72 ec60404_4710_1_232 (ec60404_4710_1_5439 m) (ec60404_4710_1_6818 z m)

private theorem ec60404_4710_1_6828 :
    ∀ (z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m) ec60404_4710_1_72 (ec60404_4710_1_5439 m) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6151 z m ec60404_4710_1_72 ec60404_4710_1_232 (ec60404_4710_1_5439 m) (ec60404_4710_1_6818 z m)

private theorem ec60404_4710_1_6834 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6149 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec60404_4710_1_232) (Nat.mul (nat_lit 1048576) ec60404_4710_1_1362) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6174 z m (nat_lit 1048576) (ec60404_4710_1_6827 z m)

private theorem ec60404_4710_1_7112 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) (Nat.add ec60404_4710_1_3274 ec60404_4710_1_2671) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6169 z m ec60404_4710_1_3274 ec60404_4710_1_2671 Bool.true Bool.true (ec60404_4710_1_6161 z m ec60404_4710_1_3240 Bool.true (nat_lit 49) (ec60404_4710_1_6160 z m ec60404_4710_1_364 ec60404_4710_1_1725 ec60404_4710_1_1500 ec60404_4710_1_2658 (ec60404_4710_1_6152 z m ec60404_4710_1_278 ec60404_4710_1_364 (ec60404_4710_1_5760 m) (ec60404_4710_1_6801 z m)) (ec60404_4710_1_6158 z m ec60404_4710_1_1080 ec60404_4710_1_1086 ec60404_4710_1_1708 ec60404_4710_1_1655 (ec60404_4710_1_6156 z m ec60404_4710_1_840 ec60404_4710_1_1080 (ec60404_4710_1_5939 m) (ec60404_4710_1_6757 z m)) (ec60404_4710_1_6799 z m)) ec60404_4710_1_4749)) (ec60404_4710_1_6161 z m ec60404_4710_1_2622 Bool.true (nat_lit 967140655691703339764940799) (ec60404_4710_1_6160 z m ec60404_4710_1_384 (ec60404_4710_1_4948 z) ec60404_4710_1_1446 ec60404_4710_1_1865 (ec60404_4710_1_6162 z m ec60404_4710_1_232 ec60404_4710_1_1380 (nat_lit 18446744073709551616) (ec60404_4710_1_6152 z m ec60404_4710_1_72 ec60404_4710_1_232 (ec60404_4710_1_5439 m) (ec60404_4710_1_6818 z m))) (ec60404_4710_1_6156 z m ec60404_4710_1_1017 (ec60404_4710_1_4948 z) (ec60404_4710_1_6011 z m) (ec60404_4710_1_6719 z m)) (ec60404_4710_1_4970 z (ec60404_4710_1_5057 z (ec60404_4710_1_4971 z (ec60404_4710_1_1305 (ec60404_4710_1_4948 z) ec60404_4710_1_4747 (ec60404_4710_1_1307 (nat_lit 1) (ec60404_4710_1_4948 z) (ec60404_4710_1_5338 j D R z genericMarker)))) (ec60404_4710_1_654 (ec60404_4710_1_4989 z) (Nat.add ec60404_4710_1_1881 ec60404_4710_1_1803) ec60404_4710_1_1303 (ec60404_4710_1_4980 z) (Nat.add ec60404_4710_1_748 ec60404_4710_1_912) ec60404_4710_1_911 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_4710_1_5001 z) ec60404_4710_1_364 ec60404_4710_1_1069 ec60404_4710_1_748 ec60404_4710_1_912 (ec60404_4710_1_5008 z ec60404_4710_1_117 ec60404_4710_1_364 ec60404_4710_1_693 (ec60404_4710_1_5126 z)) (ec60404_4710_1_5011 z ec60404_4710_1_1001 ec60404_4710_1_812 (nat_lit 64) (ec60404_4710_1_5008 z ec60404_4710_1_188 ec60404_4710_1_1001 ec60404_4710_1_1093 (ec60404_4710_1_5118 z)))) (ec60404_4710_1_5005 z ec60404_4710_1_298 (ec60404_4710_1_4980 z) ec60404_4710_1_1846 (ec60404_4710_1_5007 z)) (nat_lit 9) (@Eq.refl Bool Bool.true) (ec60404_4710_1_5017 z ec60404_4710_1_1881 ec60404_4710_1_1803 Bool.true Bool.true (ec60404_4710_1_5017 z ec60404_4710_1_942 ec60404_4710_1_1348 Bool.false Bool.true (ec60404_4710_1_5019 z ec60404_4710_1_873 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_5001 z) ec60404_4710_1_364 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_756 (nat_lit 0) (ec60404_4710_1_5005 z ec60404_4710_1_117 ec60404_4710_1_364 ec60404_4710_1_693 (ec60404_4710_1_5126 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_4710_1_5001 z)) ec60404_4710_1_700)) (ec60404_4710_1_5019 z ec60404_4710_1_1255 Bool.true (nat_lit 63) (ec60404_4710_1_5012 z ec60404_4710_1_1091 ec60404_4710_1_357 ec60404_4710_1_917 ec60404_4710_1_783 (ec60404_4710_1_5018 z ec60404_4710_1_1001 ec60404_4710_1_810 (nat_lit 10) (ec60404_4710_1_5005 z ec60404_4710_1_188 ec60404_4710_1_1001 ec60404_4710_1_1093 (ec60404_4710_1_5118 z))) (ec60404_4710_1_5011 z ec60404_4710_1_232 ec60404_4710_1_645 (nat_lit 7) (ec60404_4710_1_5144 z)) ec60404_4710_1_4703))) (ec60404_4710_1_5017 z ec60404_4710_1_1359 ec60404_4710_1_876 Bool.true Bool.true (ec60404_4710_1_5019 z ec60404_4710_1_1270 Bool.true (nat_lit 9) (ec60404_4710_1_5012 z ec60404_4710_1_393 (ec60404_4710_1_4980 z) ec60404_4710_1_760 ec60404_4710_1_904 (ec60404_4710_1_5018 z ec60404_4710_1_232 ec60404_4710_1_692 (nat_lit 2097152) (ec60404_4710_1_5005 z (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec60404_4710_1_5135 z))) (ec60404_4710_1_5008 z ec60404_4710_1_298 (ec60404_4710_1_4980 z) ec60404_4710_1_1846 (ec60404_4710_1_5007 z)) (ec60404_4710_1_494 ec60404_4710_1_1249 (ec60404_4710_1_4980 z) (ec60404_4710_1_431 ec60404_4710_1_2307 ec60404_4710_1_1914 ec60404_4710_1_393 ec60404_4710_1_1249 ec60404_4710_1_616 ec60404_4710_1_746 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec60404_4710_1_2493 ec60404_4710_1_232 ec60404_4710_1_420 (nat_lit 2097152) (ec60404_4710_1_2484 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec60404_4710_1_4325)) (ec60404_4710_1_2480 ec60404_4710_1_221 ec60404_4710_1_1249 ec60404_4710_1_1368 ec60404_4710_1_2471) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec60404_4710_1_2493 ec60404_4710_1_1158 ec60404_4710_1_1187 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec60404_4710_1_2493 ec60404_4710_1_1081 Bool.false (nat_lit 1048575) (ec60404_4710_1_2508 ec60404_4710_1_403 ec60404_4710_1_980 ec60404_4710_1_657 ec60404_4710_1_592 (ec60404_4710_1_2506 ec60404_4710_1_232 ec60404_4710_1_414 (nat_lit 2) (ec60404_4710_1_2480 (nat_lit 1) ec60404_4710_1_232 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec60404_4710_1_4325)) (ec60404_4710_1_2484 ec60404_4710_1_36 ec60404_4710_1_980 ec60404_4710_1_544 ec60404_4710_1_3942) ec60404_4710_1_2047)) (ec60404_4710_1_2508 ec60404_4710_1_1021 ec60404_4710_1_1249 ec60404_4710_1_794 ec60404_4710_1_719 (ec60404_4710_1_2506 ec60404_4710_1_980 ec60404_4710_1_569 (nat_lit 1048576) (ec60404_4710_1_2480 ec60404_4710_1_36 ec60404_4710_1_980 ec60404_4710_1_544 ec60404_4710_1_3942)) (ec60404_4710_1_2484 ec60404_4710_1_221 ec60404_4710_1_1249 ec60404_4710_1_1368 ec60404_4710_1_2471) (ec60404_4710_1_1301 ec60404_4710_1_980 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec60404_4710_1_1249 ec60404_4710_1_378 ec60404_4710_1_1028 ec60404_4710_1_1268)).1))) (ec60404_4710_1_1307 (nat_lit 0) (ec60404_4710_1_4980 z) (ec60404_4710_1_1306 (nat_lit 0) (ec60404_4710_1_4948 z) (ec60404_4710_1_5338 j D R z genericMarker)))))) (ec60404_4710_1_5019 z ec60404_4710_1_780 Bool.true (nat_lit 20971071) (ec60404_4710_1_5012 z OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_645 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_5001 z)) (ec60404_4710_1_5144 z) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))

private theorem ec60404_4710_1_7188 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) (Nat.add ec60404_4710_1_3346 ec60404_4710_1_3387) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6169 z m ec60404_4710_1_3346 ec60404_4710_1_3387 Bool.true Bool.true (ec60404_4710_1_6161 z m ec60404_4710_1_3320 Bool.true (nat_lit 225179981368524799) (ec60404_4710_1_6160 z m (ec60404_4710_1_4950 z) (ec60404_4710_1_4924 z) ec60404_4710_1_1889 ec60404_4710_1_2592 (ec60404_4710_1_6162 z m (ec60404_4710_1_4928 z) ec60404_4710_1_1801 (nat_lit 65536) (ec60404_4710_1_6152 z m ec60404_4710_1_945 (ec60404_4710_1_4928 z) (ec60404_4710_1_5981 z m) (ec60404_4710_1_6729 z m))) (ec60404_4710_1_6158 z m (ec60404_4710_1_111 z) ec60404_4710_1_379 ec60404_4710_1_1779 ec60404_4710_1_1425 (ec60404_4710_1_6156 z m ec60404_4710_1_888 (ec60404_4710_1_111 z) (ec60404_4710_1_5966 m) (ec60404_4710_1_6744 z m)) (ec60404_4710_1_6834 z m)) (ec60404_4710_1_4966 z))) (ec60404_4710_1_6161 z m ec60404_4710_1_3353 Bool.true (nat_lit 14757395258967641292799) (ec60404_4710_1_6160 z m (ec60404_4710_1_4974 z) (ec60404_4710_1_4954 z) ec60404_4710_1_1939 ec60404_4710_1_2605 (ec60404_4710_1_6162 z m (ec60404_4710_1_4948 z) ec60404_4710_1_1874 (nat_lit 65536) (ec60404_4710_1_6152 z m ec60404_4710_1_1017 (ec60404_4710_1_4948 z) (ec60404_4710_1_6011 z m) (ec60404_4710_1_6719 z m))) (ec60404_4710_1_6158 z m (ec60404_4710_1_4928 z) ec60404_4710_1_379 ec60404_4710_1_1834 ec60404_4710_1_1425 (ec60404_4710_1_6156 z m ec60404_4710_1_945 (ec60404_4710_1_4928 z) (ec60404_4710_1_5981 z m) (ec60404_4710_1_6729 z m)) (ec60404_4710_1_6834 z m)) (ec60404_4710_1_4959 z (ec60404_4710_1_4957 z (ec60404_4710_1_1305 (ec60404_4710_1_4928 z) ec60404_4710_1_4747 (ec60404_4710_1_1307 (nat_lit 2) (ec60404_4710_1_4928 z) (ec60404_4710_1_5051 j D R z genericMarker)))))))

private theorem ec60404_4710_1_7201 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) ec60404_4710_1_4275 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) (Nat.add ec60404_4710_1_4168 ec60404_4710_1_4275) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) ↦ ec60404_4710_1_6169 z m ec60404_4710_1_4168 ec60404_4710_1_4275 Bool.true Bool.true (ec60404_4710_1_7188 j D R z genericMarker m)

private theorem ec60404_4710_1_7269 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) (Nat.add ec60404_4710_1_3453 ec60404_4710_1_2985) (Bool.or Bool.false Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6169 z m ec60404_4710_1_3453 ec60404_4710_1_2985 Bool.false Bool.false (ec60404_4710_1_6161 z m ec60404_4710_1_3422 Bool.false (nat_lit 49) (ec60404_4710_1_6168 z m (ec60404_4710_1_5299 m) (ec60404_4710_1_5332 m) ec60404_4710_1_2843 ec60404_4710_1_1623 (ec60404_4710_1_6164 z m (ec60404_4710_1_5231 m) ec60404_4710_1_1080 ec60404_4710_1_1964 ec60404_4710_1_1707 (ec60404_4710_1_6152 z m ec60404_4710_1_1129 (ec60404_4710_1_5231 m) (ec60404_4710_1_6047 z m) (ec60404_4710_1_6678 z m)) (ec60404_4710_1_6152 z m ec60404_4710_1_840 ec60404_4710_1_1080 (ec60404_4710_1_5939 m) (ec60404_4710_1_6757 z m))) (ec60404_4710_1_6156 z m ec60404_4710_1_752 (ec60404_4710_1_5332 m) (ec60404_4710_1_5890 m) (ec60404_4710_1_6771 z m)) (ec60404_4710_1_5882 j D R z m genericMarker))) (ec60404_4710_1_6161 z m ec60404_4710_1_2939 Bool.false (nat_lit 49) (ec60404_4710_1_6168 z m (ec60404_4710_1_5524 m) (ec60404_4710_1_5470 m) ec60404_4710_1_2379 ec60404_4710_1_1423 (ec60404_4710_1_6164 z m (ec60404_4710_1_5257 m) (ec60404_4710_1_5368 m) ec60404_4710_1_1318 ec60404_4710_1_1513 (ec60404_4710_1_6152 z m (nat_lit 1) (ec60404_4710_1_5257 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 71362384635297994056782920125723327692236392200)) (ec60404_4710_1_6828 z m)) (ec60404_4710_1_6152 z m ec60404_4710_1_475 (ec60404_4710_1_5368 m) (ec60404_4710_1_5794 m) (ec60404_4710_1_6790 z m))) (ec60404_4710_1_6156 z m ec60404_4710_1_203 (ec60404_4710_1_5470 m) (ec60404_4710_1_5566 m) (ec60404_4710_1_6810 z m)) (ec60404_4710_1_6229 j D R z m genericMarker)))

private theorem ec60404_4710_1_7276 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) ec60404_4710_1_3939 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) (Nat.add ec60404_4710_1_4078 ec60404_4710_1_3939) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6169 z m ec60404_4710_1_4078 ec60404_4710_1_3939 Bool.false Bool.true (ec60404_4710_1_7269 j D R z m genericMarker)

private theorem ec60404_4710_1_7362 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) (Nat.add ec60404_4710_1_3828 ec60404_4710_1_3815) (Bool.or Bool.true Bool.false) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6169 z m ec60404_4710_1_3828 ec60404_4710_1_3815 Bool.true Bool.false (ec60404_4710_1_6169 z m ec60404_4710_1_2525 ec60404_4710_1_3053 Bool.true Bool.true (ec60404_4710_1_6160 z m ec60404_4710_1_1082 ec60404_4710_1_395 ec60404_4710_1_1671 ec60404_4710_1_1418 (ec60404_4710_1_6162 z m ec60404_4710_1_1001 ec60404_4710_1_1579 (nat_lit 100) (ec60404_4710_1_6152 z m ec60404_4710_1_608 ec60404_4710_1_1001 (ec60404_4710_1_5864 m) (ec60404_4710_1_6781 z m))) (ec60404_4710_1_6174 z m (nat_lit 70) (ec60404_4710_1_6827 z m)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec60404_4710_1_6161 z m ec60404_4710_1_3012 Bool.true (nat_lit 214748364799) (ec60404_4710_1_6160 z m (ec60404_4710_1_4944 z) (ec60404_4710_1_5382 m) ec60404_4710_1_1919 ec60404_4710_1_2079 (ec60404_4710_1_6152 z m ec60404_4710_1_1056 (ec60404_4710_1_4944 z) (ec60404_4710_1_6030 z m) (ec60404_4710_1_6705 z m)) (ec60404_4710_1_6156 z m ec60404_4710_1_1242 (ec60404_4710_1_5382 m) (ec60404_4710_1_6113 z m) (ec60404_4710_1_6153 z m)) (ec60404_4710_1_4965 z (nat_lit 0) (ec60404_4710_1_5382 m) (ec60404_4710_1_4962 z (nat_lit 0) (ec60404_4710_1_5321 m) (ec60404_4710_1_5764 j D R z m genericMarker)))))) (ec60404_4710_1_6169 z m ec60404_4710_1_2617 ec60404_4710_1_2905 Bool.false Bool.false (ec60404_4710_1_6161 z m ec60404_4710_1_2591 Bool.false (nat_lit 49) (ec60404_4710_1_6168 z m (ec60404_4710_1_5332 m) (ec60404_4710_1_5368 m) ec60404_4710_1_1644 ec60404_4710_1_1519 (ec60404_4710_1_6152 z m ec60404_4710_1_752 (ec60404_4710_1_5332 m) (ec60404_4710_1_5890 m) (ec60404_4710_1_6771 z m)) (ec60404_4710_1_6156 z m ec60404_4710_1_475 (ec60404_4710_1_5368 m) (ec60404_4710_1_5794 m) (ec60404_4710_1_6790 z m)) (ec60404_4710_1_5950 m))) (ec60404_4710_1_6161 z m ec60404_4710_1_2873 Bool.false (nat_lit 214748364799) (ec60404_4710_1_6170 z m (ec60404_4710_1_4906 z) (ec60404_4710_1_4944 z) ec60404_4710_1_1796 ec60404_4710_1_1921 (ec60404_4710_1_6162 z m (ec60404_4710_1_111 z) ec60404_4710_1_1758 (nat_lit 1048576) (ec60404_4710_1_6152 z m ec60404_4710_1_888 (ec60404_4710_1_111 z) (ec60404_4710_1_5966 m) (ec60404_4710_1_6744 z m))) (ec60404_4710_1_6156 z m ec60404_4710_1_1056 (ec60404_4710_1_4944 z) (ec60404_4710_1_6030 z m) (ec60404_4710_1_6705 z m)) (ec60404_4710_1_4961 z (ec60404_4710_1_111 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec60404_4710_1_4944 z) ec60404_4710_1_1296 (ec60404_4710_1_4932 z) (ec60404_4710_1_4949 z))).1)))

private theorem ec60404_4710_1_7364 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6206 m) (Nat.add ec60404_4710_1_3448 ec60404_4710_1_3965) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) ↦ ec60404_4710_1_6213 m ec60404_4710_1_3448 ec60404_4710_1_3965 Bool.false Bool.false (ec60404_4710_1_6213 m ec60404_4710_1_2306 ec60404_4710_1_2459 Bool.false Bool.false (ec60404_4710_1_6211 m ec60404_4710_1_2253 Bool.false (nat_lit 3) (ec60404_4710_1_6210 m (ec60404_4710_1_5335 m) (ec60404_4710_1_5213 m) ec60404_4710_1_1343 ec60404_4710_1_1366 (ec60404_4710_1_6204 m ec60404_4710_1_461 (ec60404_4710_1_5335 m) (ec60404_4710_1_5909 m) (ec60404_4710_1_6750 m)) (ec60404_4710_1_6203 m ec60404_4710_1_577 (ec60404_4710_1_5213 m) (ec60404_4710_1_5961 m) (ec60404_4710_1_6740 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec60404_4710_1_5213 m)).2)) (ec60404_4710_1_6211 m ec60404_4710_1_2414 Bool.false (nat_lit 3) (ec60404_4710_1_6210 m (ec60404_4710_1_5461 m) (ec60404_4710_1_5360 m) ec60404_4710_1_1455 ec60404_4710_1_1497 (ec60404_4710_1_6204 m ec60404_4710_1_759 (ec60404_4710_1_5461 m) (ec60404_4710_1_5984 m) (ec60404_4710_1_6724 m)) (ec60404_4710_1_6203 m ec60404_4710_1_826 (ec60404_4710_1_5360 m) (ec60404_4710_1_6038 m) (ec60404_4710_1_6715 m)) (ec60404_4710_1_5408 m)))) (ec60404_4710_1_6213 m ec60404_4710_1_2345 ec60404_4710_1_3581 Bool.false Bool.false (ec60404_4710_1_6211 m ec60404_4710_1_2292 Bool.false (nat_lit 3) (ec60404_4710_1_6212 m (ec60404_4710_1_5433 m) (ec60404_4710_1_5391 m) ec60404_4710_1_1522 ec60404_4710_1_1222 (ec60404_4710_1_6204 m ec60404_4710_1_907 (ec60404_4710_1_5433 m) (ec60404_4710_1_6069 m) (ec60404_4710_1_6683 m)) (ec60404_4710_1_6203 m ec60404_4710_1_190 (ec60404_4710_1_5391 m) (ec60404_4710_1_5761 m) (ec60404_4710_1_6777 m)) (ec60404_4710_1_5370 m).2.1)) (ec60404_4710_1_6213 m ec60404_4710_1_2418 ec60404_4710_1_2571 Bool.false Bool.false (ec60404_4710_1_6211 m ec60404_4710_1_2370 Bool.false (nat_lit 3) (ec60404_4710_1_6212 m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_4710_1_5308 m)) (ec60404_4710_1_5345 m) ec60404_4710_1_1577 ec60404_4710_1_1267 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec60404_4710_1_6206 m) (ec60404_4710_1_5308 m) ec60404_4710_1_1577 (ec60404_4710_1_6203 m ec60404_4710_1_949 (ec60404_4710_1_5308 m) (ec60404_4710_1_6127 m) (ec60404_4710_1_6533 m))) (ec60404_4710_1_6203 m ec60404_4710_1_258 (ec60404_4710_1_5345 m) (ec60404_4710_1_5842 m) (ec60404_4710_1_6768 m)) (ec60404_4710_1_5323 m).1)) (ec60404_4710_1_6210 m (ec60404_4710_1_5425 m) (ec60404_4710_1_5290 m) ec60404_4710_1_1539 ec60404_4710_1_1647 (ec60404_4710_1_6208 m (ec60404_4710_1_5360 m) ec60404_4710_1_1488 (nat_lit 4) (ec60404_4710_1_6204 m ec60404_4710_1_826 (ec60404_4710_1_5360 m) (ec60404_4710_1_6038 m) (ec60404_4710_1_6715 m))) (ec60404_4710_1_6203 m ec60404_4710_1_1032 (ec60404_4710_1_5290 m) (ec60404_4710_1_6146 m) (ec60404_4710_1_6201 m)) (ec60404_4710_1_5743 m))))

private theorem ec60404_4710_1_7376 :
    ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6206 m) ec60404_4710_1_4380 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6206 m) (Nat.add ec60404_4710_1_4395 ec60404_4710_1_4380) (Bool.or Bool.false Bool.true) :=
  fun (m : Nat) ↦ ec60404_4710_1_6213 m ec60404_4710_1_4395 ec60404_4710_1_4380 Bool.false Bool.true (ec60404_4710_1_7364 m)

private theorem ec60404_4710_1_7440 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6089 m) (Nat.add ec60404_4710_1_3881 ec60404_4710_1_3824) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6095 m ec60404_4710_1_3881 ec60404_4710_1_3824 Bool.false Bool.true (ec60404_4710_1_6095 m ec60404_4710_1_2866 ec60404_4710_1_2893 Bool.false Bool.false (ec60404_4710_1_6093 m (ec60404_4710_1_5299 m) (ec60404_4710_1_5332 m) ec60404_4710_1_2205 ec60404_4710_1_1491 (ec60404_4710_1_6096 m (ec60404_4710_1_5231 m) ec60404_4710_1_1080 ec60404_4710_1_1149 ec60404_4710_1_1531 (ec60404_4710_1_6085 m (nat_lit 1) (ec60404_4710_1_5231 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec60404_4710_1_6767 m)) (ec60404_4710_1_6085 m ec60404_4710_1_921 ec60404_4710_1_1080 (ec60404_4710_1_5988 m) (ec60404_4710_1_6625 m))) (ec60404_4710_1_6091 m ec60404_4710_1_842 (ec60404_4710_1_5332 m) (ec60404_4710_1_5944 m) (ec60404_4710_1_6684 m)) (ec60404_4710_1_5882 j D R z m genericMarker)) (ec60404_4710_1_6098 m (ec60404_4710_1_5361 m) (ec60404_4710_1_5413 m) ec60404_4710_1_1629 ec60404_4710_1_2135 (ec60404_4710_1_6085 m ec60404_4710_1_1038 (ec60404_4710_1_5361 m) (ec60404_4710_1_6048 m) (ec60404_4710_1_6090 m)) (ec60404_4710_1_6097 m (ec60404_4710_1_5231 m) (ec60404_4710_1_5232 m) ec60404_4710_1_1142 ec60404_4710_1_1462 (ec60404_4710_1_6091 m (nat_lit 1) (ec60404_4710_1_5231 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) (ec60404_4710_1_6767 m)) (ec60404_4710_1_6091 m ec60404_4710_1_725 (ec60404_4710_1_5232 m) (ec60404_4710_1_5904 m) (ec60404_4710_1_6709 m))) (ec60404_4710_1_5490 m (ec60404_4710_1_5341 m (ec60404_4710_1_5744 j D R z m genericMarker) (ec60404_4710_1_5244 m))))) (ec60404_4710_1_6095 m ec60404_4710_1_2630 ec60404_4710_1_2926 Bool.false Bool.true (ec60404_4710_1_6093 m (ec60404_4710_1_5524 m) (ec60404_4710_1_5470 m) ec60404_4710_1_2071 ec60404_4710_1_1218 (ec60404_4710_1_6096 m (ec60404_4710_1_5257 m) (ec60404_4710_1_5368 m) ec60404_4710_1_1194 ec60404_4710_1_1339 (ec60404_4710_1_6085 m ec60404_4710_1_123 (ec60404_4710_1_5257 m) (ec60404_4710_1_5420 m) (ec60404_4710_1_6758 m)) (ec60404_4710_1_6085 m ec60404_4710_1_426 (ec60404_4710_1_5368 m) (ec60404_4710_1_5812 m) (ec60404_4710_1_6727 m))) (ec60404_4710_1_6091 m ec60404_4710_1_205 (ec60404_4710_1_5470 m) (ec60404_4710_1_5627 m) (ec60404_4710_1_6748 m)) (ec60404_4710_1_6229 j D R z m genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_4710_1_6089 m) ec60404_4710_1_364 ec60404_4710_1_1725 ec60404_4710_1_1256 ec60404_4710_1_2450 (ec60404_4710_1_6085 m ec60404_4710_1_337 ec60404_4710_1_364 (ec60404_4710_1_5783 m) (ec60404_4710_1_6739 m)) (ec60404_4710_1_6097 m ec60404_4710_1_1080 ec60404_4710_1_1086 ec60404_4710_1_1518 ec60404_4710_1_1458 (ec60404_4710_1_6091 m ec60404_4710_1_921 ec60404_4710_1_1080 (ec60404_4710_1_5988 m) (ec60404_4710_1_6625 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_6089 m) ec60404_4710_1_1001 ec60404_4710_1_1384 (nat_lit 1) (ec60404_4710_1_6091 m ec60404_4710_1_627 ec60404_4710_1_1001 (ec60404_4710_1_5886 m) (ec60404_4710_1_6721 m)))) ec60404_4710_1_4749))

private theorem ec60404_4710_1_7808 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) (Nat.add ec60404_4710_1_4168 ec60404_4710_1_4275) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7201 j D R z genericMarker m (ec60404_4710_1_6169 z m ec60404_4710_1_3512 ec60404_4710_1_3568 Bool.true Bool.true (ec60404_4710_1_6161 z m ec60404_4710_1_3486 Bool.true (nat_lit 49) (ec60404_4710_1_6160 z m (ec60404_4710_1_5401 m) (ec60404_4710_1_5305 m) ec60404_4710_1_2087 ec60404_4710_1_2684 (ec60404_4710_1_6162 z m (ec60404_4710_1_5321 m) ec60404_4710_1_2056 (nat_lit 65536) (ec60404_4710_1_6152 z m ec60404_4710_1_1190 (ec60404_4710_1_5321 m) (ec60404_4710_1_6066 z m) (ec60404_4710_1_6519 z m))) (ec60404_4710_1_6158 z m (ec60404_4710_1_5231 m) ec60404_4710_1_379 ec60404_4710_1_1958 ec60404_4710_1_1425 (ec60404_4710_1_6156 z m ec60404_4710_1_1129 (ec60404_4710_1_5231 m) (ec60404_4710_1_6047 z m) (ec60404_4710_1_6678 z m)) (ec60404_4710_1_6834 z m)) (ec60404_4710_1_5352 m (ec60404_4710_1_5336 m (ec60404_4710_1_4960 z (ec60404_4710_1_5231 m) (ec60404_4710_1_5162 z) (ec60404_4710_1_4965 z (nat_lit 2) (ec60404_4710_1_5231 m) (ec60404_4710_1_5691 j D R z m genericMarker_1))))))) (ec60404_4710_1_6161 z m ec60404_4710_1_3519 Bool.true (nat_lit 3276799) (ec60404_4710_1_6160 z m (ec60404_4710_1_5455 m) (ec60404_4710_1_5380 m) ec60404_4710_1_2125 ec60404_4710_1_2719 (ec60404_4710_1_6162 z m (ec60404_4710_1_5382 m) ec60404_4710_1_2075 (nat_lit 65536) (ec60404_4710_1_6152 z m ec60404_4710_1_1242 (ec60404_4710_1_5382 m) (ec60404_4710_1_6113 z m) (ec60404_4710_1_6153 z m))) (ec60404_4710_1_6158 z m (ec60404_4710_1_5321 m) ec60404_4710_1_379 ec60404_4710_1_2052 ec60404_4710_1_1425 (ec60404_4710_1_6156 z m ec60404_4710_1_1190 (ec60404_4710_1_5321 m) (ec60404_4710_1_6066 z m) (ec60404_4710_1_6519 z m)) (ec60404_4710_1_6834 z m)) (ec60404_4710_1_5421 m (ec60404_4710_1_5400 m (ec60404_4710_1_4960 z (ec60404_4710_1_5321 m) (ec60404_4710_1_5162 z) (ec60404_4710_1_4965 z (nat_lit 1) (ec60404_4710_1_5321 m) (ec60404_4710_1_5764 j D R z m genericMarker_1))))))))

private theorem ec60404_4710_1_7814 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) ec60404_4710_1_4515 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) (Nat.add ec60404_4710_1_4581 ec60404_4710_1_4515) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6169 z m ec60404_4710_1_4581 ec60404_4710_1_4515 Bool.true Bool.true (ec60404_4710_1_7808 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_7960 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6089 m) (Nat.add ec60404_4710_1_4044 ec60404_4710_1_4429) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6095 m ec60404_4710_1_4044 ec60404_4710_1_4429 Bool.false Bool.true (ec60404_4710_1_6095 m ec60404_4710_1_2767 ec60404_4710_1_3548 Bool.false Bool.false (ec60404_4710_1_6095 m ec60404_4710_1_1323 ec60404_4710_1_2150 Bool.false Bool.false (ec60404_4710_1_6093 m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_364 (nat_lit 0) ec60404_4710_1_1281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_4710_1_6089 m)) (ec60404_4710_1_6091 m ec60404_4710_1_337 ec60404_4710_1_364 (ec60404_4710_1_5783 m) (ec60404_4710_1_6739 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)) (ec60404_4710_1_6093 m (ec60404_4710_1_5232 m) (ec60404_4710_1_5257 m) ec60404_4710_1_1426 ec60404_4710_1_1173 (ec60404_4710_1_6085 m ec60404_4710_1_725 (ec60404_4710_1_5232 m) (ec60404_4710_1_5904 m) (ec60404_4710_1_6709 m)) (ec60404_4710_1_6091 m ec60404_4710_1_123 (ec60404_4710_1_5257 m) (ec60404_4710_1_5420 m) (ec60404_4710_1_6758 m)) (ec60404_4710_1_5409 m))) (ec60404_4710_1_6095 m ec60404_4710_1_2333 ec60404_4710_1_2603 Bool.false Bool.false (ec60404_4710_1_6093 m (ec60404_4710_1_5332 m) (ec60404_4710_1_5368 m) ec60404_4710_1_1475 ec60404_4710_1_1322 (ec60404_4710_1_6085 m ec60404_4710_1_842 (ec60404_4710_1_5332 m) (ec60404_4710_1_5944 m) (ec60404_4710_1_6684 m)) (ec60404_4710_1_6091 m ec60404_4710_1_426 (ec60404_4710_1_5368 m) (ec60404_4710_1_5812 m) (ec60404_4710_1_6727 m)) (ec60404_4710_1_5950 m)) (ec60404_4710_1_6098 m (ec60404_4710_1_5395 m) (ec60404_4710_1_5361 m) ec60404_4710_1_1564 ec60404_4710_1_1665 (ec60404_4710_1_6085 m ec60404_4710_1_959 (ec60404_4710_1_5395 m) (ec60404_4710_1_6009 m) (ec60404_4710_1_6493 m)) (ec60404_4710_1_6091 m ec60404_4710_1_1038 (ec60404_4710_1_5361 m) (ec60404_4710_1_6048 m) (ec60404_4710_1_6090 m)) (ec60404_4710_1_5892 m)))) (ec60404_4710_1_7440 j D R z m genericMarker)

private theorem ec60404_4710_1_8021 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) (Nat.add ec60404_4710_1_4078 ec60404_4710_1_3939) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7276 j D R z m genericMarker_1 (ec60404_4710_1_7112 j D R z genericMarker m)

private theorem ec60404_4710_1_8220 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (ec60404_4710_1_5395 m) (ec60404_4710_1_5530 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec60404_4710_1_1071 (ec60404_4710_1_6078 m) (Nat.add ec60404_4710_1_4044 ec60404_4710_1_4429) (ec60404_4710_1_5395 m) (ec60404_4710_1_5530 m) (ec60404_4710_1_1100 ec60404_4710_1_959) (Nat.add ec60404_4710_1_1212 ec60404_4710_1_1448) (ec60404_4710_1_6091 m ec60404_4710_1_959 (ec60404_4710_1_5395 m) (ec60404_4710_1_6009 m) (ec60404_4710_1_6493 m)) (ec60404_4710_1_6096 m (ec60404_4710_1_5470 m) ec60404_4710_1_1086 ec60404_4710_1_1212 ec60404_4710_1_1448 (ec60404_4710_1_6085 m ec60404_4710_1_205 (ec60404_4710_1_5470 m) (ec60404_4710_1_5627 m) (ec60404_4710_1_6748 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_4710_1_6089 m) ec60404_4710_1_1001 ec60404_4710_1_1392 (nat_lit 1) (ec60404_4710_1_6085 m ec60404_4710_1_627 ec60404_4710_1_1001 (ec60404_4710_1_5886 m) (ec60404_4710_1_6721 m)))) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_4710_1_7960 j D R z m genericMarker)

private theorem ec60404_4710_1_8230 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_5482 m) (ec60404_4710_1_5328 m) → False :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_4710_1_5482 m) (ec60404_4710_1_5328 m)) (ec60404_4710_1_5530 m) (ec60404_4710_1_5395 m) (ec60404_4710_1_237 (ec60404_4710_1_5433 m) (ec60404_4710_1_5328 m) (ec60404_4710_1_6180 j D R z m genericMarker)) (ec60404_4710_1_8220 j D R z m genericMarker)

private theorem ec60404_4710_1_8231 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → @LT.lt Real Real.instLT (ec60404_4710_1_5328 m) (ec60404_4710_1_5482 m) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec60404_4710_1_5482 m) (ec60404_4710_1_5328 m) (ec60404_4710_1_8230 j D R z m genericMarker)

private theorem ec60404_4710_1_8388 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6206 m) (Nat.add ec60404_4710_1_1191 ec60404_4710_1_1595) Bool.true :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6209 m (ec60404_4710_1_5328 m) (ec60404_4710_1_5482 m) ec60404_4710_1_1191 ec60404_4710_1_1595 (ec60404_4710_1_6204 m ec60404_4710_1_66 (ec60404_4710_1_5328 m) (ec60404_4710_1_5647 m) (ec60404_4710_1_6787 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_4710_1_6206 m) (ec60404_4710_1_5433 m) ec60404_4710_1_1523 (nat_lit 2) (ec60404_4710_1_6714 m)) (ec60404_4710_1_8231 j D R z m genericMarker)

private theorem ec60404_4710_1_8582 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6206 m) (Nat.add ec60404_4710_1_2620 ec60404_4710_1_2287) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6213 m ec60404_4710_1_2620 ec60404_4710_1_2287 Bool.false Bool.true (ec60404_4710_1_6211 m ec60404_4710_1_2589 Bool.false (nat_lit 3) (ec60404_4710_1_6212 m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_4710_1_5391 m) (ec60404_4710_1_5345 m)) (ec60404_4710_1_5561 m) ec60404_4710_1_2064 ec60404_4710_1_1157 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_4710_1_6206 m) (ec60404_4710_1_5391 m) (ec60404_4710_1_5345 m) ec60404_4710_1_1224 ec60404_4710_1_1260 (ec60404_4710_1_6204 m ec60404_4710_1_190 (ec60404_4710_1_5391 m) (ec60404_4710_1_5761 m) (ec60404_4710_1_6777 m)) (ec60404_4710_1_6204 m ec60404_4710_1_258 (ec60404_4710_1_5345 m) (ec60404_4710_1_5842 m) (ec60404_4710_1_6768 m))) (ec60404_4710_1_6203 m (nat_lit 1) (ec60404_4710_1_5561 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 152)) (ec60404_4710_1_6798 m)) ((ec60404_4710_1_5537 m).2.2.2.2.2.2.2.2.2.2.1 (ec60404_4710_1_5986 z m)))) (ec60404_4710_1_8388 j D R z m genericMarker)

private theorem ec60404_4710_1_8667 :
    ∀ (j D : Nat) (R : Real) (z m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6206 m) (Nat.add ec60404_4710_1_2101 ec60404_4710_1_3537) (Bool.or Bool.false Bool.true) :=
  fun (j D : Nat) (R : Real) (z m : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_6213 m ec60404_4710_1_2101 ec60404_4710_1_3537 Bool.false Bool.true (ec60404_4710_1_6211 m ec60404_4710_1_2029 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_4710_1_6206 m) (ec60404_4710_1_5561 m) (ec60404_4710_1_5335 m) ec60404_4710_1_1137 ec60404_4710_1_1326 (ec60404_4710_1_6204 m (nat_lit 1) (ec60404_4710_1_5561 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 152)) (ec60404_4710_1_6798 m)) (ec60404_4710_1_6203 m ec60404_4710_1_461 (ec60404_4710_1_5335 m) (ec60404_4710_1_5909 m) (ec60404_4710_1_6750 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec60404_4710_1_5504 m) (ec60404_4710_1_5239 m) (Real.pow_div_factorial_le_exp (ec60404_4710_1_111 (ec60404_4710_1_5225 z m)) (@Nat.cast_nonneg' Real ec60404_4710_1_217 Real.partialOrder ec60404_4710_1_146 Real.instZeroLEOneClass (ec60404_4710_1_5225 z m)) (ec60404_4710_1_5225 z m)) (ec60404_4710_1_5986 z m)))) (ec60404_4710_1_8582 j D R z m genericMarker)

private theorem ec60404_4710_1_8730 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) (Nat.add ec60404_4710_1_4581 ec60404_4710_1_4515) (Bool.or Bool.true Bool.true) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ ec60404_4710_1_7814 j D R z genericMarker m genericMarker_1 (ec60404_4710_1_8021 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9201 :
    ∀ (z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_4710_1_6149 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6163 z m

private theorem ec60404_4710_1_9202 :
    ∀ (z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) (Nat.add k l) (Bool.or s t) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6169 z m

private theorem ec60404_4710_1_9203 :
    ∀ (z m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 71362384635297994056782920125723327692236392200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 71362384635297994056782920125723327692236392200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 71362384635297994056782920125723327692236392200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_4710_1_1280 d) :=
  fun (z m : Nat) ↦ ec60404_4710_1_6156 z m

private theorem ec60404_4710_1_9204 :
    ∀ (z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_4710_1_6149 z m) (Nat.mul (Nat.succ n) k) s :=
  fun (z m : Nat) ↦ ec60404_4710_1_6161 z m

private theorem ec60404_4710_1_9205 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → Not (ec60404_4710_1_21 (ec60404_4710_1_5390 m) (ec60404_4710_1_5222 m)) → False :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (h : Not (ec60404_4710_1_21 (ec60404_4710_1_5390 m) (ec60404_4710_1_5222 m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 71362384635297994056782920125723327692236392200) ec60404_4710_1_1280 (ec60404_4710_1_6143 z m) (Nat.add ec60404_4710_1_4576 ec60404_4710_1_4709) (ec60404_4710_1_9202 z m ec60404_4710_1_4576 ec60404_4710_1_4709 Bool.true Bool.true (ec60404_4710_1_9202 z m ec60404_4710_1_3838 ec60404_4710_1_4407 Bool.true Bool.true (ec60404_4710_1_9202 z m ec60404_4710_1_3056 ec60404_4710_1_2544 Bool.false Bool.true (ec60404_4710_1_9204 z m ec60404_4710_1_3013 Bool.false (nat_lit 49) (ec60404_4710_1_6170 z m (ec60404_4710_1_5470 m) (ec60404_4710_1_5354 m) ec60404_4710_1_1428 ec60404_4710_1_2422 (ec60404_4710_1_6152 z m ec60404_4710_1_203 (ec60404_4710_1_5470 m) (ec60404_4710_1_5566 m) (ec60404_4710_1_6810 z m)) (ec60404_4710_1_6158 z m (ec60404_4710_1_5257 m) ec60404_4710_1_1086 ec60404_4710_1_1328 ec60404_4710_1_1655 (ec60404_4710_1_9203 z m (nat_lit 1) (ec60404_4710_1_5257 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 71362384635297994056782920125723327692236392200)) (ec60404_4710_1_6828 z m)) (ec60404_4710_1_6799 z m)) (ec60404_4710_1_223 (ec60404_4710_1_5433 m) (ec60404_4710_1_5213 m) (ec60404_4710_1_6180 j D R z m genericMarker_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 152) ec60404_4710_1_1088 (ec60404_4710_1_6182 m) (Nat.add ec60404_4710_1_4395 ec60404_4710_1_4380) (ec60404_4710_1_5433 m) (ec60404_4710_1_5273 m) ec60404_4710_1_1523 (Nat.mul (nat_lit 2) ec60404_4710_1_1375) (ec60404_4710_1_6714 m) (ec60404_4710_1_6208 m (ec60404_4710_1_5213 m) ec60404_4710_1_1375 (nat_lit 2) (ec60404_4710_1_6204 m ec60404_4710_1_577 (ec60404_4710_1_5213 m) (ec60404_4710_1_5961 m) (ec60404_4710_1_6740 m))) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.true (ec60404_4710_1_7376 m (ec60404_4710_1_6213 m ec60404_4710_1_3490 ec60404_4710_1_3914 Bool.true Bool.true (ec60404_4710_1_6213 m ec60404_4710_1_2340 ec60404_4710_1_2540 Bool.false Bool.true (ec60404_4710_1_6210 m (ec60404_4710_1_5290 m) (ec60404_4710_1_5328 m) ec60404_4710_1_1624 ec60404_4710_1_1165 (ec60404_4710_1_6204 m ec60404_4710_1_1032 (ec60404_4710_1_5290 m) (ec60404_4710_1_6146 m) (ec60404_4710_1_6201 m)) (ec60404_4710_1_6203 m ec60404_4710_1_66 (ec60404_4710_1_5328 m) (ec60404_4710_1_5647 m) (ec60404_4710_1_6787 m)) (ec60404_4710_1_5219 m)) (ec60404_4710_1_6211 m ec60404_4710_1_2500 Bool.true (nat_lit 3) (ec60404_4710_1_6209 m (ec60404_4710_1_5308 m) (ec60404_4710_1_5461 m) ec60404_4710_1_1562 ec60404_4710_1_1438 (ec60404_4710_1_6204 m ec60404_4710_1_949 (ec60404_4710_1_5308 m) (ec60404_4710_1_6127 m) (ec60404_4710_1_6533 m)) (ec60404_4710_1_6203 m ec60404_4710_1_759 (ec60404_4710_1_5461 m) (ec60404_4710_1_5984 m) (ec60404_4710_1_6724 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec60404_4710_1_5222 m) (ec60404_4710_1_5390 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec60404_4710_1_5390 m) (ec60404_4710_1_5222 m) h) (ec60404_4710_1_5637 z m))))) (ec60404_4710_1_8667 j D R z m genericMarker_1))))))) (ec60404_4710_1_9202 z m ec60404_4710_1_1511 ec60404_4710_1_1605 Bool.true Bool.false (ec60404_4710_1_9204 z m ec60404_4710_1_1452 Bool.true (nat_lit 17840596158824498497754088008727288850258329529) (ec60404_4710_1_6160 z m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_232 (nat_lit 0) ec60404_4710_1_1362 (ec60404_4710_1_9201 z m) (ec60404_4710_1_6827 z m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec60404_4710_1_9204 z m ec60404_4710_1_1516 Bool.false (nat_lit 49) (ec60404_4710_1_6168 z m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_4710_1_364 (nat_lit 0) ec60404_4710_1_1470 (ec60404_4710_1_9201 z m) (ec60404_4710_1_9203 z m ec60404_4710_1_278 ec60404_4710_1_364 (ec60404_4710_1_5760 m) (ec60404_4710_1_6801 z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false))))) (ec60404_4710_1_7362 j D R z m genericMarker_1)) (ec60404_4710_1_8730 j D R z genericMarker m genericMarker_1)) (@Eq.refl Bool Bool.true)

private theorem ec60404_4710_1_9206 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ec60404_4710_1_21 (ec60404_4710_1_5390 m) (ec60404_4710_1_5222 m) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ @Classical.byContradiction (ec60404_4710_1_21 (ec60404_4710_1_5390 m) (ec60404_4710_1_5222 m)) (ec60404_4710_1_9205 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9207 :
    ∀ (j D : Nat) (R : Real) (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ec60404_4710_1_21 (ec60404_4710_1_5372 z m) (ec60404_4710_1_5329 z m) :=
  fun (j D : Nat) (R : Real) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) ↦ @id (ec60404_4710_1_21 (ec60404_4710_1_5372 z m) (ec60404_4710_1_5329 z m)) (ec60404_4710_1_9206 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9618 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T tiny : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m))))) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → @LT.lt Real (@Preorder.toLT Real Real.instPreorder) (ec60404_4710_1_5975 j D R z m T tiny) (ec60404_4710_1_5329 z m) :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T tiny : Real) (hT : ec60404_4710_1_21 ec60404_4710_1_232 T) (hT' : ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m)))))) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ ec60404_4710_1_9617_q847 j D hj hd R hr z genericMarker m genericMarker_1 T tiny hT hT' ht ht' (ec60404_4710_1_9207 j D R z genericMarker m genericMarker_1)

private theorem ec60404_4710_1_9619 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T tiny : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m))))) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → ec60404_4710_1_4873 j D (ec60404_4710_1_5225 z m) R T tiny :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) (m : Nat) (genericMarker_1 : ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m) (T tiny : Real) (hT : ec60404_4710_1_21 ec60404_4710_1_232 T) (hT' : ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m)))))) (ht : @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny) (ht' : ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m))) ↦ @id (ec60404_4710_1_4873 j D (ec60404_4710_1_5225 z m) R T tiny) (ec60404_4710_1_9618 j D hj hd R hr z genericMarker m genericMarker_1 T tiny hT hT' ht ht')

private theorem ec60404_4710_1_9621 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → @Filter.Eventually Nat (fun (m : Nat) ↦ ∀ (T tiny : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_9620 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_9620 z m))))) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_9620 z m)) → ec60404_4710_1_4873 j D (OAI.NumberTheory.Transcendence.Exponential.ME.Param.L (ec60404_4710_1_9620 z m)) R T tiny) ec60404_4710_1_51 :=
  fun (j D : Nat) (hj : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D) (R : Real) (hr : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R) (z : Nat) (genericMarker : ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z) ↦ @ec60404_4710_1_159 (fun (m : Nat) ↦ ∀ (T tiny : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_9620 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_9620 z m))))) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_9620 z m)) → ec60404_4710_1_4873 j D (OAI.NumberTheory.Transcendence.Exponential.ME.Param.L (ec60404_4710_1_9620 z m)) R T tiny) (ec60404_4710_1_5153 j D R z) (ec60404_4710_1_9619 j D hj hd R hr z genericMarker)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private theorem lw_small (j D : ℕ) (hj : 0 < j) (hd : 0 < D) (R : ℝ) (hr : 1 ≤ R) :
    ∀ᶠ p : Param in large, ∀ T tiny : ℝ, 1 ≤ T → T ≤ Real.exp ((p.k : ℝ) / p.1) →
      0 < tiny → tiny ≤ p.goal →
      LW.Small j D p.L R T tiny := by
  apply iterated
  exact (@ec60404_4710_1_159 (fun (z : Nat) ↦ @Filter.Eventually Nat (fun (m : Nat) ↦ ∀ (T tiny : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_9622 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_9622 z m))))) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_9622 z m)) → ec60404_4710_1_40 j D (OAI.NumberTheory.Transcendence.Exponential.ME.Param.L (ec60404_4710_1_9622 z m)) R T tiny) ec60404_4710_1_51) (ec60404_4710_1_4721 j D R) (ec60404_4710_1_9621 j D hj hd R hr))

private theorem ec60404_5613_1_57 :
    ∀ (K : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) c) :=
  fun (K : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec60404_5613_1_52 K)

private theorem ec60404_5613_1_58 :
    ∀ (i : Nat) (y a b c : Real), @Eq Real (ec60404_5613_1_54 i) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y) c :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_5613_1_54 i)

private theorem ec60404_5613_1_61 :
    ∀ (i : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) a) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) c) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec60404_5613_1_54 i)

private theorem ec60404_5613_1_69 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec60404_5613_1_39 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec60404_5613_1_39

private theorem ec60404_5613_1_72 :
    ∀ (i : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) c) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec60404_5613_1_54 i)

private theorem ec60404_5613_1_78 :
    ∀ (K : Nat) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) y) b → @Eq Real x y → @Eq Real a b :=
  fun (K : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_5613_1_52 K)

private theorem ec60404_5613_1_81 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec60404_5613_1_86 :
    ∀ {p : Nat → Prop} (events : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec60404_5613_1_39), (∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec60404_5613_1_39 events i → p i) → @Filter.Eventually Nat p ec60404_5613_1_39 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.enter Nat ec60404_5613_1_39

private theorem ec60404_5613_1_90 :
    ∀ (K : Nat) (y a b c : Real), @Eq Real (ec60404_5613_1_52 K) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) y) c :=
  fun (K : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_5613_1_52 K)

private theorem ec60404_5613_1_91 :
    @ZeroLEOneClass Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real Real.semiring)) (@AddMonoidWithOne.toOne Real (@AddCommMonoidWithOne.toAddMonoidWithOne Real (@NonAssocSemiring.toAddCommMonoidWithOne Real (@Semiring.toNonAssocSemiring Real Real.semiring)))) (@Preorder.toLE Real (@PartialOrder.toPreorder Real Real.partialOrder)) :=
  @IsStrictOrderedRing.toZeroLEOneClass Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing

private theorem ec60404_5613_1_93 :
    @PosMulStrictMono Real (@Distrib.toMul Real (@instDistribOfSemiring Real Real.semiring)) (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real Real.semiring)) (@PartialOrder.toPreorder Real Real.partialOrder) :=
  @IsStrictOrderedRing.toPosMulStrictMono Real Real.semiring Real.partialOrder Real.instIsStrictOrderedRing

private theorem ec60404_5613_1_97 :
    ∀ (i : Nat), @Eq Real (ec60404_5613_1_54 i) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_5613_1_54 i)

private theorem ec60404_5613_1_98 :
    ∀ (K : Nat), @Eq Real (ec60404_5613_1_52 K) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (K : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_5613_1_52 K)

private theorem ec60404_5613_1_100 :
    @AddLeftMono Real (@AddZero.toAdd Real (@AddZeroClass.toAddZero Real (@AddMonoid.toAddZeroClass Real (@AddCommMonoid.toAddMonoid Real Real.instAddCommMonoid)))) (@Preorder.toLE Real Real.instPreorder) :=
  @IsOrderedAddMonoid.toAddLeftMono Real Real.instAddCommMonoid Real.instPreorder Real.instIsOrderedAddMonoid

private theorem ec60404_5613_1_101 :
    ∀ {a b : Real} [inst : Preorder Real] [@PosMulStrictMono Real (@MulZeroClass.toMul Real (@instMulZeroClassOfSemiring Real Real.semiring)) (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real Real.semiring)) inst], @LT.lt Real (@Preorder.toLT Real inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real Real.semiring)))) a → @LT.lt Real (@Preorder.toLT Real inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real Real.semiring)))) b → @LT.lt Real (@Preorder.toLT Real inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real Real.semiring)))) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@instMulZeroClassOfSemiring Real Real.semiring))) a b) :=
  @mul_pos Real (@instMulZeroClassOfSemiring Real Real.semiring)

private theorem ec60404_5613_1_106 :
    ∀ {a : Real} [@PosMulStrictMono Real (@MulZeroClass.toMul Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@Semiring.toMonoidWithZero Real Real.semiring)))) (@MulZeroClass.toZero Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@Semiring.toMonoidWithZero Real Real.semiring)))) (@PartialOrder.toPreorder Real Real.partialOrder)] [@ZeroLEOneClass Real (@MulZeroClass.toZero Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@Semiring.toMonoidWithZero Real Real.semiring)))) (@MulOne.toOne Real (@MulOneClass.toMulOne Real (@MulZeroOneClass.toMulOneClass Real (@MonoidWithZero.toMulZeroOneClass Real (@Semiring.toMonoidWithZero Real Real.semiring))))) (@Preorder.toLE Real (@PartialOrder.toPreorder Real Real.partialOrder))], @LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real Real.partialOrder)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@Semiring.toMonoidWithZero Real Real.semiring)))))) a → ∀ (n : Nat), @LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real Real.partialOrder)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@Semiring.toMonoidWithZero Real Real.semiring)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@MonoidWithZero.toMonoid Real (@Semiring.toMonoidWithZero Real Real.semiring))))) a n) :=
  @pow_pos Real (@Semiring.toMonoidWithZero Real Real.semiring) Real.partialOrder

private theorem ec60404_5613_1_110 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec60404_5613_1_81 (nat_lit 64)

private theorem ec60404_5613_1_111 :
    ∀ (i : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_54 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_54 i) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_54 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_54 i) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_54 i) → @LE.le Real Real.instLE (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_54 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_54 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_54 i)

private theorem ec60404_5613_1_112 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec60404_5613_1_64 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec60404_5613_1_64) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec60404_5613_1_64) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec60404_5613_1_64

private theorem ec60404_5613_1_113 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@Nat.cast Real Real.instNatCast ec60404_5613_1_64) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false ec60404_5613_1_64 (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec60404_5613_1_64

private theorem ec60404_5613_1_115 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec60404_5613_1_81 (nat_lit 1)

private theorem ec60404_5613_1_120 :
    ∀ (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec60404_5613_1_92 n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec60404_5613_1_92) n) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec60404_5613_1_92

private theorem ec60404_5613_1_131 :
    @Eq Real ec60404_5613_1_127 ec60404_5613_1_127 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec60404_5613_1_127

private theorem ec60404_5613_1_133 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_5613_1_63), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_63 s ec60404_5613_1_63 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec60404_5613_1_63

private theorem ec60404_5613_1_138 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_5613_1_71) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec60404_5613_1_71

private theorem ec60404_5613_1_139 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_5613_1_71) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_5613_1_71 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec60404_5613_1_71

private theorem ec60404_5613_1_140 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_5613_1_63) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_63 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_63 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_63 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec60404_5613_1_63

private theorem ec60404_5613_1_145 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_5613_1_63) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_63 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_63 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_63 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec60404_5613_1_63

private theorem ec60404_5613_1_151 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_5613_1_63) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_63 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_63 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec60404_5613_1_63

private theorem ec60404_5613_1_155 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_5613_1_71) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_5613_1_71 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_5613_1_71 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec60404_5613_1_71 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_5613_1_71 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec60404_5613_1_71

private theorem ec60404_5613_1_161 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_5613_1_71), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 s ec60404_5613_1_71 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec60404_5613_1_71

private theorem ec60404_5613_1_162 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec60404_5613_1_71) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_5613_1_71 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_71 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec60404_5613_1_71

private theorem ec60404_5613_1_195 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_5613_1_128) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_5613_1_128 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_5613_1_128 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12582916) ec60404_5613_1_128 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_5613_1_128 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12582916) ec60404_5613_1_128

private theorem ec60404_5613_1_201 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_5613_1_150) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec60404_5613_1_150

private theorem ec60404_5613_1_203 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_5613_1_150) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec60404_5613_1_150 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec60404_5613_1_150

private theorem ec60404_5613_1_207 :
    ∀ (y : Real), @LT.lt Real Real.instLT ec60404_5613_1_171 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) y ec60404_5613_1_171) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.grew ec60404_5613_1_171

private theorem ec60404_5613_1_209 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_5613_1_150) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_150 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec60404_5613_1_150

private theorem ec60404_5613_1_219 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_5613_1_128) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_5613_1_128 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_128 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12582916) ec60404_5613_1_128

private theorem ec60404_5613_1_223 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_5613_1_128) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12582916) ec60404_5613_1_128

private theorem ec60404_5613_1_229 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_5613_1_128) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_5613_1_128 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_128 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12582916) ec60404_5613_1_128

private theorem ec60404_5613_1_230 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_5613_1_150) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_150 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec60404_5613_1_150

private theorem ec60404_5613_1_237 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec60404_5613_1_169 b → @LT.lt Real Real.instLT b c → @LT.lt Real Real.instLT ec60404_5613_1_169 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec60404_5613_1_169

private theorem ec60404_5613_1_238 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec60404_5613_1_150), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 s ec60404_5613_1_150 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec60404_5613_1_150

private theorem ec60404_5613_1_245 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec60404_5613_1_128), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 s ec60404_5613_1_128 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12582916) ec60404_5613_1_128

private theorem ec60404_5613_1_252 :
    ∀ (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_5613_1_186 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_5613_1_186 n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_5613_1_186 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_5613_1_186 n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_5613_1_186 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec60404_5613_1_186))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_5613_1_186 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec60404_5613_1_186 → @LE.le Real Real.instLE ec60404_5613_1_186 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_5613_1_186 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec60404_5613_1_186

private theorem ec60404_5613_1_257 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_5613_1_189) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_5613_1_189 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_189 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83888720) ec60404_5613_1_189

private theorem ec60404_5613_1_259 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_5613_1_189) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_5613_1_189 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_5613_1_189 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 83888720) ec60404_5613_1_189 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_5613_1_189 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83888720) ec60404_5613_1_189

private theorem ec60404_5613_1_262 :
    ∀ (d : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec60404_5613_1_53 d) ec60404_5613_1_127) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_53 d) ec60404_5613_1_127) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec60404_5613_1_53 d) ec60404_5613_1_127

private theorem ec60404_5613_1_274 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_5613_1_189) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83888720) ec60404_5613_1_189

private theorem ec60404_5613_1_280 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_5613_1_189), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 s ec60404_5613_1_189 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83888720) ec60404_5613_1_189

private theorem ec60404_5613_1_286 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec60404_5613_1_189) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_5613_1_189 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_189 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83888720) ec60404_5613_1_189

private theorem ec60404_5613_1_293 :
    ∀ (K : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec60404_5613_1_127 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) ec60404_5613_1_127) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) c) :=
  fun (K : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec60404_5613_1_52 K) ec60404_5613_1_127

private theorem ec60404_5613_1_306 :
    ∀ (i : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec60404_5613_1_127 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) ec60404_5613_1_127) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) c) :=
  fun (i : Nat) ↦ ec60404_5613_1_61 i ec60404_5613_1_127

private theorem ec60404_5613_1_317 :
    @LE.le Real Real.instLE ec60404_5613_1_170 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec60404_5613_1_170 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec60404_5613_1_336 :
    ∀ (i : Nat), @Eq Real (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_5613_1_54 i) ec60404_5613_1_171) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_54 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_5613_1_171)) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule (ec60404_5613_1_54 i) ec60404_5613_1_171

private theorem ec60404_5613_1_340 :
    ∀ (K : Nat), @Eq Real (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_5613_1_52 K) ec60404_5613_1_171) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_52 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec60404_5613_1_171)) :=
  fun (K : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sub_rule (ec60404_5613_1_52 K) ec60404_5613_1_171

private theorem ec60404_5613_1_383 :
    ∀ (i K : Nat) (y a b c : Real), @Eq Real (ec60404_5613_1_380 i K) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_380 i K) y) c :=
  fun (i K : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_5613_1_380 i K)

private theorem ec60404_5613_1_408 :
    ∀ (d : Nat) (y a b c : Real), @Eq Real (ec60404_5613_1_401 d) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y) c :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_5613_1_401 d)

private theorem ec60404_5613_1_409 :
    ∀ (d : Nat), @Eq Real (ec60404_5613_1_401 d) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_5613_1_401 d)

private theorem ec60404_5613_1_414 :
    ∀ (d : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LE.le Real Real.instLE (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_401 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_401 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_401 d)

private theorem ec60404_5613_1_423 :
    ∀ (d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_401 d) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_401 d) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_401 d)

private theorem ec60404_5613_1_451 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_5613_1_54 i) ec60404_5613_1_171) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_207 (ec60404_5613_1_54 i) (ec60404_5613_1_112 i hi).1

private theorem ec60404_5613_1_452 :
    ∀ (K : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_5613_1_52 K) ec60404_5613_1_171) :=
  fun (K : Nat) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) ↦ ec60404_5613_1_207 (ec60404_5613_1_52 K) (ec60404_5613_1_112 K hk).1

private theorem ec60404_5613_1_455 :
    ∀ (i K : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_392 K) b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_392 K)) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) c) :=
  fun (i K : Nat) ↦ ec60404_5613_1_61 i (ec60404_5613_1_392 K)

private theorem ec60404_5613_1_470 :
    @Eq Real ec60404_5613_1_171 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec60404_5613_1_171 ec60404_5613_1_127 Bool.false (nat_lit 1) ec60404_5613_1_113

private theorem ec60404_5613_1_496 :
    ∀ (d : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec60404_5613_1_127 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) ec60404_5613_1_127) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) c) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec60404_5613_1_401 d) ec60404_5613_1_127

private theorem ec60404_5613_1_554 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec60404_5613_1_426) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec60404_5613_1_127)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec60404_5613_1_426 ec60404_5613_1_127 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec60404_5613_1_566 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_171 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_5613_1_171 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_470

private theorem ec60404_5613_1_635 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_63 ec60404_5613_1_595 ec60404_5613_1_63 ec60404_5613_1_595 :=
  ec60404_5613_1_133 ec60404_5613_1_595

private theorem ec60404_5613_1_636 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_63 ec60404_5613_1_595 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_63 ec60404_5613_1_595) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_63 d) :=
  ec60404_5613_1_145 ec60404_5613_1_595

private theorem ec60404_5613_1_637 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_63 ec60404_5613_1_595 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_63 ec60404_5613_1_595) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_63 d) :=
  ec60404_5613_1_140 ec60404_5613_1_595

private theorem ec60404_5613_1_648 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_96 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608

private theorem ec60404_5613_1_653 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608 ec60404_5613_1_96 ec60404_5613_1_608 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608

private theorem ec60404_5613_1_660 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_96 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608

private theorem ec60404_5613_1_672 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_5613_1_657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_5613_1_657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_5613_1_657

private theorem ec60404_5613_1_679 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_5613_1_657 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec60404_5613_1_657 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec60404_5613_1_657

private theorem ec60404_5613_1_724 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_651 d) ec60404_5613_1_150 (ec60404_5613_1_651 d) :=
  fun (d : Nat) ↦ ec60404_5613_1_238 (ec60404_5613_1_651 d)

private theorem ec60404_5613_1_725 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_651 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_651 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_150 d_1) :=
  fun (d : Nat) ↦ ec60404_5613_1_209 (ec60404_5613_1_651 d)

private theorem ec60404_5613_1_726 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_667 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_667 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_150 d_1) :=
  fun (d : Nat) ↦ ec60404_5613_1_209 (ec60404_5613_1_667 d)

private theorem ec60404_5613_1_728 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_667 d) ec60404_5613_1_150 (ec60404_5613_1_667 d) :=
  fun (d : Nat) ↦ ec60404_5613_1_238 (ec60404_5613_1_667 d)

private theorem ec60404_5613_1_732 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_651 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_651 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_150 d_1) :=
  fun (d : Nat) ↦ ec60404_5613_1_230 (ec60404_5613_1_651 d)

private theorem ec60404_5613_1_736 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_667 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_667 d) d_1 t :=
  fun (d : Nat) ↦ ec60404_5613_1_201 (ec60404_5613_1_667 d)

private theorem ec60404_5613_1_740 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_667 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_667 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_150 d_1) :=
  fun (d : Nat) ↦ ec60404_5613_1_230 (ec60404_5613_1_667 d)

private theorem ec60404_5613_1_742 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_651 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_651 d) d_1 t :=
  fun (d : Nat) ↦ ec60404_5613_1_201 (ec60404_5613_1_651 d)

private theorem ec60404_5613_1_751 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_744 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_744 d)

private theorem ec60404_5613_1_752 :
    ∀ (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_720 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_720 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_720 d) (Nat.add k l) (Bool.or s t) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_720 d)

private theorem ec60404_5613_1_753 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_720 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_720 d)

private theorem ec60404_5613_1_756 :
    ∀ (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_744 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_744 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_744 d) (Nat.add k l) (Bool.or s t) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_744 d)

private theorem ec60404_5613_1_766 :
    ∀ (K d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_696 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_696 K) d t :=
  fun (K : Nat) ↦ ec60404_5613_1_201 (ec60404_5613_1_696 K)

private theorem ec60404_5613_1_767 :
    ∀ (K d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_697 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_697 K) d t :=
  fun (K : Nat) ↦ ec60404_5613_1_201 (ec60404_5613_1_697 K)

private theorem ec60404_5613_1_772 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_698 i) ec60404_5613_1_150 (ec60404_5613_1_698 i) :=
  fun (i : Nat) ↦ ec60404_5613_1_238 (ec60404_5613_1_698 i)

private theorem ec60404_5613_1_773 :
    ∀ (K d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_697 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_697 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_150 d) :=
  fun (K : Nat) ↦ ec60404_5613_1_209 (ec60404_5613_1_697 K)

private theorem ec60404_5613_1_775 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_695 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_695 i) d t :=
  fun (i : Nat) ↦ ec60404_5613_1_201 (ec60404_5613_1_695 i)

private theorem ec60404_5613_1_776 :
    ∀ (K d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_696 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_696 K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_150 d) :=
  fun (K : Nat) ↦ ec60404_5613_1_230 (ec60404_5613_1_696 K)

private theorem ec60404_5613_1_778 :
    ∀ (K d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_696 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_696 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_150 d) :=
  fun (K : Nat) ↦ ec60404_5613_1_209 (ec60404_5613_1_696 K)

private theorem ec60404_5613_1_780 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_695 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_695 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_150 d) :=
  fun (i : Nat) ↦ ec60404_5613_1_209 (ec60404_5613_1_695 i)

private theorem ec60404_5613_1_781 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_698 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_698 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_150 d) :=
  fun (i : Nat) ↦ ec60404_5613_1_209 (ec60404_5613_1_698 i)

private theorem ec60404_5613_1_782 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_695 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_695 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_150 d) :=
  fun (i : Nat) ↦ ec60404_5613_1_230 (ec60404_5613_1_695 i)

private theorem ec60404_5613_1_787 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_695 i) ec60404_5613_1_150 (ec60404_5613_1_695 i) :=
  fun (i : Nat) ↦ ec60404_5613_1_238 (ec60404_5613_1_695 i)

private theorem ec60404_5613_1_788 :
    ∀ (K : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_696 K) ec60404_5613_1_150 (ec60404_5613_1_696 K) :=
  fun (K : Nat) ↦ ec60404_5613_1_238 (ec60404_5613_1_696 K)

private theorem ec60404_5613_1_791 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_698 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_698 i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_150 d) :=
  fun (i : Nat) ↦ ec60404_5613_1_230 (ec60404_5613_1_698 i)

private theorem ec60404_5613_1_792 :
    ∀ (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_698 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_698 i) d t :=
  fun (i : Nat) ↦ ec60404_5613_1_201 (ec60404_5613_1_698 i)

private theorem ec60404_5613_1_795 :
    ∀ (K : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_697 K) ec60404_5613_1_150 (ec60404_5613_1_697 K) :=
  fun (K : Nat) ↦ ec60404_5613_1_238 (ec60404_5613_1_697 K)

private theorem ec60404_5613_1_796 :
    ∀ (K d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_697 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_697 K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_150 d) :=
  fun (K : Nat) ↦ ec60404_5613_1_230 (ec60404_5613_1_697 K)

private theorem ec60404_5613_1_798 :
    ∀ (K : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_779 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (K : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_779 K)

private theorem ec60404_5613_1_799 :
    ∀ (K k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_768 K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_768 K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_768 K) (Nat.add k l) (Bool.or s t) :=
  fun (K : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_768 K)

private theorem ec60404_5613_1_800 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_783 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_783 i)

private theorem ec60404_5613_1_801 :
    ∀ (K : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_768 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (K : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_768 K)

private theorem ec60404_5613_1_802 :
    ∀ (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_783 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_783 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_783 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_783 i)

private theorem ec60404_5613_1_803 :
    ∀ (K k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_779 K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_779 K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_779 K) (Nat.add k l) (Bool.or s t) :=
  fun (K : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_779 K)

private theorem ec60404_5613_1_804 :
    ∀ (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_784 i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_784 i)

private theorem ec60404_5613_1_805 :
    ∀ (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_784 i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_784 i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_784 i) (Nat.add k l) (Bool.or s t) :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_784 i)

private theorem ec60404_5613_1_809 :
    @LE.le Real Real.instLE ec60404_5613_1_176 ec60404_5613_1_426 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec60404_5613_1_426 ec60404_5613_1_176 ec60404_5613_1_554

private theorem ec60404_5613_1_949 :
    ∀ (i K d : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec60404_5613_1_944 i K d) → @LE.le Real Real.instLE x (ec60404_5613_1_944 i K d) :=
  fun (i K d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft (ec60404_5613_1_944 i K d)

private theorem ec60404_5613_1_950 :
    ∀ (i K d : Nat), @LE.le Real Real.instLE (ec60404_5613_1_944 i K d) (ec60404_5613_1_944 i K d) :=
  fun (i K d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec60404_5613_1_944 i K d)

private theorem ec60404_5613_1_951 :
    ∀ (i K d : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec60404_5613_1_944 i K d) → @LE.le Real Real.instLE y (ec60404_5613_1_944 i K d) :=
  fun (i K d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight (ec60404_5613_1_944 i K d)

private theorem ec60404_5613_1_955 :
    ∀ (i K d n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_944 i K d) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_944 i K d) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (i K d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false (ec60404_5613_1_944 i K d)

private theorem ec60404_5613_1_958 :
    ∀ (i K d : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_944 i K d) → @LT.lt Real Real.instLT (ec60404_5613_1_944 i K d) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (i K d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_944 i K d)

private theorem ec60404_5613_1_960 :
    ∀ (i K d : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec60404_5613_1_944 i K d) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec60404_5613_1_944 i K d)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec60404_5613_1_944 i K d)) :=
  fun (i K d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec60404_5613_1_944 i K d) (nat_lit 1048576)

private theorem ec60404_5613_1_961 :
    ∀ (i K d n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_944 i K d) n x → @LT.lt Real Real.instLT (ec60404_5613_1_944 i K d) x :=
  fun (i K d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec60404_5613_1_944 i K d)

private theorem ec60404_5613_1_1069 :
    ∀ (i K d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1033 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1033 i K d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_71 d_1) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_139 (ec60404_5613_1_1033 i K d)

private theorem ec60404_5613_1_1070 :
    ∀ (i K d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1033 i K d) ec60404_5613_1_71 (ec60404_5613_1_1033 i K d) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_161 (ec60404_5613_1_1033 i K d)

private theorem ec60404_5613_1_1071 :
    ∀ (i K d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1033 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1033 i K d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_71 d_1) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_162 (ec60404_5613_1_1033 i K d)

private theorem ec60404_5613_1_1107 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_63 ec60404_5613_1_595 ec60404_5613_1_15 ec60404_5613_1_309 :=
  ec60404_5613_1_151 ec60404_5613_1_595 ec60404_5613_1_15 ec60404_5613_1_426 ec60404_5613_1_309 ec60404_5613_1_635

private theorem ec60404_5613_1_1140 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608 ec60404_5613_1_51 ec60404_5613_1_285 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608 ec60404_5613_1_51 ec60404_5613_1_445 ec60404_5613_1_285 ec60404_5613_1_653

private theorem ec60404_5613_1_1190 :
    ∀ (i K d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_128 d_1) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_229 (ec60404_5613_1_1155 i K d)

private theorem ec60404_5613_1_1191 :
    ∀ (i K d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_128 d_1) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_219 (ec60404_5613_1_1155 i K d)

private theorem ec60404_5613_1_1192 :
    ∀ (i K d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_245 (ec60404_5613_1_1155 i K d)

private theorem ec60404_5613_1_1195 :
    ∀ (i K d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d) d_1 t :=
  fun (i K d : Nat) ↦ ec60404_5613_1_223 (ec60404_5613_1_1155 i K d)

private theorem ec60404_5613_1_1196 :
    ∀ (i K d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1193 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1193 i K d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1193 i K d) (Nat.add k l) Bool.false :=
  fun (i K d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_1193 i K d)

private theorem ec60404_5613_1_1199 :
    ∀ (i K d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1193 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1193 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i K d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_5613_1_1193 i K d)

private theorem ec60404_5613_1_1223 :
    ∀ (i K : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_52 K)) (ec60404_5613_1_527 i K) :=
  fun (i K : Nat) ↦ ec60404_5613_1_58 i (ec60404_5613_1_52 K) (ec60404_5613_1_389 i) (ec60404_5613_1_392 K) (ec60404_5613_1_527 i K) (ec60404_5613_1_97 i) (ec60404_5613_1_98 K) (ec60404_5613_1_306 i (ec60404_5613_1_392 K) (ec60404_5613_1_392 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec60404_5613_1_392 K)))

private theorem ec60404_5613_1_1237 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_667 d) ec60404_5613_1_63 (ec60404_5613_1_575 d) :=
  fun (d : Nat) ↦ ec60404_5613_1_736 d ec60404_5613_1_63 (ec60404_5613_1_53 d) (ec60404_5613_1_575 d) (ec60404_5613_1_728 d)

private theorem ec60404_5613_1_1238 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_651 d) ec60404_5613_1_63 (ec60404_5613_1_428 d) :=
  fun (d : Nat) ↦ ec60404_5613_1_742 d ec60404_5613_1_63 (ec60404_5613_1_401 d) (ec60404_5613_1_428 d) (ec60404_5613_1_724 d)

private theorem ec60404_5613_1_1275 :
    ∀ (K : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_697 K) ec60404_5613_1_63 (ec60404_5613_1_612 K) :=
  fun (K : Nat) ↦ ec60404_5613_1_767 K ec60404_5613_1_63 (ec60404_5613_1_52 K) (ec60404_5613_1_612 K) (ec60404_5613_1_795 K)

private theorem ec60404_5613_1_1276 :
    ∀ (K : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_696 K) ec60404_5613_1_63 (ec60404_5613_1_460 K) :=
  fun (K : Nat) ↦ ec60404_5613_1_766 K ec60404_5613_1_63 (ec60404_5613_1_417 K) (ec60404_5613_1_460 K) (ec60404_5613_1_788 K)

private theorem ec60404_5613_1_1277 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_695 i) ec60404_5613_1_63 (ec60404_5613_1_454 i) :=
  fun (i : Nat) ↦ ec60404_5613_1_775 i ec60404_5613_1_63 (ec60404_5613_1_412 i) (ec60404_5613_1_454 i) (ec60404_5613_1_787 i)

private theorem ec60404_5613_1_1278 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_698 i) ec60404_5613_1_63 (ec60404_5613_1_600 i) :=
  fun (i : Nat) ↦ ec60404_5613_1_792 i ec60404_5613_1_63 (ec60404_5613_1_54 i) (ec60404_5613_1_600 i) (ec60404_5613_1_772 i)

private theorem ec60404_5613_1_1342 :
    ∀ (i K d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1322 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1322 i K d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_71 d_1) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_139 (ec60404_5613_1_1322 i K d)

private theorem ec60404_5613_1_1343 :
    ∀ (i K d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1322 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1322 i K d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_71 d_1) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_162 (ec60404_5613_1_1322 i K d)

private theorem ec60404_5613_1_1346 :
    ∀ (i K d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1322 i K d) ec60404_5613_1_71 (ec60404_5613_1_1322 i K d) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_161 (ec60404_5613_1_1322 i K d)

private theorem ec60404_5613_1_1384 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_651 d) ec60404_5613_1_15 ec60404_5613_1_309 :=
  fun (d : Nat) ↦ ec60404_5613_1_742 d ec60404_5613_1_15 (ec60404_5613_1_53 d) ec60404_5613_1_309 (ec60404_5613_1_1238 d)

private theorem ec60404_5613_1_1404 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_667 d) ec60404_5613_1_15 ec60404_5613_1_309 :=
  fun (d : Nat) ↦ ec60404_5613_1_736 d ec60404_5613_1_15 (ec60404_5613_1_401 d) ec60404_5613_1_309 (ec60404_5613_1_1237 d)

private theorem ec60404_5613_1_1416 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_695 i) ec60404_5613_1_15 ec60404_5613_1_357 :=
  fun (i : Nat) ↦ ec60404_5613_1_775 i ec60404_5613_1_15 (ec60404_5613_1_54 i) ec60404_5613_1_357 (ec60404_5613_1_1277 i)

private theorem ec60404_5613_1_1418 :
    ∀ (K : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_696 K) ec60404_5613_1_15 ec60404_5613_1_357 :=
  fun (K : Nat) ↦ ec60404_5613_1_766 K ec60404_5613_1_15 (ec60404_5613_1_52 K) ec60404_5613_1_357 (ec60404_5613_1_1276 K)

private theorem ec60404_5613_1_1434 :
    ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_698 i) ec60404_5613_1_15 (ec60404_5613_1_490 i) :=
  fun (i : Nat) ↦ ec60404_5613_1_792 i ec60404_5613_1_15 ec60404_5613_1_171 (ec60404_5613_1_490 i) (ec60404_5613_1_1278 i)

private theorem ec60404_5613_1_1435 :
    ∀ (K : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_697 K) ec60404_5613_1_15 (ec60404_5613_1_492 K) :=
  fun (K : Nat) ↦ ec60404_5613_1_767 K ec60404_5613_1_15 ec60404_5613_1_171 (ec60404_5613_1_492 K) (ec60404_5613_1_1275 K)

private theorem ec60404_5613_1_1438 :
    ∀ (i K d : Nat), @LE.le Real Real.instLE ec60404_5613_1_541 (ec60404_5613_1_944 i K d) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_949 i K d ec60404_5613_1_541 (ec60404_5613_1_748 i K d) (ec60404_5613_1_950 i K d)

private theorem ec60404_5613_1_1439 :
    ∀ (i K d : Nat), @LE.le Real Real.instLE (ec60404_5613_1_748 i K d) (ec60404_5613_1_944 i K d) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_951 i K d ec60404_5613_1_541 (ec60404_5613_1_748 i K d) (ec60404_5613_1_950 i K d)

private theorem ec60404_5613_1_1507 :
    ∀ (i K d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1033 i K d) ec60404_5613_1_34 ec60404_5613_1_269 :=
  fun (i K d : Nat) ↦ ec60404_5613_1_138 (ec60404_5613_1_1033 i K d) ec60404_5613_1_34 (ec60404_5613_1_944 i K d) ec60404_5613_1_269 (ec60404_5613_1_1070 i K d)

private theorem ec60404_5613_1_1573 :
    ∀ (i K d : Nat), @LE.le Real Real.instLE (ec60404_5613_1_671 K d) (ec60404_5613_1_944 i K d) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_951 i K d (ec60404_5613_1_181 i) (ec60404_5613_1_671 K d) (ec60404_5613_1_1439 i K d)

private theorem ec60404_5613_1_1576 :
    ∀ (i K d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d) ec60404_5613_1_85 ec60404_5613_1_583 :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1195 i K d ec60404_5613_1_85 (ec60404_5613_1_944 i K d) ec60404_5613_1_583 (ec60404_5613_1_1192 i K d)

private theorem ec60404_5613_1_1616 :
    ∀ (i K d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1322 i K d) ec60404_5613_1_34 (ec60404_5613_1_973 i K d) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_138 (ec60404_5613_1_1322 i K d) ec60404_5613_1_34 (ec60404_5613_1_956 i K d) (ec60404_5613_1_973 i K d) (ec60404_5613_1_1346 i K d)

private theorem ec60404_5613_1_1619 :
    ∀ (i K d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d) ec60404_5613_1_31 ec60404_5613_1_292 :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1195 i K d ec60404_5613_1_31 ec60404_5613_1_426 ec60404_5613_1_292 (ec60404_5613_1_1576 i K d)

private theorem ec60404_5613_1_1668 :
    @LT.lt Real Real.instLT ec60404_5613_1_473 ec60404_5613_1_178 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec60404_5613_1_96 ec60404_5613_1_608 (Nat.add ec60404_5613_1_267 ec60404_5613_1_198) ec60404_5613_1_473 ec60404_5613_1_178 (Nat.mul (nat_lit 10) ec60404_5613_1_226) (Nat.mul (nat_lit 7) ec60404_5613_1_153) (ec60404_5613_1_679 ec60404_5613_1_445 ec60404_5613_1_226 (nat_lit 10) (ec60404_5613_1_648 ec60404_5613_1_51 ec60404_5613_1_445 ec60404_5613_1_285 ec60404_5613_1_653)) (ec60404_5613_1_672 ec60404_5613_1_127 ec60404_5613_1_153 (nat_lit 7) (ec60404_5613_1_660 (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec60404_5613_1_1140)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_5613_1_657 ec60404_5613_1_482 ec60404_5613_1_173 ec60404_5613_1_267 ec60404_5613_1_198 (ec60404_5613_1_672 ec60404_5613_1_445 ec60404_5613_1_215 (nat_lit 100) (ec60404_5613_1_660 ec60404_5613_1_51 ec60404_5613_1_445 ec60404_5613_1_285 ec60404_5613_1_653)) (ec60404_5613_1_679 ec60404_5613_1_127 ec60404_5613_1_142 (nat_lit 70) (ec60404_5613_1_648 (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec60404_5613_1_1140)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec60404_5613_1_1669 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_426 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec60404_5613_1_63 ec60404_5613_1_595 (Nat.add ec60404_5613_1_321 ec60404_5613_1_413) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_426 (nat_lit 0) ec60404_5613_1_205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec60404_5613_1_634) (ec60404_5613_1_637 ec60404_5613_1_15 ec60404_5613_1_426 ec60404_5613_1_309 ec60404_5613_1_635) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec60404_5613_1_634 ec60404_5613_1_321 ec60404_5613_1_413 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec60404_5613_1_634 ec60404_5613_1_192 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec60404_5613_1_634 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_127 (nat_lit 0) ec60404_5613_1_148 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec60404_5613_1_634) (ec60404_5613_1_636 (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec60404_5613_1_1107) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec60404_5613_1_634 ec60404_5613_1_176 ec60404_5613_1_426 ec60404_5613_1_191 ec60404_5613_1_233 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec60404_5613_1_634 ec60404_5613_1_127 ec60404_5613_1_156 (nat_lit 2) (ec60404_5613_1_637 (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec60404_5613_1_1107)) (ec60404_5613_1_636 ec60404_5613_1_15 ec60404_5613_1_426 ec60404_5613_1_309 ec60404_5613_1_635) ec60404_5613_1_554))

private theorem ec60404_5613_1_1694 :
    ∀ (d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_401 d) :=
  fun (d : Nat) ↦ ec60404_5613_1_203 (ec60404_5613_1_651 d) (ec60404_5613_1_360 ec60404_5613_1_685) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_401 d) (nat_lit 0) ec60404_5613_1_338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_5613_1_744 d)) (ec60404_5613_1_725 d ec60404_5613_1_63 (ec60404_5613_1_401 d) (ec60404_5613_1_428 d) (ec60404_5613_1_724 d)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_5613_1_756 d ec60404_5613_1_345 ec60404_5613_1_685 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_744 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_53 d) (nat_lit 0) ec60404_5613_1_308 (ec60404_5613_1_751 d) (ec60404_5613_1_732 d ec60404_5613_1_15 (ec60404_5613_1_53 d) ec60404_5613_1_309 (ec60404_5613_1_1238 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules d).1) (ec60404_5613_1_756 d ec60404_5613_1_258 ec60404_5613_1_578 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_744 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_127 (nat_lit 0) ec60404_5613_1_196 (ec60404_5613_1_751 d) (ec60404_5613_1_732 d (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1384 d)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_5613_1_744 d) (ec60404_5613_1_276 d) (ec60404_5613_1_401 d) ec60404_5613_1_437 ec60404_5613_1_332 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_5613_1_744 d) (ec60404_5613_1_53 d) ec60404_5613_1_127 ec60404_5613_1_281 ec60404_5613_1_204 (ec60404_5613_1_725 d ec60404_5613_1_15 (ec60404_5613_1_53 d) ec60404_5613_1_309 (ec60404_5613_1_1238 d)) (ec60404_5613_1_725 d (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1384 d))) (ec60404_5613_1_732 d ec60404_5613_1_63 (ec60404_5613_1_401 d) (ec60404_5613_1_428 d) (ec60404_5613_1_724 d)) (ec60404_5613_1_262 d))))

private theorem ec60404_5613_1_1699 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_54 i) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_203 (ec60404_5613_1_695 i) ec60404_5613_1_841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_54 i) (nat_lit 0) ec60404_5613_1_281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_5613_1_783 i)) (ec60404_5613_1_780 i ec60404_5613_1_15 (ec60404_5613_1_54 i) ec60404_5613_1_357 (ec60404_5613_1_1277 i)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_5613_1_802 i ec60404_5613_1_258 ec60404_5613_1_711 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_783 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_171 (nat_lit 0) ec60404_5613_1_196 (ec60404_5613_1_800 i) (ec60404_5613_1_782 i (nat_lit 1) ec60404_5613_1_171 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1416 i)) ec60404_5613_1_566) (ec60404_5613_1_802 i ec60404_5613_1_366 ec60404_5613_1_597 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_783 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_412 i) (nat_lit 0) ec60404_5613_1_332 (ec60404_5613_1_800 i) (ec60404_5613_1_782 i ec60404_5613_1_63 (ec60404_5613_1_412 i) (ec60404_5613_1_454 i) (ec60404_5613_1_787 i)) (ec60404_5613_1_451 i hi)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_5613_1_783 i) (ec60404_5613_1_412 i) (ec60404_5613_1_361 i) ec60404_5613_1_338 ec60404_5613_1_442 (ec60404_5613_1_780 i ec60404_5613_1_63 (ec60404_5613_1_412 i) (ec60404_5613_1_454 i) (ec60404_5613_1_787 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_5613_1_783 i) (ec60404_5613_1_54 i) ec60404_5613_1_187 ec60404_5613_1_308 ec60404_5613_1_204 (ec60404_5613_1_782 i ec60404_5613_1_15 (ec60404_5613_1_54 i) ec60404_5613_1_357 (ec60404_5613_1_1277 i)) (ec60404_5613_1_780 i (nat_lit 1) ec60404_5613_1_171 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1416 i))) (ec60404_5613_1_336 i))))

private theorem ec60404_5613_1_1700 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast i) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules i).2 (ec60404_5613_1_1699 i hi)

private theorem ec60404_5613_1_1702 :
    ∀ (K : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_52 K) :=
  fun (K : Nat) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) ↦ ec60404_5613_1_203 (ec60404_5613_1_697 K) ec60404_5613_1_818 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_52 K) (nat_lit 0) ec60404_5613_1_338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_5613_1_779 K)) (ec60404_5613_1_773 K ec60404_5613_1_63 (ec60404_5613_1_52 K) (ec60404_5613_1_612 K) (ec60404_5613_1_795 K)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_5613_1_803 K ec60404_5613_1_345 ec60404_5613_1_687 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_779 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_171 (nat_lit 0) ec60404_5613_1_308 (ec60404_5613_1_798 K) (ec60404_5613_1_796 K ec60404_5613_1_15 ec60404_5613_1_171 (ec60404_5613_1_492 K) (ec60404_5613_1_1275 K)) ec60404_5613_1_566) (ec60404_5613_1_803 K ec60404_5613_1_258 ec60404_5613_1_599 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_779 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_417 K) (nat_lit 0) ec60404_5613_1_196 (ec60404_5613_1_798 K) (ec60404_5613_1_796 K (nat_lit 1) (ec60404_5613_1_417 K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1435 K)) (ec60404_5613_1_452 K hk)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_5613_1_779 K) (ec60404_5613_1_417 K) (ec60404_5613_1_362 K) ec60404_5613_1_204 ec60404_5613_1_502 (ec60404_5613_1_773 K (nat_lit 1) (ec60404_5613_1_417 K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1435 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_5613_1_779 K) (ec60404_5613_1_52 K) ec60404_5613_1_187 ec60404_5613_1_332 ec60404_5613_1_281 (ec60404_5613_1_796 K ec60404_5613_1_63 (ec60404_5613_1_52 K) (ec60404_5613_1_612 K) (ec60404_5613_1_795 K)) (ec60404_5613_1_773 K ec60404_5613_1_15 ec60404_5613_1_171 (ec60404_5613_1_492 K) (ec60404_5613_1_1275 K))) (ec60404_5613_1_340 K))))

private theorem ec60404_5613_1_1708 :
    ∀ (i K d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_944 i K d) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_155 (ec60404_5613_1_1033 i K d) ec60404_5613_1_560 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_944 i K d) (nat_lit 0) ec60404_5613_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_5613_1_1072 i K d)) (ec60404_5613_1_1071 i K d ec60404_5613_1_34 (ec60404_5613_1_944 i K d) ec60404_5613_1_269 (ec60404_5613_1_1070 i K d)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_1072 i K d) ec60404_5613_1_322 ec60404_5613_1_416 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_5613_1_1072 i K d) ec60404_5613_1_210 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_1072 i K d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_127 (nat_lit 0) ec60404_5613_1_144 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_1072 i K d)) (ec60404_5613_1_1069 i K d (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_5613_1_1507 i K d)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_1072 i K d) ec60404_5613_1_175 (ec60404_5613_1_944 i K d) ec60404_5613_1_214 ec60404_5613_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_5613_1_1072 i K d) ec60404_5613_1_127 ec60404_5613_1_158 (nat_lit 1048576) (ec60404_5613_1_1071 i K d (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_5613_1_1507 i K d))) (ec60404_5613_1_1069 i K d ec60404_5613_1_34 (ec60404_5613_1_944 i K d) ec60404_5613_1_269 (ec60404_5613_1_1070 i K d)) (ec60404_5613_1_960 i K d ec60404_5613_1_127 (ec60404_5613_1_949 i K d ec60404_5613_1_179 ec60404_5613_1_446 (ec60404_5613_1_1438 i K d))).1))

private theorem ec60404_5613_1_1710 :
    ∀ (i K d : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_944 i K d) :=
  fun (i K d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_944 i K d) (ec60404_5613_1_1708 i K d)

private theorem ec60404_5613_1_1721 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_54 i) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_1699 i hi

private theorem ec60404_5613_1_1722 :
    ∀ (i K : Nat) (y a b c : Real), @Eq Real (ec60404_5613_1_380 i K) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_380 i K) y) c :=
  fun (i K : Nat) ↦ ec60404_5613_1_383 i K

private theorem ec60404_5613_1_1725 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast i) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_1700 i hi

private theorem ec60404_5613_1_1726 :
    ∀ (i K : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_392 K) b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_392 K)) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) c) :=
  fun (i K : Nat) ↦ ec60404_5613_1_455 i K

private theorem ec60404_5613_1_1727 :
    ∀ (K : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_5613_1_52 K) ec60404_5613_1_171) :=
  fun (K : Nat) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) ↦ ec60404_5613_1_452 K hk

private theorem ec60404_5613_1_1728 :
    ∀ (i K : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_52 K)) (ec60404_5613_1_527 i K) :=
  fun (i K : Nat) ↦ ec60404_5613_1_1223 i K

private theorem ec60404_5613_1_1729 :
    ∀ (K : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_52 K) :=
  fun (K : Nat) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) ↦ ec60404_5613_1_1702 K hk

private theorem ec60404_5613_1_1730 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_5613_1_54 i) ec60404_5613_1_171) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_451 i hi

private theorem ec60404_5613_1_1736 :
    ∀ (z n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 z)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LE.le Real Real.instLE (ec60404_5613_1_41 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec60404_5613_1_41 z)

private theorem ec60404_5613_1_1737 :
    ∀ (i K d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1193 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1193 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1199 i K d

private theorem ec60404_5613_1_1738 :
    ∀ (i K d : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_944 i K d) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1710 i K d

private theorem ec60404_5613_1_1739 :
    ∀ (i K d : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_944 i K d) → @LT.lt Real Real.instLT (ec60404_5613_1_944 i K d) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (i K d : Nat) ↦ ec60404_5613_1_958 i K d

private theorem ec60404_5613_1_1740 :
    ∀ (i K d : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec60404_5613_1_944 i K d) → @LE.le Real Real.instLE x (ec60404_5613_1_944 i K d) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_949 i K d

private theorem ec60404_5613_1_1743 :
    ∀ (i K d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1192 i K d

private theorem ec60404_5613_1_1746 :
    ∀ (i K d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_128 d_1) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1191 i K d

private theorem ec60404_5613_1_1748 :
    ∀ (i K d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1193 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1193 i K d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1193 i K d) (Nat.add k l) Bool.false :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1196 i K d

private theorem ec60404_5613_1_1751 :
    ∀ (i K d : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec60404_5613_1_944 i K d) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec60404_5613_1_944 i K d)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec60404_5613_1_944 i K d)) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_960 i K d

private theorem ec60404_5613_1_1753 :
    ∀ (i K d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_128 d_1) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1190 i K d

private theorem ec60404_5613_1_1754 :
    ∀ (i K d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1322 i K d) ec60404_5613_1_71 (ec60404_5613_1_1322 i K d) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1346 i K d

private theorem ec60404_5613_1_1755 :
    ∀ (i K d : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec60404_5613_1_944 i K d) → @LE.le Real Real.instLE y (ec60404_5613_1_944 i K d) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_951 i K d

private theorem ec60404_5613_1_1756 :
    ∀ (i K d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d) ec60404_5613_1_31 ec60404_5613_1_292 :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1619 i K d

private theorem ec60404_5613_1_1758 :
    ∀ (z : Nat), @Eq Real (ec60404_5613_1_1733 z) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1733 z) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_5613_1_1733 z)

private theorem ec60404_5613_1_1760 :
    ∀ (i K d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1322 i K d) ec60404_5613_1_34 (ec60404_5613_1_973 i K d) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1616 i K d

private theorem ec60404_5613_1_1761 :
    ∀ (i K d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1322 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1322 i K d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_71 d_1) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1342 i K d

private theorem ec60404_5613_1_1764 :
    ∀ (i K d : Nat), @LE.le Real Real.instLE (ec60404_5613_1_671 K d) (ec60404_5613_1_944 i K d) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1573 i K d

private theorem ec60404_5613_1_1765 :
    ∀ (i K d n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_944 i K d) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_944 i K d) n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_955 i K d

private theorem ec60404_5613_1_1766 :
    ∀ (i K d n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_944 i K d) n x → @LT.lt Real Real.instLT (ec60404_5613_1_944 i K d) x :=
  fun (i K d : Nat) ↦ ec60404_5613_1_961 i K d

private theorem ec60404_5613_1_1767 :
    ∀ (i K d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d) ec60404_5613_1_85 ec60404_5613_1_583 :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1576 i K d

private theorem ec60404_5613_1_1768 :
    ∀ (z : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec60404_5613_1_41 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 z)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_5613_1_41 z))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_41 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec60404_5613_1_41 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_5613_1_41 z))) (@LE.le Real Real.instLE (ec60404_5613_1_41 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec60404_5613_1_41 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec60404_5613_1_41 z)

private theorem ec60404_5613_1_1769 :
    ∀ (i K d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1322 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1322 i K d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_71 d_1) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1343 i K d

private theorem ec60404_5613_1_1770 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_5613_1_39 (ec60404_5613_1_73 (ec60404_5613_1_60 (ec60404_5613_1_989 i K d) (ec60404_5613_1_1018 i K d)) (ec60404_5613_1_60 (ec60404_5613_1_904 i K d B) (ec60404_5613_1_932 i K d B))) z :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ genericMarker.1.2.1.1.1.1.1

private theorem ec60404_5613_1_1798 :
    ∀ (z : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1763 z)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1763 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1763 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1763 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z))) (@LE.le Real Real.instLE (ec60404_5613_1_1763 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec60404_5613_1_1763 z)

private theorem ec60404_5613_1_1803 :
    ∀ (z : Nat), @Eq Real (ec60404_5613_1_1773 z) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_5613_1_1773 z)

private theorem ec60404_5613_1_1804 :
    ∀ (z : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1752 z) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1752 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1752 z)

private theorem ec60404_5613_1_1808 :
    ∀ (z : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1763 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1763 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1763 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z))) (@LE.le Real Real.instLE (ec60404_5613_1_1763 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (z : Nat) ↦ (ec60404_5613_1_1798 z).2

private theorem ec60404_5613_1_1809 :
    ∀ (z : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_89) :=
  fun (z : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec60404_5613_1_41 z) ec60404_5613_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 27))).1

private theorem ec60404_5613_1_1810 :
    ∀ (z : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1763 z))) :=
  fun (z : Nat) ↦ (ec60404_5613_1_1798 z).1

private theorem ec60404_5613_1_1811 :
    ∀ (z : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1763 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z)) :=
  fun (z : Nat) ↦ (ec60404_5613_1_1808 z).1

private theorem ec60404_5613_1_1812 :
    ∀ (d z : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LT.lt Real Real.instLT (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LE.le Real Real.instLE (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_401 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1773 z)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_401 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1773 z)))))))))))))) :=
  fun (d z : Nat) ↦ ec60404_5613_1_414 d (ec60404_5613_1_1773 z)

private theorem ec60404_5613_1_1815 :
    ∀ (z : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1752 z) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1752 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1752 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (z : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec60404_5613_1_1752 z)).2.1

private theorem ec60404_5613_1_1818 :
    ∀ (d z : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) :=
  fun (d z : Nat) ↦ (ec60404_5613_1_1812 d z).1

private theorem ec60404_5613_1_1822 :
    ∀ (z : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_5613_1_1802 z)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec60404_5613_1_1802 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec60404_5613_1_127)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec60404_5613_1_1802 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec60404_5613_1_127) :=
  fun (z : Nat) ↦ ec60404_5613_1_110 (ec60404_5613_1_1802 z) ec60404_5613_1_127

private theorem ec60404_5613_1_1824 :
    ∀ (z : Nat), (@LE.le Real Real.instLE (ec60404_5613_1_1802 z) ec60404_5613_1_180 → False) → @LT.lt Real Real.instLT ec60404_5613_1_180 (ec60404_5613_1_1802 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec60404_5613_1_1802 z) ec60404_5613_1_180

private theorem ec60404_5613_1_1825 :
    ∀ (d z : Nat) (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y) b → @Eq Real x y → @Eq Real a b :=
  fun (d z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_5613_1_1817 d z)

private theorem ec60404_5613_1_1827 :
    ∀ (z : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec60404_5613_1_1816 z)) (ec60404_5613_1_1816 z) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec60404_5613_1_1816 z)

private theorem ec60404_5613_1_1828 :
    ∀ (d z : Nat) (y a b c : Real), @Eq Real (ec60404_5613_1_1817 d z) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y) c :=
  fun (d z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_5613_1_1817 d z)

private theorem ec60404_5613_1_1832 :
    ∀ (z : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_89)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_89)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec60404_5613_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 z)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LE.le Real Real.instLE (ec60404_5613_1_41 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_89) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (z : Nat) ↦ (ec60404_5613_1_1736 z ec60404_5613_1_89 (@Eq.refl Bool Bool.true)).2

private theorem ec60404_5613_1_1836 :
    ∀ (z : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_89) :=
  fun (z : Nat) ↦ (ec60404_5613_1_1832 z).1

private theorem ec60404_5613_1_1837 :
    ∀ (d z : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1817 d z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1817 d z) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1817 d z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1817 d z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1817 d z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1817 d z) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1817 d z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1817 d z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1817 d z) → @LE.le Real Real.instLE (ec60404_5613_1_1817 d z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1817 d z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1817 d z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (d z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_1817 d z)

private theorem ec60404_5613_1_1839 :
    ∀ (z : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_41 z) ec60404_5613_1_89)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec60404_5613_1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 z))) :=
  fun (z : Nat) ↦ (ec60404_5613_1_1832 z).2.1

private theorem ec60404_5613_1_1842 :
    ∀ (d z : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1835 d z) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec60404_5613_1_1835 d z) :=
  fun (d z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec60404_5613_1_1835 d z)

private theorem ec60404_5613_1_1846 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_189 d) :=
  fun (z : Nat) ↦ ec60404_5613_1_257 (ec60404_5613_1_1844 z)

private theorem ec60404_5613_1_1847 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z) d t :=
  fun (z : Nat) ↦ ec60404_5613_1_274 (ec60404_5613_1_1844 z)

private theorem ec60404_5613_1_1848 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z) ec60404_5613_1_189 (ec60404_5613_1_1844 z) :=
  fun (z : Nat) ↦ ec60404_5613_1_280 (ec60404_5613_1_1844 z)

private theorem ec60404_5613_1_1850 :
    ∀ (z d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_189 d) :=
  fun (z : Nat) ↦ ec60404_5613_1_286 (ec60404_5613_1_1844 z)

private theorem ec60404_5613_1_1851 :
    ∀ (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1845 z) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1845 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_5613_1_1845 z)

private theorem ec60404_5613_1_1853 :
    ∀ (z k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) (Nat.add k l) (Bool.or s t) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_1845 z)

private theorem ec60404_5613_1_1854 :
    ∀ (z : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1845 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1845 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_5613_1_1845 z)

private theorem ec60404_5613_1_1855 :
    ∀ (z : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1845 z) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1845 z) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) (Nat.add k l) Bool.true :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_1845 z)

private theorem ec60404_5613_1_1856 :
    ∀ (z k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) (Nat.mul (Nat.succ n) k) s :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_5613_1_1845 z)

private theorem ec60404_5613_1_1857 :
    ∀ (d z : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_401 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1773 z))) :=
  fun (d z : Nat) ↦ (ec60404_5613_1_1812 d z).2.2.2.2.2.2.2.2.2.2.1

private theorem ec60404_5613_1_1865 :
    ∀ (z : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z)) :=
  fun (z : Nat) ↦ (ec60404_5613_1_1808 z).2.2.1 (ec60404_5613_1_1809 z)

private theorem ec60404_5613_1_1866 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) ec60404_5613_1_551 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) (Nat.mul (Nat.succ (nat_lit 9)) ec60404_5613_1_551) Bool.true :=
  fun (z : Nat) ↦ ec60404_5613_1_1856 z ec60404_5613_1_551 Bool.true (nat_lit 9)

private theorem ec60404_5613_1_1867 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) ec60404_5613_1_576 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) ec60404_5613_1_386 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) (Nat.add ec60404_5613_1_576 ec60404_5613_1_386) (Bool.or Bool.true Bool.true) :=
  fun (z : Nat) ↦ ec60404_5613_1_1853 z ec60404_5613_1_576 ec60404_5613_1_386 Bool.true Bool.true

private theorem ec60404_5613_1_1869 :
    ∀ (z : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_5613_1_1802 z) ec60404_5613_1_180 → @LE.le Real Real.instLE (ec60404_5613_1_1823 z) ec60404_5613_1_559) → @LT.lt Real Real.instLT ec60404_5613_1_559 (ec60404_5613_1_1823 z) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_5613_1_1802 z) ec60404_5613_1_180 → False :=
  fun (z : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_5613_1_1802 z) ec60404_5613_1_180) (ec60404_5613_1_1823 z) ec60404_5613_1_559

private theorem ec60404_5613_1_1877 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ec60404_5613_1_965 i K d (ec60404_5613_1_41 z) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ @id (ec60404_5613_1_965 i K d (ec60404_5613_1_41 z)) (@ec60404_5613_1_69 (ec60404_5613_1_989 i K d) (ec60404_5613_1_1018 i K d) z (ec60404_5613_1_1770 i K d B z genericMarker).1)

private theorem ec60404_5613_1_1878 :
    ∀ (d z : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) ec60404_5613_1_127) (ec60404_5613_1_1816 z)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1816 z)) :=
  fun (d z : Nat) ↦ ec60404_5613_1_496 d (ec60404_5613_1_1816 z) (ec60404_5613_1_1816 z) (ec60404_5613_1_1827 z)

private theorem ec60404_5613_1_1880 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_944 i K d) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 z)) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1765 i K d (nat_lit 2) (ec60404_5613_1_41 z) (ec60404_5613_1_1877 i K d B z genericMarker)

private theorem ec60404_5613_1_1881 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z) ec60404_5613_1_152 ec60404_5613_1_718 :=
  fun (z : Nat) ↦ ec60404_5613_1_1847 z ec60404_5613_1_152 (ec60404_5613_1_1823 z) ec60404_5613_1_718 (ec60404_5613_1_1848 z)

private theorem ec60404_5613_1_1883 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_944 i K d) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1752 z)) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1765 i K d (nat_lit 1) (ec60404_5613_1_1752 z) (ec60404_5613_1_1880 i K d B z genericMarker)

private theorem ec60404_5613_1_1884 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT (ec60404_5613_1_944 i K d) (ec60404_5613_1_1752 z) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1766 i K d (nat_lit 2) (ec60404_5613_1_1752 z) (ec60404_5613_1_1880 i K d B z genericMarker)

private theorem ec60404_5613_1_1885 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_41 z) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1739 i K d (ec60404_5613_1_41 z) (ec60404_5613_1_1738 i K d) (ec60404_5613_1_1766 i K d (nat_lit 3) (ec60404_5613_1_41 z) (ec60404_5613_1_1877 i K d B z genericMarker))

private theorem ec60404_5613_1_1888 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z) ec60404_5613_1_88 ec60404_5613_1_493 :=
  fun (z : Nat) ↦ ec60404_5613_1_1847 z ec60404_5613_1_88 ec60404_5613_1_445 ec60404_5613_1_493 (ec60404_5613_1_1881 z)

private theorem ec60404_5613_1_1891 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec60404_5613_1_1763 z)) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1811 z (ec60404_5613_1_1836 z (ec60404_5613_1_1885 i K d B z genericMarker))

private theorem ec60404_5613_1_1892 :
    ∀ (d z : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) (ec60404_5613_1_1835 d z) :=
  fun (d z : Nat) ↦ ec60404_5613_1_408 d (ec60404_5613_1_1773 z) (ec60404_5613_1_542 d) (ec60404_5613_1_1816 z) (ec60404_5613_1_1835 d z) (ec60404_5613_1_409 d) (ec60404_5613_1_1803 z) (ec60404_5613_1_1878 d z)

private theorem ec60404_5613_1_1894 :
    ∀ (z : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z) ec60404_5613_1_44 ec60404_5613_1_305 :=
  fun (z : Nat) ↦ ec60404_5613_1_1847 z ec60404_5613_1_44 ec60404_5613_1_170 ec60404_5613_1_305 (ec60404_5613_1_1888 z)

private theorem ec60404_5613_1_1896 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1818 d z (ec60404_5613_1_1694 d) (ec60404_5613_1_1891 i K d B z genericMarker)

private theorem ec60404_5613_1_1901 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z)) ec60404_5613_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_189 (nat_lit 1)) :=
  fun (z : Nat) ↦ ec60404_5613_1_1850 z (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec60404_5613_1_1894 z)

private theorem ec60404_5613_1_1903 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) (Nat.mul (Nat.succ (nat_lit 20971071)) ec60404_5613_1_353) Bool.true :=
  fun (z : Nat) ↦ ec60404_5613_1_1856 z ec60404_5613_1_353 Bool.true (nat_lit 20971071) (ec60404_5613_1_1855 z OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_127 (nat_lit 0) ec60404_5613_1_264 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_1845 z)) (ec60404_5613_1_1901 z) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec60404_5613_1_1904 :
    ∀ (z : Nat), @LT.lt Real Real.instLT ec60404_5613_1_169 (ec60404_5613_1_1823 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) (Nat.add ec60404_5613_1_333 ec60404_5613_1_404) Bool.true :=
  fun (z : Nat) ↦ ec60404_5613_1_1855 z ec60404_5613_1_169 (ec60404_5613_1_1823 z) ec60404_5613_1_333 ec60404_5613_1_404 (ec60404_5613_1_1854 z ec60404_5613_1_127 ec60404_5613_1_302 (nat_lit 2097152) (ec60404_5613_1_1846 z (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec60404_5613_1_1894 z))) (ec60404_5613_1_1850 z ec60404_5613_1_152 (ec60404_5613_1_1823 z) ec60404_5613_1_718 (ec60404_5613_1_1848 z))

private theorem ec60404_5613_1_1905 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec60404_5613_1_189 (ec60404_5613_1_1844 z)) ec60404_5613_1_1055 Bool.true → @LT.lt Real Real.instLT ec60404_5613_1_559 (ec60404_5613_1_1823 z) :=
  fun (z : Nat) ↦ ec60404_5613_1_259 (ec60404_5613_1_1844 z) ec60404_5613_1_1055 ec60404_5613_1_559 (ec60404_5613_1_1823 z) ec60404_5613_1_555 ec60404_5613_1_395 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_5613_1_1845 z) ec60404_5613_1_170 ec60404_5613_1_484 ec60404_5613_1_342 ec60404_5613_1_391 (ec60404_5613_1_1850 z ec60404_5613_1_44 ec60404_5613_1_170 ec60404_5613_1_305 (ec60404_5613_1_1888 z)) (ec60404_5613_1_1851 z ec60404_5613_1_445 ec60404_5613_1_372 (nat_lit 64) (ec60404_5613_1_1850 z ec60404_5613_1_88 ec60404_5613_1_445 ec60404_5613_1_493 (ec60404_5613_1_1881 z)))) (ec60404_5613_1_1846 z ec60404_5613_1_152 (ec60404_5613_1_1823 z) ec60404_5613_1_718 (ec60404_5613_1_1848 z)) (nat_lit 9) (@Eq.refl Bool Bool.true)

private theorem ec60404_5613_1_1906 :
    ∀ (z : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) ec60404_5613_1_710 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1845 z) (Nat.add ec60404_5613_1_743 ec60404_5613_1_710) (Bool.or Bool.true Bool.true) :=
  fun (z : Nat) ↦ ec60404_5613_1_1853 z ec60404_5613_1_743 ec60404_5613_1_710 Bool.true Bool.true (ec60404_5613_1_1853 z ec60404_5613_1_411 ec60404_5613_1_577 Bool.false Bool.true (ec60404_5613_1_1856 z ec60404_5613_1_375 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_1845 z) ec60404_5613_1_170 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_329 (nat_lit 0) (ec60404_5613_1_1846 z ec60404_5613_1_44 ec60404_5613_1_170 ec60404_5613_1_305 (ec60404_5613_1_1888 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_5613_1_1845 z)) ec60404_5613_1_317)) (ec60404_5613_1_1856 z ec60404_5613_1_548 Bool.true (nat_lit 63) (ec60404_5613_1_1855 z ec60404_5613_1_473 ec60404_5613_1_178 ec60404_5613_1_397 ec60404_5613_1_335 (ec60404_5613_1_1854 z ec60404_5613_1_445 ec60404_5613_1_369 (nat_lit 10) (ec60404_5613_1_1846 z ec60404_5613_1_88 ec60404_5613_1_445 ec60404_5613_1_493 (ec60404_5613_1_1881 z))) (ec60404_5613_1_1851 z ec60404_5613_1_127 ec60404_5613_1_264 (nat_lit 7) (ec60404_5613_1_1901 z)) ec60404_5613_1_1668)))

private theorem ec60404_5613_1_1909 :
    ∀ (i K : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_52 K)) (ec60404_5613_1_527 i K) :=
  fun (i K : Nat) ↦ ec60404_5613_1_1728 i K

private theorem ec60404_5613_1_1910 :
    ∀ (K : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_52 K) :=
  fun (K : Nat) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) ↦ ec60404_5613_1_1729 K hk

private theorem ec60404_5613_1_1912 :
    ∀ (i K : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_392 K) b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_392 K)) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) c) :=
  fun (i K : Nat) ↦ ec60404_5613_1_1726 i K

private theorem ec60404_5613_1_1913 :
    ∀ (d z : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_401 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1773 z))) :=
  fun (d z : Nat) ↦ ec60404_5613_1_1857 d z

private theorem ec60404_5613_1_1914 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_54 i) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_1721 i hi

private theorem ec60404_5613_1_1916 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_5613_1_54 i) ec60404_5613_1_171) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_1730 i hi

private theorem ec60404_5613_1_1917 :
    ∀ (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast i) :=
  fun (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) ↦ ec60404_5613_1_1725 i hi

private theorem ec60404_5613_1_1918 :
    ∀ (K : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec60404_5613_1_52 K) ec60404_5613_1_171) :=
  fun (K : Nat) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) ↦ ec60404_5613_1_1727 K hk

private theorem ec60404_5613_1_1926 :
    ∀ (i K : Nat) (y a b c : Real), @Eq Real (ec60404_5613_1_380 i K) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_380 i K) y) c :=
  fun (i K : Nat) ↦ ec60404_5613_1_1722 i K

private theorem ec60404_5613_1_1930 :
    ∀ (i K d : Nat) (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_944 i K d) → @LT.lt Real Real.instLT (ec60404_5613_1_944 i K d) c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1739 i K d

private theorem ec60404_5613_1_1931 :
    ∀ (i K d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1322 i K d) ec60404_5613_1_71 (ec60404_5613_1_1322 i K d) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1754 i K d

private theorem ec60404_5613_1_1932 :
    ∀ (i K d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1322 i K d) ec60404_5613_1_34 (ec60404_5613_1_973 i K d) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1760 i K d

private theorem ec60404_5613_1_1933 :
    ∀ (i K d n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_944 i K d) n x → @LT.lt Real Real.instLT (ec60404_5613_1_944 i K d) x :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1766 i K d

private theorem ec60404_5613_1_1936 :
    ∀ (i K d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1322 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1322 i K d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_71 d_1) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1761 i K d

private theorem ec60404_5613_1_1937 :
    ∀ (i K d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1193 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1193 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1737 i K d

private theorem ec60404_5613_1_1938 :
    ∀ (i K d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d) ec60404_5613_1_85 ec60404_5613_1_583 :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1767 i K d

private theorem ec60404_5613_1_1941 :
    ∀ (i K d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_128 d_1) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1746 i K d

private theorem ec60404_5613_1_1945 :
    ∀ (m : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) m (ec60404_5613_1_394 m))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast m) (@Nat.cast Real Real.instNatCast (ec60404_5613_1_394 m))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul m (ec60404_5613_1_394 m)

private theorem ec60404_5613_1_1947 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec60404_5613_1_186 m) :=
  fun (m : Nat) ↦ (ec60404_5613_1_252 m).2.1 ec60404_5613_1_1669

private theorem ec60404_5613_1_1948 :
    ∀ (i K d : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec60404_5613_1_944 i K d) → @LE.le Real Real.instLE y (ec60404_5613_1_944 i K d) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1755 i K d

private theorem ec60404_5613_1_1949 :
    ∀ (m : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LE.le Real Real.instLE (ec60404_5613_1_41 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_41 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_41 m)

private theorem ec60404_5613_1_1950 :
    ∀ (i K d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1743 i K d

private theorem ec60404_5613_1_1951 :
    ∀ (i K d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1322 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec60404_5613_1_71 (ec60404_5613_1_1322 i K d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_71 d_1) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1769 i K d

private theorem ec60404_5613_1_1952 :
    ∀ (i K d : Nat) (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) (ec60404_5613_1_944 i K d) → @LE.le Real Real.instLE x (ec60404_5613_1_944 i K d) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1740 i K d

private theorem ec60404_5613_1_1954 :
    ∀ (i K d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d) ec60404_5613_1_31 ec60404_5613_1_292 :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1756 i K d

private theorem ec60404_5613_1_1956 :
    ∀ (i K d : Nat) (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) (ec60404_5613_1_944 i K d) → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) (ec60404_5613_1_944 i K d)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) (ec60404_5613_1_944 i K d)) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1751 i K d

private theorem ec60404_5613_1_1957 :
    ∀ (i K d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1193 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_1193 i K d) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_1193 i K d) (Nat.add k l) Bool.false :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1748 i K d

private theorem ec60404_5613_1_1958 :
    ∀ (i K d : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_944 i K d) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1738 i K d

private theorem ec60404_5613_1_1959 :
    ∀ (i K d : Nat), @LE.le Real Real.instLE (ec60404_5613_1_671 K d) (ec60404_5613_1_944 i K d) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1764 i K d

private theorem ec60404_5613_1_1960 :
    ∀ (i K d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec60404_5613_1_128 (ec60404_5613_1_1155 i K d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_128 d_1) :=
  fun (i K d : Nat) ↦ ec60404_5613_1_1753 i K d

private theorem ec60404_5613_1_1961 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec60404_5613_1_39 (ec60404_5613_1_1363 i K d (ec60404_5613_1_60 (ec60404_5613_1_1868 i K d B z) (ec60404_5613_1_1872 i K d B z))) m :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ genericMarker.1.2.1.1.1.1.1

private theorem ec60404_5613_1_1973 :
    ∀ (m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec60404_5613_1_1942 m)) :=
  fun (m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec60404_5613_1_1942 m)).1

private theorem ec60404_5613_1_1974 :
    ∀ (m : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) a) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) c) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec60404_5613_1_1971 m)

private theorem ec60404_5613_1_1977 :
    ∀ (m : Nat) (y a b c : Real), @Eq Real (ec60404_5613_1_1971 m) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) y) c :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_5613_1_1971 m)

private theorem ec60404_5613_1_1978 :
    ∀ (m : Nat) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) c) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec60404_5613_1_1971 m)

private theorem ec60404_5613_1_1984 :
    ∀ (m : Nat), @Eq Real (ec60404_5613_1_1971 m) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_5613_1_1971 m)

private theorem ec60404_5613_1_1994 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_1773 z)) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1896 i K d B z genericMarker

private theorem ec60404_5613_1_1995 :
    ∀ (d z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec60404_5613_1_1991 d z m)) :=
  fun (d z m : Nat) ↦ Real.exp_pos (ec60404_5613_1_1991 d z m)

private theorem ec60404_5613_1_2004 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @LT.lt Real Real.instLT (ec60404_5613_1_944 i K d) (ec60404_5613_1_1752 z) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1884 i K d B z genericMarker

private theorem ec60404_5613_1_2008 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec60404_5613_1_944 i K d) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1752 z)) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ ec60404_5613_1_1883 i K d B z genericMarker

private theorem ec60404_5613_1_2011 :
    ∀ (m : Nat) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec60404_5613_1_127 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) ec60404_5613_1_127) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) c) :=
  fun (m : Nat) ↦ ec60404_5613_1_1974 m ec60404_5613_1_127

private theorem ec60404_5613_1_2012 :
    ∀ (m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_41 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1923 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) (ec60404_5613_1_1923 m)) :=
  fun (m : Nat) ↦ (ec60404_5613_1_1949 m (ec60404_5613_1_1923 m)).1

private theorem ec60404_5613_1_2037 :
    ∀ (z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1971 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1971 m) → @LT.lt Real Real.instLT (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1971 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1971 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1971 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1971 m) → @LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1971 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1971 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1971 m) → @LE.le Real Real.instLE (ec60404_5613_1_1971 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LE.le Real Real.instLE (ec60404_5613_1_1773 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1971 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1773 z)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1971 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1773 z)))))))))))))) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)

private theorem ec60404_5613_1_2038 :
    ∀ (z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec60404_5613_1_2024 z m))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec60404_5613_1_2024 z m))) (ec60404_5613_1_2024 z m)) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec60404_5613_1_2024 z m)

private theorem ec60404_5613_1_2041 :
    ∀ (d z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1817 d z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1817 d z) → @LT.lt Real Real.instLT (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1817 d z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1817 d z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1817 d z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1817 d z) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1817 d z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1817 d z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1817 d z) → @LE.le Real Real.instLE (ec60404_5613_1_1817 d z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1817 d z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1817 d z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)))))))))))))) :=
  fun (d z m : Nat) ↦ ec60404_5613_1_1837 d z (ec60404_5613_1_1980 m)

private theorem ec60404_5613_1_2044 :
    ∀ (d z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1817 d z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m)) :=
  fun (d z m : Nat) ↦ (ec60404_5613_1_2041 d z m).1

private theorem ec60404_5613_1_2045 :
    ∀ (z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1971 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1773 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) :=
  fun (z m : Nat) ↦ (ec60404_5613_1_2037 z m).1

private theorem ec60404_5613_1_2054 :
    ∀ (d z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2019 z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LT.lt Real Real.instLT (ec60404_5613_1_2019 z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2019 z m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_2019 z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2019 z m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LE.le Real Real.instLE (ec60404_5613_1_2019 z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2019 z m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_2019 z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LE.le Real Real.instLE (ec60404_5613_1_401 d) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2019 z m) → @LE.le Real Real.instLE (ec60404_5613_1_2019 z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_401 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2019 z m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_401 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2019 z m)))))))))))))) :=
  fun (d z m : Nat) ↦ ec60404_5613_1_414 d (ec60404_5613_1_2019 z m)

private theorem ec60404_5613_1_2056 :
    ∀ (d z m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2034 d z m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec60404_5613_1_2034 d z m) :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec60404_5613_1_2034 d z m)

private theorem ec60404_5613_1_2060 :
    ∀ (d z m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec60404_5613_1_2034 d z m)) (ec60404_5613_1_2034 d z m) :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec60404_5613_1_2034 d z m)

private theorem ec60404_5613_1_2061 :
    ∀ (i d z m : Nat) {b : Real} [inst : Preorder Real] [@PosMulStrictMono Real (@MulZeroClass.toMul Real (@instMulZeroClassOfSemiring Real Real.semiring)) (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real Real.semiring)) inst], @LT.lt Real (@Preorder.toLT Real inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real Real.semiring)))) (ec60404_5613_1_2030 i d z m) → @LT.lt Real (@Preorder.toLT Real inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real Real.semiring)))) b → @LT.lt Real (@Preorder.toLT Real inst) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@instMulZeroClassOfSemiring Real Real.semiring)))) (@HMul.hMul Real Real Real (@instHMul Real (@MulZeroClass.toMul Real (@instMulZeroClassOfSemiring Real Real.semiring))) (ec60404_5613_1_2030 i d z m) b) :=
  fun (i d z m : Nat) ↦ @ec60404_5613_1_101 (ec60404_5613_1_2030 i d z m)

private theorem ec60404_5613_1_2065 :
    ∀ (z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1733 z) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1733 z) (ec60404_5613_1_1980 m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1733 z) → @LT.lt Real Real.instLT (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1733 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1733 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1733 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_1733 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1733 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1733 z) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1733 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1733 z) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1733 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1733 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1733 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_1733 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1733 z) (ec60404_5613_1_1980 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1733 z) → @LE.le Real Real.instLE (ec60404_5613_1_1733 z) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1733 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1733 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1733 z) (ec60404_5613_1_1980 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1733 z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1733 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1733 z) (ec60404_5613_1_1980 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1733 z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1733 z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m)))))))))))))) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_1733 z) (ec60404_5613_1_1980 m)

private theorem ec60404_5613_1_2066 :
    ∀ (d z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2019 z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) :=
  fun (d z m : Nat) ↦ (ec60404_5613_1_2054 d z m).1

private theorem ec60404_5613_1_2076 :
    ∀ (d z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec60404_5613_1_2059 d z m))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec60404_5613_1_2059 d z m))) (ec60404_5613_1_2059 d z m)) :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec60404_5613_1_2059 d z m)

private theorem ec60404_5613_1_2079 :
    ∀ (d z m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec60404_5613_1_2059 d z m))) (ec60404_5613_1_2059 d z m) :=
  fun (d z m : Nat) ↦ (ec60404_5613_1_2076 d z m).2

private theorem ec60404_5613_1_2080 :
    ∀ (d z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec60404_5613_1_2059 d z m)) :=
  fun (d z m : Nat) ↦ (ec60404_5613_1_2076 d z m).1

private theorem ec60404_5613_1_2087 :
    ∀ (i d z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_54 i) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2059 d z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2059 d z m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_54 i) → @LT.lt Real Real.instLT (ec60404_5613_1_2059 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2059 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2059 d z m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2059 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_2059 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2059 d z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_54 i) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2059 d z m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2059 d z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_54 i) → @LE.le Real Real.instLE (ec60404_5613_1_2059 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2059 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2059 d z m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2059 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_2059 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2059 d z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_54 i) → @LE.le Real Real.instLE (ec60404_5613_1_54 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2059 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2059 d z m) → @LE.le Real Real.instLE (ec60404_5613_1_2059 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2059 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2059 d z m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2059 d z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_54 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2059 d z m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2059 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2059 d z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_54 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2059 d z m)))))))))))))) :=
  fun (i d z m : Nat) ↦ ec60404_5613_1_111 i (ec60404_5613_1_2059 d z m)

private theorem ec60404_5613_1_2089 :
    ∀ (d z m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_401 d) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2019 z m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) :=
  fun (d z m : Nat) ↦ (ec60404_5613_1_2054 d z m).2.2.2.2.1

private theorem ec60404_5613_1_2090 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1980 m) → @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (ec60404_5613_1_1971 m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1971 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1980 m) (ec60404_5613_1_1971 m)

private theorem ec60404_5613_1_2100 :
    ∀ (d z m : Nat), @Eq Real (ec60404_5613_1_2096 d z m) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2096 d z m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec60404_5613_1_2096 d z m)

private theorem ec60404_5613_1_2105 :
    ∀ (i d z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2071 d z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_2071 d z m) i)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_2071 d z m) i)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2071 d z m)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_2071 d z m) i) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2071 d z m) → @LE.le Real Real.instLE (ec60404_5613_1_2071 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast i) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_2071 d z m) i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (i d z m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec60404_5613_1_2071 d z m) i).2

private theorem ec60404_5613_1_2106 :
    ∀ (d z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1817 d z) (ec60404_5613_1_1980 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1817 d z)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_1980 m))) :=
  fun (d z m : Nat) ↦ (ec60404_5613_1_2041 d z m).2.2.2.2.2.2.2.2.2.2.1

private theorem ec60404_5613_1_2112 :
    ∀ (i d z m : Nat) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LE.le Real Real.instLE (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2093 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2093 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (i d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_2093 i d z m)

private theorem ec60404_5613_1_2117 :
    ∀ (i d z m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_2071 d z m) i)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast i) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2071 d z m))) :=
  fun (i d z m : Nat) ↦ (ec60404_5613_1_2105 i d z m).2.1

private theorem ec60404_5613_1_2118 :
    ∀ (m : Nat), @LE.le Real Real.instLE (ec60404_5613_1_1980 m) (ec60404_5613_1_1971 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_5613_1_1971 m) (ec60404_5613_1_1980 m) (ec60404_5613_1_1945 m)

private theorem ec60404_5613_1_2119 :
    ∀ (K d z m : Nat) (y a b c : Real), @Eq Real (ec60404_5613_1_2107 K d z m) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2107 K d z m) y) c :=
  fun (K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_5613_1_2107 K d z m)

private theorem ec60404_5613_1_2124 :
    ∀ (i K d z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2085 i d z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_417 K) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2085 i d z m) (ec60404_5613_1_417 K))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2085 i d z m) → @LT.lt Real Real.instLT (ec60404_5613_1_417 K) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2085 i d z m) (ec60404_5613_1_417 K)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_2085 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_417 K) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2085 i d z m) (ec60404_5613_1_417 K)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_2085 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_417 K) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2085 i d z m) (ec60404_5613_1_417 K))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2085 i d z m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_417 K) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2085 i d z m) (ec60404_5613_1_417 K))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2085 i d z m) → @LE.le Real Real.instLE (ec60404_5613_1_417 K) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2085 i d z m) (ec60404_5613_1_417 K)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_2085 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_417 K) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2085 i d z m) (ec60404_5613_1_417 K)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_2085 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_417 K) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2085 i d z m) (ec60404_5613_1_417 K))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2085 i d z m) → @LE.le Real Real.instLE (ec60404_5613_1_2085 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2085 i d z m) (ec60404_5613_1_417 K)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_417 K) → @LE.le Real Real.instLE (ec60404_5613_1_417 K) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2085 i d z m) (ec60404_5613_1_417 K)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2085 i d z m) (ec60404_5613_1_417 K)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2085 i d z m) (ec60404_5613_1_417 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2085 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_417 K)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2085 i d z m) (ec60404_5613_1_417 K)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2085 i d z m) (ec60404_5613_1_417 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2085 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_417 K)))))))))))))) :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_2085 i d z m) (ec60404_5613_1_417 K)

private theorem ec60404_5613_1_2126 :
    ∀ (d z m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (ec60404_5613_1_2114 d z m)) (ec60404_5613_1_2114 d z m) :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec60404_5613_1_2114 d z m)

private theorem ec60404_5613_1_2134 :
    ∀ (K d z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_52 K) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2096 d z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) (ec60404_5613_1_2096 d z m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_52 K) → @LT.lt Real Real.instLT (ec60404_5613_1_2096 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) (ec60404_5613_1_2096 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_52 K) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2096 d z m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) (ec60404_5613_1_2096 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_52 K) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_2096 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) (ec60404_5613_1_2096 d z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_52 K) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2096 d z m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) (ec60404_5613_1_2096 d z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_52 K) → @LE.le Real Real.instLE (ec60404_5613_1_2096 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) (ec60404_5613_1_2096 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_52 K) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2096 d z m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) (ec60404_5613_1_2096 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_52 K) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_2096 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) (ec60404_5613_1_2096 d z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_52 K) → @LE.le Real Real.instLE (ec60404_5613_1_52 K) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) (ec60404_5613_1_2096 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2096 d z m) → @LE.le Real Real.instLE (ec60404_5613_1_2096 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) (ec60404_5613_1_2096 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) (ec60404_5613_1_2096 d z m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) (ec60404_5613_1_2096 d z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_52 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2096 d z m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) (ec60404_5613_1_2096 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) (ec60404_5613_1_2096 d z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_52 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2096 d z m)))))))))))))) :=
  fun (K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_52 K) (ec60404_5613_1_2096 d z m)

private theorem ec60404_5613_1_2140 :
    ∀ (i K d z m : Nat), @Eq Real (ec60404_5613_1_2130 i K d z m) (ec60404_5613_1_2130 i K d z m) :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_5613_1_2130 i K d z m)

private theorem ec60404_5613_1_2141 :
    ∀ (K d z m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2132 K d z m) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec60404_5613_1_2132 K d z m) :=
  fun (K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec60404_5613_1_2132 K d z m)

private theorem ec60404_5613_1_2142 :
    ∀ (i d z m : Nat), @LT.lt Real (@Preorder.toLT Real (@PartialOrder.toPreorder Real Real.partialOrder)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real (@MulZeroClass.toZero Real (@MulZeroOneClass.toMulZeroClass Real (@MonoidWithZero.toMulZeroOneClass Real (@Semiring.toMonoidWithZero Real Real.semiring)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real (@MonoidWithZero.toMonoid Real (@Semiring.toMonoidWithZero Real Real.semiring))))) (ec60404_5613_1_2000 d z m) i) :=
  fun (i d z m : Nat) ↦ @ec60404_5613_1_106 (ec60404_5613_1_2000 d z m) ec60404_5613_1_93 ec60404_5613_1_91 (ec60404_5613_1_1995 d z m) i

private theorem ec60404_5613_1_2144 :
    ∀ (m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1923 m) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_431 m) (ec60404_5613_1_1923 m) (ec60404_5613_1_1947 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_5613_1_1923 m) (ec60404_5613_1_431 m) (ec60404_5613_1_120 m))

private theorem ec60404_5613_1_2145 :
    ∀ (z m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) :=
  fun (z m : Nat) ↦ (ec60404_5613_1_2037 z m).2.2.2.2.1 (ec60404_5613_1_1973 m) (ec60404_5613_1_1865 z)

private theorem ec60404_5613_1_2163 :
    ∀ (d z m : Nat), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_2059 d z m) → @LE.le Real Real.instLE (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2096 d z m) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_2096 d z m) :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2096 d z m)

private theorem ec60404_5613_1_2166 :
    ∀ (d z m : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_2059 d z m) → @LE.le Real Real.instLE (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2096 d z m) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_2096 d z m) :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2096 d z m)

private theorem ec60404_5613_1_2167 :
    ∀ (i d z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2071 d z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LT.lt Real Real.instLT (ec60404_5613_1_2071 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2071 d z m) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec60404_5613_1_2071 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2071 d z m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LE.le Real Real.instLE (ec60404_5613_1_2071 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2071 d z m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec60404_5613_1_2071 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2093 i d z m) → @LE.le Real Real.instLE (ec60404_5613_1_2093 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2071 d z m) → @LE.le Real Real.instLE (ec60404_5613_1_2071 d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2093 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2071 d z m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2093 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2071 d z m)))))))))))))) :=
  fun (i d z m : Nat) ↦ ec60404_5613_1_2112 i d z m (ec60404_5613_1_2071 d z m)

private theorem ec60404_5613_1_2169 :
    ∀ (i d z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_2071 d z m) i) :=
  fun (i d z m : Nat) ↦ (ec60404_5613_1_2105 i d z m).1 (ec60404_5613_1_2080 d z m)

private theorem ec60404_5613_1_2174 :
    ∀ (i K d z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2164 i d z m) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_2164 i d z m) K)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_2164 i d z m) K)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2164 i d z m)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast K) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_2164 i d z m) K) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec60404_5613_1_2164 i d z m) → @LE.le Real Real.instLE (ec60404_5613_1_2164 i d z m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast K) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_2164 i d z m) K) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (i K d z m : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec60404_5613_1_2164 i d z m) K).2

private theorem ec60404_5613_1_2180 :
    ∀ (i K d z m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec60404_5613_1_2164 i d z m) K)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2164 i d z m))) :=
  fun (i K d z m : Nat) ↦ (ec60404_5613_1_2174 i K d z m).2.1

private theorem ec60404_5613_1_2187 :
    ∀ (i d z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2093 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2071 d z m))) :=
  fun (i d z m : Nat) ↦ (ec60404_5613_1_2167 i d z m).2.2.2.2.2.2.2.2.2.2.1

private theorem ec60404_5613_1_2218 :
    ∀ (d z m : Nat), @LE.le Real Real.instLE (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2096 d z m) :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2079 d z m)

private theorem ec60404_5613_1_2243 :
    ∀ (z m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1971 m) (ec60404_5613_1_1773 z)) (ec60404_5613_1_2016 z m) :=
  fun (z m : Nat) ↦ ec60404_5613_1_1977 m (ec60404_5613_1_1773 z) (ec60404_5613_1_1999 m) (ec60404_5613_1_1816 z) (ec60404_5613_1_2016 z m) (ec60404_5613_1_1984 m) (ec60404_5613_1_1803 z) (ec60404_5613_1_2011 m (ec60404_5613_1_1816 z) (ec60404_5613_1_1816 z) (ec60404_5613_1_1827 z))

private theorem ec60404_5613_1_2247 :
    ∀ (K d z m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) ec60404_5613_1_127) (ec60404_5613_1_2114 d z m)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) (ec60404_5613_1_2114 d z m)) :=
  fun (K d z m : Nat) ↦ ec60404_5613_1_293 K (ec60404_5613_1_2114 d z m) (ec60404_5613_1_2114 d z m) (ec60404_5613_1_2126 d z m)

private theorem ec60404_5613_1_2288 :
    ∀ (i d z m : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_2093 i d z m) (ec60404_5613_1_2071 d z m)) :=
  fun (i d z m : Nat) ↦ (ec60404_5613_1_2167 i d z m).1 (ec60404_5613_1_2169 i d z m) (ec60404_5613_1_2080 d z m)

private theorem ec60404_5613_1_2311 :
    ∀ (i K d z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2302 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2302 i K d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_150 d_1) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_209 (ec60404_5613_1_2302 i K d z m)

private theorem ec60404_5613_1_2312 :
    ∀ (i K d z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2302 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2302 i K d z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_150 d_1) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_230 (ec60404_5613_1_2302 i K d z m)

private theorem ec60404_5613_1_2315 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2302 i K d z m) ec60404_5613_1_150 (ec60404_5613_1_2302 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_238 (ec60404_5613_1_2302 i K d z m)

private theorem ec60404_5613_1_2317 :
    ∀ (i K d z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2302 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2302 i K d z m) d_1 t :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_201 (ec60404_5613_1_2302 i K d z m)

private theorem ec60404_5613_1_2318 :
    ∀ (i K d z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2313 i K d z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2313 i K d z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2313 i K d z m) (Nat.add k l) (Bool.or s t) :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_2313 i K d z m)

private theorem ec60404_5613_1_2320 :
    ∀ (i K d z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2313 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_2313 i K d z m)

private theorem ec60404_5613_1_2329 :
    ∀ (i K d z m : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2313 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2313 i K d z m) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2313 i K d z m) (Nat.add k l) Bool.false :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_2313 i K d z m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero

private theorem ec60404_5613_1_2352 :
    ∀ (d z m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2018 z m)) (ec60404_5613_1_2034 d z m) :=
  fun (d z m : Nat) ↦ ec60404_5613_1_408 d (ec60404_5613_1_2018 z m) (ec60404_5613_1_542 d) (ec60404_5613_1_2016 z m) (ec60404_5613_1_2034 d z m) (ec60404_5613_1_409 d) (ec60404_5613_1_2243 z m) (ec60404_5613_1_1978 m (ec60404_5613_1_542 d) (ec60404_5613_1_1816 z) (ec60404_5613_1_1922 d z) (ec60404_5613_1_1878 d z))

private theorem ec60404_5613_1_2374 :
    ∀ (K d z m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) (ec60404_5613_1_2096 d z m)) (ec60404_5613_1_2132 K d z m) :=
  fun (K d z m : Nat) ↦ ec60404_5613_1_90 K (ec60404_5613_1_2096 d z m) (ec60404_5613_1_392 K) (ec60404_5613_1_2114 d z m) (ec60404_5613_1_2132 K d z m) (ec60404_5613_1_98 K) (ec60404_5613_1_2100 d z m) (ec60404_5613_1_2247 K d z m)

private theorem ec60404_5613_1_2375 :
    ∀ (i d z m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2096 d z m)) (ec60404_5613_1_2133 i d z m) :=
  fun (i d z m : Nat) ↦ ec60404_5613_1_58 i (ec60404_5613_1_2096 d z m) (ec60404_5613_1_389 i) (ec60404_5613_1_2114 d z m) (ec60404_5613_1_2133 i d z m) (ec60404_5613_1_97 i) (ec60404_5613_1_2100 d z m) (ec60404_5613_1_306 i (ec60404_5613_1_2114 d z m) (ec60404_5613_1_2114 d z m) (ec60404_5613_1_2126 d z m))

private theorem ec60404_5613_1_2378 :
    ∀ (i K d z m : Nat), @Eq Real (ec60404_5613_1_2130 i K d z m) (ec60404_5613_1_2131 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_78 K (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2111 i d z m) (ec60404_5613_1_2130 i K d z m) (ec60404_5613_1_2131 i K d z m) (ec60404_5613_1_2140 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_5613_1_2131 i K d z m)) (ec60404_5613_1_2117 i d z m)

private theorem ec60404_5613_1_2400 :
    ∀ (d z m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) :=
  fun (d z m : Nat) ↦ ec60404_5613_1_2089 d z m (ec60404_5613_1_423 d (ec60404_5613_1_203 (ec60404_5613_1_667 d) (ec60404_5613_1_387 ec60404_5613_1_691) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_401 d) (nat_lit 0) ec60404_5613_1_281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_5613_1_720 d)) (ec60404_5613_1_726 d ec60404_5613_1_15 (ec60404_5613_1_401 d) ec60404_5613_1_309 (ec60404_5613_1_1237 d)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_5613_1_752 d ec60404_5613_1_366 ec60404_5613_1_691 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_720 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_53 d) (nat_lit 0) ec60404_5613_1_332 (ec60404_5613_1_753 d) (ec60404_5613_1_740 d ec60404_5613_1_63 (ec60404_5613_1_53 d) (ec60404_5613_1_575 d) (ec60404_5613_1_728 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules d).1) (ec60404_5613_1_752 d ec60404_5613_1_258 ec60404_5613_1_584 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_720 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_127 (nat_lit 0) ec60404_5613_1_196 (ec60404_5613_1_753 d) (ec60404_5613_1_740 d (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1404 d)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_5613_1_720 d) (ec60404_5613_1_276 d) (ec60404_5613_1_401 d) ec60404_5613_1_485 ec60404_5613_1_308 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_5613_1_720 d) (ec60404_5613_1_53 d) ec60404_5613_1_127 ec60404_5613_1_338 ec60404_5613_1_204 (ec60404_5613_1_726 d ec60404_5613_1_63 (ec60404_5613_1_53 d) (ec60404_5613_1_575 d) (ec60404_5613_1_728 d)) (ec60404_5613_1_726 d (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1404 d))) (ec60404_5613_1_740 d ec60404_5613_1_15 (ec60404_5613_1_401 d) ec60404_5613_1_309 (ec60404_5613_1_1237 d)) (ec60404_5613_1_262 d)))))) (ec60404_5613_1_2145 z m)

private theorem ec60404_5613_1_2404 :
    ∀ (i d z m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2059 d z m)) (ec60404_5613_1_2069 i d z m) :=
  fun (i d z m : Nat) ↦ ec60404_5613_1_58 i (ec60404_5613_1_2059 d z m) (ec60404_5613_1_389 i) (ec60404_5613_1_2034 d z m) (ec60404_5613_1_2069 i d z m) (ec60404_5613_1_97 i) (ec60404_5613_1_2352 d z m) (ec60404_5613_1_306 i (ec60404_5613_1_2034 d z m) (ec60404_5613_1_2034 d z m) (ec60404_5613_1_2060 d z m))

private theorem ec60404_5613_1_2406 :
    ∀ (z m : Nat), @Eq Real (ec60404_5613_1_2025 z m) (ec60404_5613_1_2014 z m) :=
  fun (z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_5613_1_1733 z) (ec60404_5613_1_1971 m) (ec60404_5613_1_1980 m) (ec60404_5613_1_2025 z m) (ec60404_5613_1_2014 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_5613_1_1742 z (ec60404_5613_1_1971 m)) (ec60404_5613_1_2025 z m) (ec60404_5613_1_2026 z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_5613_1_1733 z) (ec60404_5613_1_1971 m) (ec60404_5613_1_1786 z) (ec60404_5613_1_1999 m) (ec60404_5613_1_2026 z m) (ec60404_5613_1_1758 z) (ec60404_5613_1_1984 m) (ec60404_5613_1_1978 m (ec60404_5613_1_1786 z) ec60404_5613_1_127 (ec60404_5613_1_1786 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec60404_5613_1_1786 z)))) (ec60404_5613_1_1977 m (ec60404_5613_1_1733 z) (ec60404_5613_1_1999 m) (ec60404_5613_1_1786 z) (ec60404_5613_1_2026 z m) (ec60404_5613_1_1984 m) (ec60404_5613_1_1758 z) (ec60404_5613_1_2011 m (ec60404_5613_1_1786 z) (ec60404_5613_1_1786 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec60404_5613_1_1786 z))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_5613_1_2014 z m)) (ec60404_5613_1_1945 m)

private theorem ec60404_5613_1_2411 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m)

private theorem ec60404_5613_1_2412 :
    ∀ (i K d z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6718547818531869943907995018854700) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6718547818531869943907995018854700) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) d_1 t :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m)

private theorem ec60404_5613_1_2413 :
    ∀ (i K d z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6718547818531869943907995018854700) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6718547818531869943907995018854700) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_622 d_1) :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m)

private theorem ec60404_5613_1_2415 :
    ∀ (i K d z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6718547818531869943907995018854700) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6718547818531869943907995018854700) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6718547818531869943907995018854700) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_622 d_1) :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m)

private theorem ec60404_5613_1_2416 :
    ∀ (i K d z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2410 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2410 i K d z m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add k l) Bool.false :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_2410 i K d z m)

private theorem ec60404_5613_1_2417 :
    ∀ (i K d z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2410 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2410 i K d z m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add k l) Bool.false :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_5613_1_2410 i K d z m)

private theorem ec60404_5613_1_2418 :
    ∀ (i K d z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2410 i K d z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2410 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_5613_1_2410 i K d z m)

private theorem ec60404_5613_1_2419 :
    ∀ (i K d z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add k l) (Bool.or s t) :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_2410 i K d z m)

private theorem ec60404_5613_1_2420 :
    ∀ (i K d z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2410 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2410 i K d z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add k l) Bool.true :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_2410 i K d z m)

private theorem ec60404_5613_1_2421 :
    ∀ (i K d z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.mul (Nat.succ n) k) s :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_5613_1_2410 i K d z m)

private theorem ec60404_5613_1_2422 :
    ∀ (i K d z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2410 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2410 i K d z m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add k l) Bool.false :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_5613_1_2410 i K d z m)

private theorem ec60404_5613_1_2423 :
    ∀ (i K d z m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2410 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2410 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_5613_1_2410 i K d z m)

private theorem ec60404_5613_1_2424 :
    ∀ (i K d z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2410 i K d z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2410 i K d z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2410 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_5613_1_2410 i K d z m)

private theorem ec60404_5613_1_2426 :
    ∀ (i K d z m n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2410 i K d z m) ec60404_5613_1_127 ec60404_5613_1_629 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2410 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec60404_5613_1_127) (Nat.mul n ec60404_5613_1_629) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2418 i K d z m ec60404_5613_1_127 ec60404_5613_1_629

private theorem ec60404_5613_1_2442 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2302 i K d z m) ec60404_5613_1_63 (ec60404_5613_1_2249 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2317 i K d z m ec60404_5613_1_63 (ec60404_5613_1_2107 K d z m) (ec60404_5613_1_2249 i K d z m) (ec60404_5613_1_2315 i K d z m)

private theorem ec60404_5613_1_2445 :
    ∀ (i K d z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_436 d_1) :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m)

private theorem ec60404_5613_1_2446 :
    ∀ (i K d z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_436 d_1) :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m)

private theorem ec60404_5613_1_2447 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m) :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m)

private theorem ec60404_5613_1_2448 :
    ∀ (i K d z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m) d_1 t :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m)

private theorem ec60404_5613_1_2449 :
    ∀ (i K d z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2444 i K d z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2444 i K d z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2444 i K d z m) (Nat.add k l) (Bool.or s t) :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_2444 i K d z m)

private theorem ec60404_5613_1_2450 :
    ∀ (i K d z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2444 i K d z m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2444 i K d z m) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2444 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_5613_1_2444 i K d z m)

private theorem ec60404_5613_1_2451 :
    ∀ (i K d z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2444 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2444 i K d z m) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2444 i K d z m) (Nat.add k l) Bool.false :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_5613_1_2444 i K d z m)

private theorem ec60404_5613_1_2453 :
    ∀ (i K d z m k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2444 i K d z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2444 i K d z m) (Nat.mul (Nat.succ n) k) s :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_5613_1_2444 i K d z m)

private theorem ec60404_5613_1_2454 :
    ∀ (i K d z m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2444 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2444 i K d z m) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2444 i K d z m) (Nat.add k l) Bool.true :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_2444 i K d z m)

private theorem ec60404_5613_1_2460 :
    ∀ (i K d : Nat) (B : Real) (z m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_41 m) (ec60404_5613_1_1923 m)) :=
  fun (i K d : Nat) (B : Real) (z m : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2012 m (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1953 i K d) (ec60404_5613_1_41 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1953 i K d) (ec60404_5613_1_155 (ec60404_5613_1_1322 i K d) ec60404_5613_1_560 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1953 i K d) (nat_lit 0) ec60404_5613_1_193 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_5613_1_1944 i K d)) (ec60404_5613_1_1951 i K d ec60404_5613_1_34 (ec60404_5613_1_1953 i K d) (ec60404_5613_1_1934 i K d) (ec60404_5613_1_1931 i K d)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_1944 i K d) ec60404_5613_1_322 ec60404_5613_1_416 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_5613_1_1944 i K d) ec60404_5613_1_210 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_1944 i K d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_1955 i K d) (nat_lit 0) ec60404_5613_1_144 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_1944 i K d)) (ec60404_5613_1_1936 i K d (nat_lit 1) (ec60404_5613_1_1955 i K d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_5613_1_1932 i K d)) (ec60404_5613_1_1708 i K d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_1944 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_5613_1_1955 i K d)) (ec60404_5613_1_1953 i K d) ec60404_5613_1_214 ec60404_5613_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_5613_1_1944 i K d) (ec60404_5613_1_1955 i K d) ec60404_5613_1_158 (nat_lit 1048576) (ec60404_5613_1_1951 i K d (nat_lit 1) (ec60404_5613_1_1955 i K d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) (ec60404_5613_1_1932 i K d))) (ec60404_5613_1_1936 i K d ec60404_5613_1_34 (ec60404_5613_1_1953 i K d) (ec60404_5613_1_1934 i K d) (ec60404_5613_1_1931 i K d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs (ec60404_5613_1_1953 i K d) (nat_lit 1048576) (ec60404_5613_1_1955 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex (ec60404_5613_1_1953 i K d))).1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false (ec60404_5613_1_1953 i K d) (nat_lit 3) (ec60404_5613_1_41 m) (@id (ec60404_5613_1_974 i K d (ec60404_5613_1_41 m)) (@ec60404_5613_1_69 (ec60404_5613_1_999 i K d) (ec60404_5613_1_1034 i K d) m (ec60404_5613_1_1961 i K d B z m genericMarker).1)))) (ec60404_5613_1_2144 m)

private theorem ec60404_5613_1_2463 :
    ∀ (d z m : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2059 d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec60404_5613_1_2042 d z m)) :=
  fun (d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2042 d z m) (ec60404_5613_1_1825 d z (ec60404_5613_1_1971 m) (ec60404_5613_1_1980 m) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2042 d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_5613_1_1920 d z (ec60404_5613_1_1971 m)) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2034 d z m) (ec60404_5613_1_1828 d z (ec60404_5613_1_1971 m) (ec60404_5613_1_1922 d z) (ec60404_5613_1_1999 m) (ec60404_5613_1_2034 d z m) (ec60404_5613_1_1892 d z) (ec60404_5613_1_1984 m) (ec60404_5613_1_1978 m (ec60404_5613_1_1922 d z) ec60404_5613_1_127 (ec60404_5613_1_1922 d z) (ec60404_5613_1_1842 d z))) (ec60404_5613_1_2352 d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_5613_1_2042 d z m)) (ec60404_5613_1_1945 m))

private theorem ec60404_5613_1_2484 :
    ∀ (i K d z m : Nat), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_52 K) (ec60404_5613_1_2111 i d z m)) (ec60404_5613_1_2143 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_90 K (ec60404_5613_1_2111 i d z m) (ec60404_5613_1_392 K) (ec60404_5613_1_2133 i d z m) (ec60404_5613_1_2143 i K d z m) (ec60404_5613_1_98 K) (ec60404_5613_1_2375 i d z m) (ec60404_5613_1_72 i (ec60404_5613_1_392 K) (ec60404_5613_1_2114 d z m) (ec60404_5613_1_2132 K d z m) (ec60404_5613_1_2247 K d z m))

private theorem ec60404_5613_1_2486 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_1733 z) (ec60404_5613_1_1980 m)) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ (ec60404_5613_1_2065 z m).1 ((ec60404_5613_1_1768 z).2.1 (ec60404_5613_1_1885 i K d B z genericMarker)) (ec60404_5613_1_2460 i K d B z m genericMarker_1)

private theorem ec60404_5613_1_2495 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2066 d z m (ec60404_5613_1_1694 d) (ec60404_5613_1_2045 z m (ec60404_5613_1_2090 m (ec60404_5613_1_2460 i K d B z m genericMarker_1) (ec60404_5613_1_2118 m)) (ec60404_5613_1_1891 i K d B z genericMarker))

private theorem ec60404_5613_1_2498 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_54 i) (ec60404_5613_1_2059 d z m)) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ (ec60404_5613_1_2087 i d z m).1 (ec60404_5613_1_1914 i hi) (ec60404_5613_1_2495 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_2500 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2302 i K d z m) ec60404_5613_1_15 (ec60404_5613_1_2193 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2317 i K d z m ec60404_5613_1_15 (ec60404_5613_1_2130 i K d z m) (ec60404_5613_1_2193 i K d z m) (ec60404_5613_1_2442 i K d z m)

private theorem ec60404_5613_1_2509 :
    ∀ (i K d z m : Nat), @Eq Real (ec60404_5613_1_2175 i K d z m) (ec60404_5613_1_2196 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_78 K (ec60404_5613_1_2170 i d z m) (ec60404_5613_1_2178 i d z m) (ec60404_5613_1_2175 i K d z m) (ec60404_5613_1_2196 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_5613_1_2175 i K d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec60404_5613_1_52 K) (ec60404_5613_1_2108 i d z m) (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2130 i K d z m) (ec60404_5613_1_2107 K d z m) (ec60404_5613_1_2140 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_5613_1_2107 K d z m))) (ec60404_5613_1_2187 i d z m (ec60404_5613_1_2288 i d z m))

private theorem ec60404_5613_1_2539 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) ec60404_5613_1_602 (ec60404_5613_1_2397 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2412 i K d z m ec60404_5613_1_602 (ec60404_5613_1_2048 z m) (ec60404_5613_1_2397 i K d z m) (ec60404_5613_1_2411 i K d z m)

private theorem ec60404_5613_1_2546 :
    ∀ (i K d z m : Nat), @Eq Real (ec60404_5613_1_2131 i K d z m) (ec60404_5613_1_2094 i K d z m) :=
  fun (i K d z m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec60404_5613_1_1919 i K) (ec60404_5613_1_2096 d z m) (ec60404_5613_1_2059 d z m) (ec60404_5613_1_2131 i K d z m) (ec60404_5613_1_2094 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_5613_1_1911 i K (ec60404_5613_1_2096 d z m)) (ec60404_5613_1_2131 i K d z m) (ec60404_5613_1_2143 i K d z m) (ec60404_5613_1_1926 i K (ec60404_5613_1_2096 d z m) (ec60404_5613_1_1921 i K) (ec60404_5613_1_2114 d z m) (ec60404_5613_1_2143 i K d z m) (ec60404_5613_1_1909 i K) (ec60404_5613_1_2100 d z m) (ec60404_5613_1_1912 i K (ec60404_5613_1_2114 d z m) (ec60404_5613_1_2132 K d z m) (ec60404_5613_1_2247 K d z m))) (ec60404_5613_1_2484 i K d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_5613_1_2094 i K d z m)) (ec60404_5613_1_2079 d z m)

private theorem ec60404_5613_1_2551 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m) ec60404_5613_1_419 (ec60404_5613_1_2429 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2448 i K d z m ec60404_5613_1_419 (ec60404_5613_1_2107 K d z m) (ec60404_5613_1_2429 i K d z m) (ec60404_5613_1_2447 i K d z m)

private theorem ec60404_5613_1_2583 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) ec60404_5613_1_593 (ec60404_5613_1_2394 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2412 i K d z m ec60404_5613_1_593 (ec60404_5613_1_1782 z) (ec60404_5613_1_2394 i K d z m) (ec60404_5613_1_2539 i K d z m)

private theorem ec60404_5613_1_2584 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m) ec60404_5613_1_398 (ec60404_5613_1_2409 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2448 i K d z m ec60404_5613_1_398 (ec60404_5613_1_2130 i K d z m) (ec60404_5613_1_2409 i K d z m) (ec60404_5613_1_2551 i K d z m)

private theorem ec60404_5613_1_2585 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) ec60404_5613_1_562 (ec60404_5613_1_2381 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2412 i K d z m ec60404_5613_1_562 (ec60404_5613_1_2135 i K d z m) (ec60404_5613_1_2381 i K d z m) (ec60404_5613_1_2583 i K d z m)

private theorem ec60404_5613_1_2589 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m) ec60404_5613_1_374 (ec60404_5613_1_2395 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2448 i K d z m ec60404_5613_1_374 (ec60404_5613_1_2116 i K d z m) (ec60404_5613_1_2395 i K d z m) (ec60404_5613_1_2584 i K d z m)

private theorem ec60404_5613_1_2590 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) ec60404_5613_1_549 (ec60404_5613_1_2370 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2412 i K d z m ec60404_5613_1_549 (ec60404_5613_1_2052 z m) (ec60404_5613_1_2370 i K d z m) (ec60404_5613_1_2585 i K d z m)

private theorem ec60404_5613_1_2592 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) ec60404_5613_1_532 (ec60404_5613_1_2366 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2412 i K d z m ec60404_5613_1_532 (ec60404_5613_1_1796 z) (ec60404_5613_1_2366 i K d z m) (ec60404_5613_1_2590 i K d z m)

private theorem ec60404_5613_1_2593 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m) ec60404_5613_1_331 (ec60404_5613_1_2384 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2448 i K d z m ec60404_5613_1_331 (ec60404_5613_1_2099 i d z m) (ec60404_5613_1_2384 i K d z m) (ec60404_5613_1_2589 i K d z m)

private theorem ec60404_5613_1_2594 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) ec60404_5613_1_519 (ec60404_5613_1_2362 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2412 i K d z m ec60404_5613_1_519 (ec60404_5613_1_449 K) (ec60404_5613_1_2362 i K d z m) (ec60404_5613_1_2592 i K d z m)

private theorem ec60404_5613_1_2595 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m) ec60404_5613_1_291 (ec60404_5613_1_2354 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2448 i K d z m ec60404_5613_1_291 (ec60404_5613_1_2175 i K d z m) (ec60404_5613_1_2354 i K d z m) (ec60404_5613_1_2593 i K d z m)

private theorem ec60404_5613_1_2599 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) ec60404_5613_1_504 (ec60404_5613_1_2356 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2412 i K d z m ec60404_5613_1_504 (ec60404_5613_1_1813 z) (ec60404_5613_1_2356 i K d z m) (ec60404_5613_1_2594 i K d z m)

private theorem ec60404_5613_1_2600 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m) ec60404_5613_1_216 (ec60404_5613_1_2344 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2448 i K d z m ec60404_5613_1_216 (ec60404_5613_1_2094 i K d z m) (ec60404_5613_1_2344 i K d z m) (ec60404_5613_1_2595 i K d z m)

private theorem ec60404_5613_1_2601 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) ec60404_5613_1_478 (ec60404_5613_1_2350 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2412 i K d z m ec60404_5613_1_478 (ec60404_5613_1_421 d) (ec60404_5613_1_2350 i K d z m) (ec60404_5613_1_2599 i K d z m)

private theorem ec60404_5613_1_2604 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m) ec60404_5613_1_129 (ec60404_5613_1_2244 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2448 i K d z m ec60404_5613_1_129 (ec60404_5613_1_2177 i K d z m) (ec60404_5613_1_2244 i K d z m) (ec60404_5613_1_2600 i K d z m)

private theorem ec60404_5613_1_2605 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) ec60404_5613_1_443 (ec60404_5613_1_2338 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2412 i K d z m ec60404_5613_1_443 (ec60404_5613_1_2081 d z m) (ec60404_5613_1_2338 i K d z m) (ec60404_5613_1_2601 i K d z m)

private theorem ec60404_5613_1_2606 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m) ec60404_5613_1_65 (ec60404_5613_1_2219 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2448 i K d z m ec60404_5613_1_65 (ec60404_5613_1_2025 z m) (ec60404_5613_1_2219 i K d z m) (ec60404_5613_1_2604 i K d z m)

private theorem ec60404_5613_1_2609 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) ec60404_5613_1_420 (ec60404_5613_1_2332 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2412 i K d z m ec60404_5613_1_420 (ec60404_5613_1_125 i) (ec60404_5613_1_2332 i K d z m) (ec60404_5613_1_2605 i K d z m)

private theorem ec60404_5613_1_2610 :
    ∀ (i K d z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m)) (ec60404_5613_1_2131 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_436 ec60404_5613_1_5) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2446 i K d z m ec60404_5613_1_5 (ec60404_5613_1_2131 i K d z m) (ec60404_5613_1_2127 z m) (ec60404_5613_1_2606 i K d z m)

private theorem ec60404_5613_1_2611 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m) ec60404_5613_1_5 (ec60404_5613_1_2127 z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2448 i K d z m ec60404_5613_1_5 (ec60404_5613_1_2131 i K d z m) (ec60404_5613_1_2127 z m) (ec60404_5613_1_2606 i K d z m)

private theorem ec60404_5613_1_2612 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) ec60404_5613_1_393 (ec60404_5613_1_2294 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2412 i K d z m ec60404_5613_1_393 (ec60404_5613_1_1802 z) (ec60404_5613_1_2294 i K d z m) (ec60404_5613_1_2609 i K d z m)

private theorem ec60404_5613_1_2614 :
    ∀ (i K d z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m)) (ec60404_5613_1_1752 z) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_622 ec60404_5613_1_376) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2415 i K d z m ec60404_5613_1_376 (ec60404_5613_1_1752 z) (ec60404_5613_1_2274 i K d z m) (ec60404_5613_1_2612 i K d z m)

private theorem ec60404_5613_1_2615 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) ec60404_5613_1_376 (ec60404_5613_1_2274 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2412 i K d z m ec60404_5613_1_376 (ec60404_5613_1_1752 z) (ec60404_5613_1_2274 i K d z m) (ec60404_5613_1_2612 i K d z m)

private theorem ec60404_5613_1_2618 :
    ∀ (i K d z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m)) (ec60404_5613_1_1955 i K d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_622 ec60404_5613_1_330) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2415 i K d z m ec60404_5613_1_330 (ec60404_5613_1_1955 i K d) (ec60404_5613_1_2257 i d z m) (ec60404_5613_1_2615 i K d z m)

private theorem ec60404_5613_1_2619 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) ec60404_5613_1_330 (ec60404_5613_1_2257 i d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2412 i K d z m ec60404_5613_1_330 (ec60404_5613_1_1955 i K d) (ec60404_5613_1_2257 i d z m) (ec60404_5613_1_2615 i K d z m)

private theorem ec60404_5613_1_2621 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) ec60404_5613_1_303 (ec60404_5613_1_2240 i d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2412 i K d z m ec60404_5613_1_303 (ec60404_5613_1_2028 m) (ec60404_5613_1_2240 i d z m) (ec60404_5613_1_2619 i K d z m)

private theorem ec60404_5613_1_2623 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) ec60404_5613_1_224 (ec60404_5613_1_2223 i d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2412 i K d z m ec60404_5613_1_224 (ec60404_5613_1_1927 d z) (ec60404_5613_1_2223 i d z m) (ec60404_5613_1_2621 i K d z m)

private theorem ec60404_5613_1_2624 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) ec60404_5613_1_132 (ec60404_5613_1_2155 i d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2412 i K d z m ec60404_5613_1_132 (ec60404_5613_1_2075 d z m) (ec60404_5613_1_2155 i d z m) (ec60404_5613_1_2623 i K d z m)

private theorem ec60404_5613_1_2626 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) ec60404_5613_1_77 (ec60404_5613_1_2138 i d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2412 i K d z m ec60404_5613_1_77 ec60404_5613_1_445 (ec60404_5613_1_2138 i d z m) (ec60404_5613_1_2624 i K d z m)

private theorem ec60404_5613_1_2629 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) ec60404_5613_1_38 ec60404_5613_1_272 :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2412 i K d z m ec60404_5613_1_38 (ec60404_5613_1_2097 i d z m) ec60404_5613_1_272 (ec60404_5613_1_2626 i K d z m)

private theorem ec60404_5613_1_2630 :
    ∀ (i K d z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m)) ec60404_5613_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_622 (nat_lit 1)) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2415 i K d z m (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6718547818531869943907995018854700)) (ec60404_5613_1_2629 i K d z m)

private theorem ec60404_5613_1_2668 :
    ∀ (i K d z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) ec60404_5613_1_1179 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_995 ec60404_5613_1_1179) (Bool.or Bool.true Bool.false) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2419 i K d z m ec60404_5613_1_995 ec60404_5613_1_1179 Bool.true Bool.false (ec60404_5613_1_2421 i K d z m ec60404_5613_1_975 Bool.true (nat_lit 262143) (ec60404_5613_1_2420 i K d z m ec60404_5613_1_482 ec60404_5613_1_173 ec60404_5613_1_686 ec60404_5613_1_646 (ec60404_5613_1_2423 i K d z m ec60404_5613_1_445 ec60404_5613_1_668 (nat_lit 100) (ec60404_5613_1_2413 i K d z m ec60404_5613_1_77 ec60404_5613_1_445 (ec60404_5613_1_2138 i d z m) (ec60404_5613_1_2624 i K d z m))) (ec60404_5613_1_2426 i K d z m (nat_lit 70) (ec60404_5613_1_2630 i K d z m)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))

private theorem ec60404_5613_1_2670 :
    ∀ (i K d z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) ec60404_5613_1_1567 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1454 ec60404_5613_1_1567) (Bool.or Bool.false Bool.false) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2419 i K d z m ec60404_5613_1_1454 ec60404_5613_1_1567 Bool.false Bool.false (ec60404_5613_1_2419 i K d z m ec60404_5613_1_1205 ec60404_5613_1_1165 Bool.false Bool.false (ec60404_5613_1_2421 i K d z m ec60404_5613_1_1185 Bool.false (nat_lit 26214399) (ec60404_5613_1_2422 i K d z m (ec60404_5613_1_1813 z) (ec60404_5613_1_1814 z) ec60404_5613_1_849 ec60404_5613_1_868 (ec60404_5613_1_2413 i K d z m ec60404_5613_1_504 (ec60404_5613_1_1813 z) (ec60404_5613_1_2356 i K d z m) (ec60404_5613_1_2594 i K d z m)) (ec60404_5613_1_2413 i K d z m ec60404_5613_1_532 (ec60404_5613_1_1796 z) (ec60404_5613_1_2366 i K d z m) (ec60404_5613_1_2590 i K d z m)) (ec60404_5613_1_1810 z))) (ec60404_5613_1_2421 i K d z m ec60404_5613_1_1152 Bool.false (nat_lit 26214399) (ec60404_5613_1_2417 i K d z m (ec60404_5613_1_1807 z) (ec60404_5613_1_1796 z) ec60404_5613_1_790 ec60404_5613_1_867 (ec60404_5613_1_2423 i K d z m (ec60404_5613_1_1752 z) ec60404_5613_1_762 (nat_lit 54) (ec60404_5613_1_2413 i K d z m ec60404_5613_1_376 (ec60404_5613_1_1752 z) (ec60404_5613_1_2274 i K d z m) (ec60404_5613_1_2612 i K d z m))) (ec60404_5613_1_2415 i K d z m ec60404_5613_1_532 (ec60404_5613_1_1796 z) (ec60404_5613_1_2366 i K d z m) (ec60404_5613_1_2590 i K d z m)) (ec60404_5613_1_1839 z))))

private theorem ec60404_5613_1_2686 :
    ∀ (i K d z m : Nat), @Eq Real (ec60404_5613_1_2097 i d z m) (ec60404_5613_1_149 i (ec60404_5613_1_2081 d z m)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_641 ec60404_5613_1_1129) Bool.false :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2422 i K d z m (ec60404_5613_1_2097 i d z m) (ec60404_5613_1_149 i (ec60404_5613_1_2081 d z m)) ec60404_5613_1_641 ec60404_5613_1_1129 (ec60404_5613_1_2413 i K d z m ec60404_5613_1_38 (ec60404_5613_1_2097 i d z m) ec60404_5613_1_272 (ec60404_5613_1_2626 i K d z m)) (ec60404_5613_1_2424 i K d z m (ec60404_5613_1_125 i) (ec60404_5613_1_2081 d z m) ec60404_5613_1_806 ec60404_5613_1_827 (ec60404_5613_1_2415 i K d z m ec60404_5613_1_420 (ec60404_5613_1_125 i) (ec60404_5613_1_2332 i K d z m) (ec60404_5613_1_2605 i K d z m)) (ec60404_5613_1_2415 i K d z m ec60404_5613_1_443 (ec60404_5613_1_2081 d z m) (ec60404_5613_1_2338 i K d z m) (ec60404_5613_1_2601 i K d z m)))

private theorem ec60404_5613_1_2696 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_641 ec60404_5613_1_1129) Bool.false :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2686 i K d z m ((ec60404_5613_1_2087 i d z m).2.2.2.2.2.2.2.2.2.2.1 (ec60404_5613_1_2498 i K d hi B z genericMarker m genericMarker_1))

private theorem ec60404_5613_1_2697 :
    ∀ (i K d z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2444 i K d z m) (Nat.add ec60404_5613_1_844 ec60404_5613_1_816) (Bool.or Bool.false Bool.false) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2449 i K d z m ec60404_5613_1_844 ec60404_5613_1_816 Bool.false Bool.false (ec60404_5613_1_2451 i K d z m (ec60404_5613_1_2130 i K d z m) (ec60404_5613_1_2131 i K d z m) ec60404_5613_1_623 ec60404_5613_1_510 (ec60404_5613_1_2445 i K d z m ec60404_5613_1_398 (ec60404_5613_1_2130 i K d z m) (ec60404_5613_1_2409 i K d z m) (ec60404_5613_1_2551 i K d z m)) (ec60404_5613_1_2610 i K d z m) (ec60404_5613_1_2378 i K d z m)) (ec60404_5613_1_2453 i K d z m ec60404_5613_1_771 Bool.false (nat_lit 1) (ec60404_5613_1_2451 i K d z m (ec60404_5613_1_2131 i K d z m) (ec60404_5613_1_2094 i K d z m) ec60404_5613_1_509 ec60404_5613_1_543 (ec60404_5613_1_2445 i K d z m ec60404_5613_1_5 (ec60404_5613_1_2131 i K d z m) (ec60404_5613_1_2127 z m) (ec60404_5613_1_2606 i K d z m)) (ec60404_5613_1_2446 i K d z m ec60404_5613_1_216 (ec60404_5613_1_2094 i K d z m) (ec60404_5613_1_2344 i K d z m) (ec60404_5613_1_2595 i K d z m)) (ec60404_5613_1_2546 i K d z m)))

private theorem ec60404_5613_1_2702 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.mul (Nat.succ (nat_lit 26214399)) ec60404_5613_1_1293) Bool.false :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2421 i K d z m ec60404_5613_1_1293 Bool.false (nat_lit 26214399) (ec60404_5613_1_2696 i K d hi B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_2711 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) ec60404_5613_1_1485 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1298 ec60404_5613_1_1485) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2419 i K d z m ec60404_5613_1_1298 ec60404_5613_1_1485 Bool.false Bool.true (ec60404_5613_1_2702 i K d hi B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_2730 :
    ∀ (i K d z m : Nat), @LT.lt Real Real.instLT (ec60404_5613_1_1820 z) (ec60404_5613_1_1801 z) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_812 ec60404_5613_1_1019) Bool.true :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2420 i K d z m (ec60404_5613_1_1820 z) (ec60404_5613_1_1801 z) ec60404_5613_1_812 ec60404_5613_1_1019 (ec60404_5613_1_2423 i K d z m (ec60404_5613_1_1802 z) ec60404_5613_1_785 (nat_lit 65536) (ec60404_5613_1_2413 i K d z m ec60404_5613_1_393 (ec60404_5613_1_1802 z) (ec60404_5613_1_2294 i K d z m) (ec60404_5613_1_2609 i K d z m))) (ec60404_5613_1_2424 i K d z m (ec60404_5613_1_1752 z) ec60404_5613_1_175 ec60404_5613_1_759 ec60404_5613_1_645 (ec60404_5613_1_2614 i K d z m) (ec60404_5613_1_2426 i K d z m (nat_lit 1048576) (ec60404_5613_1_2630 i K d z m)))

private theorem ec60404_5613_1_2731 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_812 ec60404_5613_1_1019) Bool.true :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2730 i K d z m (ec60404_5613_1_1815 z (ec60404_5613_1_1804 z (ec60404_5613_1_1930 i K d (ec60404_5613_1_1752 z) (ec60404_5613_1_1958 i K d) (ec60404_5613_1_2004 i K d B z genericMarker))))

private theorem ec60404_5613_1_2735 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.mul (Nat.succ (nat_lit 1389363124)) ec60404_5613_1_1270) Bool.true :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2421 i K d z m ec60404_5613_1_1270 Bool.true (nat_lit 1389363124) (ec60404_5613_1_2731 i K d B z genericMarker m)

private theorem ec60404_5613_1_2737 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) ec60404_5613_1_1365 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1283 ec60404_5613_1_1365) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2419 i K d z m ec60404_5613_1_1283 ec60404_5613_1_1365 Bool.true Bool.false (ec60404_5613_1_2735 i K d B z genericMarker m)

private theorem ec60404_5613_1_2742 :
    ∀ (i K d z m : Nat), @Eq Real (ec60404_5613_1_2075 d z m) (ec60404_5613_1_2074 d z m) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_692 ec60404_5613_1_1037) Bool.false :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2422 i K d z m (ec60404_5613_1_2075 d z m) (ec60404_5613_1_2074 d z m) ec60404_5613_1_692 ec60404_5613_1_1037 (ec60404_5613_1_2413 i K d z m ec60404_5613_1_132 (ec60404_5613_1_2075 d z m) (ec60404_5613_1_2155 i d z m) (ec60404_5613_1_2623 i K d z m)) (ec60404_5613_1_2424 i K d z m (ec60404_5613_1_1927 d z) (ec60404_5613_1_2028 m) ec60404_5613_1_703 ec60404_5613_1_714 (ec60404_5613_1_2415 i K d z m ec60404_5613_1_224 (ec60404_5613_1_1927 d z) (ec60404_5613_1_2223 i d z m) (ec60404_5613_1_2621 i K d z m)) (ec60404_5613_1_2415 i K d z m ec60404_5613_1_303 (ec60404_5613_1_2028 m) (ec60404_5613_1_2240 i d z m) (ec60404_5613_1_2619 i K d z m)))

private theorem ec60404_5613_1_2751 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_692 ec60404_5613_1_1037) Bool.false :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2742 i K d z m (ec60404_5613_1_2106 d z m (ec60404_5613_1_2044 d z m (ec60404_5613_1_1994 i K d B z genericMarker) (ec60404_5613_1_2460 i K d B z m genericMarker_1)))

private theorem ec60404_5613_1_2754 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1086 ec60404_5613_1_680) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2419 i K d z m ec60404_5613_1_1086 ec60404_5613_1_680 Bool.true Bool.true (ec60404_5613_1_2421 i K d z m ec60404_5613_1_1078 Bool.true (nat_lit 74) (ec60404_5613_1_2420 i K d z m (ec60404_5613_1_1955 i K d) (ec60404_5613_1_1752 z) ec60404_5613_1_738 ec60404_5613_1_759 (ec60404_5613_1_2413 i K d z m ec60404_5613_1_330 (ec60404_5613_1_1955 i K d) (ec60404_5613_1_2257 i d z m) (ec60404_5613_1_2615 i K d z m)) (ec60404_5613_1_2614 i K d z m) (ec60404_5613_1_2004 i K d B z genericMarker))) (ec60404_5613_1_2421 i K d z m ec60404_5613_1_644 Bool.true (nat_lit 1679636954632967484429090797649919) (ec60404_5613_1_2420 i K d z m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_127 (nat_lit 0) ec60404_5613_1_629 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec60404_5613_1_2410 i K d z m)) (ec60404_5613_1_2630 i K d z m) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec60404_5613_1_2758 :
    ∀ (i K d z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1132 ec60404_5613_1_1150) (Bool.or Bool.false Bool.false) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2419 i K d z m ec60404_5613_1_1132 ec60404_5613_1_1150 Bool.false Bool.false (ec60404_5613_1_2421 i K d z m ec60404_5613_1_1112 Bool.false (nat_lit 24) (ec60404_5613_1_2416 i K d z m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_5613_1_421 d)) (ec60404_5613_1_1955 i K d) ec60404_5613_1_846 ec60404_5613_1_735 (ec60404_5613_1_2423 i K d z m (ec60404_5613_1_421 d) ec60404_5613_1_839 (nat_lit 1048576) (ec60404_5613_1_2413 i K d z m ec60404_5613_1_478 (ec60404_5613_1_421 d) (ec60404_5613_1_2350 i K d z m) (ec60404_5613_1_2599 i K d z m))) (ec60404_5613_1_2618 i K d z m) (ec60404_5613_1_1956 i K d (ec60404_5613_1_421 d) (ec60404_5613_1_1952 i K d (ec60404_5613_1_433 d) (ec60404_5613_1_462 K) (ec60404_5613_1_1959 i K d))).1)) (ec60404_5613_1_2421 i K d z m ec60404_5613_1_1137 Bool.false (nat_lit 24) (ec60404_5613_1_2416 i K d z m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_5613_1_449 K)) (ec60404_5613_1_1955 i K d) ec60404_5613_1_871 ec60404_5613_1_735 (ec60404_5613_1_2423 i K d z m (ec60404_5613_1_449 K) ec60404_5613_1_856 (nat_lit 1048576) (ec60404_5613_1_2413 i K d z m ec60404_5613_1_519 (ec60404_5613_1_449 K) (ec60404_5613_1_2362 i K d z m) (ec60404_5613_1_2592 i K d z m))) (ec60404_5613_1_2618 i K d z m) (ec60404_5613_1_1956 i K d (ec60404_5613_1_449 K) (ec60404_5613_1_1948 i K d (ec60404_5613_1_433 d) (ec60404_5613_1_462 K) (ec60404_5613_1_1959 i K d))).1))

private theorem ec60404_5613_1_2759 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.mul (Nat.succ (nat_lit 26214399)) ec60404_5613_1_1239) Bool.false :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2421 i K d z m ec60404_5613_1_1239 Bool.false (nat_lit 26214399) (ec60404_5613_1_2751 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_2763 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) ec60404_5613_1_1398 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1274 ec60404_5613_1_1398) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2419 i K d z m ec60404_5613_1_1274 ec60404_5613_1_1398 Bool.true Bool.true (ec60404_5613_1_2754 i K d B z genericMarker m)

private theorem ec60404_5613_1_2765 :
    ∀ (i K d z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) ec60404_5613_1_1561 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1430 ec60404_5613_1_1561) (Bool.or Bool.false Bool.true) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2419 i K d z m ec60404_5613_1_1430 ec60404_5613_1_1561 Bool.false Bool.true (ec60404_5613_1_2758 i K d z m)

private theorem ec60404_5613_1_2817 :
    ∀ (i K d z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_995 ec60404_5613_1_1179) (Bool.or Bool.true Bool.false) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2668 i K d z m (ec60404_5613_1_2421 i K d z m ec60404_5613_1_1169 Bool.false (nat_lit 26214399) (ec60404_5613_1_2417 i K d z m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec60404_5613_1_1752 z)) (ec60404_5613_1_1782 z) ec60404_5613_1_759 ec60404_5613_1_901 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec60404_5613_1_2410 i K d z m) (ec60404_5613_1_1752 z) ec60404_5613_1_759 (ec60404_5613_1_2614 i K d z m)) (ec60404_5613_1_2415 i K d z m ec60404_5613_1_593 (ec60404_5613_1_1782 z) (ec60404_5613_1_2394 i K d z m) (ec60404_5613_1_2539 i K d z m)) (ec60404_5613_1_1768 z).1))

private theorem ec60404_5613_1_2818 :
    ∀ (i K d z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1087 ec60404_5613_1_1110) (Bool.or Bool.false Bool.false) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2419 i K d z m ec60404_5613_1_1087 ec60404_5613_1_1110 Bool.false Bool.false (ec60404_5613_1_2421 i K d z m ec60404_5613_1_1076 Bool.false (nat_lit 26214399) (ec60404_5613_1_2422 i K d z m (ec60404_5613_1_2081 d z m) (ec60404_5613_1_2075 d z m) ec60404_5613_1_828 ec60404_5613_1_683 (ec60404_5613_1_2413 i K d z m ec60404_5613_1_443 (ec60404_5613_1_2081 d z m) (ec60404_5613_1_2338 i K d z m) (ec60404_5613_1_2601 i K d z m)) (ec60404_5613_1_2415 i K d z m ec60404_5613_1_132 (ec60404_5613_1_2075 d z m) (ec60404_5613_1_2155 i d z m) (ec60404_5613_1_2623 i K d z m)) (ec60404_5613_1_2463 d z m))) (ec60404_5613_1_2421 i K d z m ec60404_5613_1_1097 Bool.false (nat_lit 24) (ec60404_5613_1_2416 i K d z m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec60404_5613_1_125 i)) (ec60404_5613_1_1955 i K d) ec60404_5613_1_819 ec60404_5613_1_735 (ec60404_5613_1_2423 i K d z m (ec60404_5613_1_125 i) ec60404_5613_1_814 (nat_lit 1048576) (ec60404_5613_1_2413 i K d z m ec60404_5613_1_420 (ec60404_5613_1_125 i) (ec60404_5613_1_2332 i K d z m) (ec60404_5613_1_2605 i K d z m))) (ec60404_5613_1_2618 i K d z m) (ec60404_5613_1_1956 i K d (ec60404_5613_1_125 i) (ec60404_5613_1_1952 i K d (ec60404_5613_1_181 i) (ec60404_5613_1_671 K d) (ec60404_5613_1_1439 i K d))).1))

private theorem ec60404_5613_1_2853 :
    ∀ (i K d z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2444 i K d z m) (Nat.add ec60404_5613_1_830 ec60404_5613_1_1149) (Bool.or Bool.false Bool.false) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2449 i K d z m ec60404_5613_1_830 ec60404_5613_1_1149 Bool.false Bool.false (ec60404_5613_1_2451 i K d z m (ec60404_5613_1_2177 i K d z m) (ec60404_5613_1_2175 i K d z m) ec60404_5613_1_534 ec60404_5613_1_563 (ec60404_5613_1_2445 i K d z m ec60404_5613_1_129 (ec60404_5613_1_2177 i K d z m) (ec60404_5613_1_2244 i K d z m) (ec60404_5613_1_2600 i K d z m)) (ec60404_5613_1_2446 i K d z m ec60404_5613_1_291 (ec60404_5613_1_2175 i K d z m) (ec60404_5613_1_2354 i K d z m) (ec60404_5613_1_2593 i K d z m)) (ec60404_5613_1_2180 i K d z m)) (ec60404_5613_1_2697 i K d z m)

private theorem ec60404_5613_1_2876 :
    ∀ (i K d z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1256 ec60404_5613_1_1400) (Bool.or Bool.false Bool.false) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2419 i K d z m ec60404_5613_1_1256 ec60404_5613_1_1400 Bool.false Bool.false (ec60404_5613_1_2421 i K d z m ec60404_5613_1_1244 Bool.false (nat_lit 26214399) (ec60404_5613_1_2417 i K d z m (ec60404_5613_1_2048 z m) (ec60404_5613_1_2052 z m) ec60404_5613_1_905 ec60404_5613_1_880 (ec60404_5613_1_2413 i K d z m ec60404_5613_1_602 (ec60404_5613_1_2048 z m) (ec60404_5613_1_2397 i K d z m) (ec60404_5613_1_2411 i K d z m)) (ec60404_5613_1_2415 i K d z m ec60404_5613_1_549 (ec60404_5613_1_2052 z m) (ec60404_5613_1_2370 i K d z m) (ec60404_5613_1_2585 i K d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec60404_5613_1_2025 z m) (ec60404_5613_1_2014 z m) (ec60404_5613_1_2406 z m)))) (ec60404_5613_1_2818 i K d z m)

private theorem ec60404_5613_1_2878 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1341 ec60404_5613_1_1051) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2419 i K d z m ec60404_5613_1_1341 ec60404_5613_1_1051 Bool.false Bool.true (ec60404_5613_1_2421 i K d z m ec60404_5613_1_1335 Bool.false (nat_lit 26214399) (ec60404_5613_1_2422 i K d z m (ec60404_5613_1_2135 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2097 i d z m) (ec60404_5613_1_449 K)) ec60404_5613_1_887 ec60404_5613_1_1080 (ec60404_5613_1_2413 i K d z m ec60404_5613_1_562 (ec60404_5613_1_2135 i K d z m) (ec60404_5613_1_2381 i K d z m) (ec60404_5613_1_2583 i K d z m)) (ec60404_5613_1_2424 i K d z m (ec60404_5613_1_2097 i d z m) (ec60404_5613_1_449 K) ec60404_5613_1_638 ec60404_5613_1_853 (ec60404_5613_1_2415 i K d z m ec60404_5613_1_38 (ec60404_5613_1_2097 i d z m) ec60404_5613_1_272 (ec60404_5613_1_2626 i K d z m)) (ec60404_5613_1_2415 i K d z m ec60404_5613_1_519 (ec60404_5613_1_449 K) (ec60404_5613_1_2362 i K d z m) (ec60404_5613_1_2592 i K d z m))) ((ec60404_5613_1_2124 i K d z m).2.2.2.2.2.2.2.2.2.2.1 ((ec60404_5613_1_2124 i K d z m).1 (ec60404_5613_1_2498 i K d hi B z genericMarker m genericMarker_1) (ec60404_5613_1_1918 K hk))))) (ec60404_5613_1_2421 i K d z m ec60404_5613_1_1031 Bool.true (nat_lit 91053301759999) (ec60404_5613_1_2420 i K d z m ec60404_5613_1_180 (ec60404_5613_1_1802 z) ec60404_5613_1_639 ec60404_5613_1_794 (ec60404_5613_1_2423 i K d z m ec60404_5613_1_127 ec60404_5613_1_632 (nat_lit 18446744073709551616) (ec60404_5613_1_2413 i K d z m (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6718547818531869943907995018854700)) (ec60404_5613_1_2629 i K d z m))) (ec60404_5613_1_2415 i K d z m ec60404_5613_1_393 (ec60404_5613_1_1802 z) (ec60404_5613_1_2294 i K d z m) (ec60404_5613_1_2609 i K d z m)) (ec60404_5613_1_1824 z (ec60404_5613_1_1869 z (ec60404_5613_1_1822 z (ec60404_5613_1_1930 i K d (ec60404_5613_1_1802 z) (ec60404_5613_1_1958 i K d) (ec60404_5613_1_1933 i K d (nat_lit 1) (ec60404_5613_1_1802 z) (ec60404_5613_1_2008 i K d B z genericMarker)))) (ec60404_5613_1_1905 z (ec60404_5613_1_1906 z (ec60404_5613_1_1867 z (ec60404_5613_1_1866 z (ec60404_5613_1_1904 z (ec60404_5613_1_237 (ec60404_5613_1_1955 i K d) (ec60404_5613_1_1823 z) (ec60404_5613_1_195 (ec60404_5613_1_1155 i K d) ec60404_5613_1_755 ec60404_5613_1_169 (ec60404_5613_1_1955 i K d) ec60404_5613_1_271 ec60404_5613_1_355 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec60404_5613_1_1935 i K d) ec60404_5613_1_127 ec60404_5613_1_236 (nat_lit 2097152) (ec60404_5613_1_1960 i K d (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec60404_5613_1_1954 i K d))) (ec60404_5613_1_1941 i K d ec60404_5613_1_85 (ec60404_5613_1_1955 i K d) ec60404_5613_1_583 (ec60404_5613_1_1950 i K d)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec60404_5613_1_1935 i K d) ec60404_5613_1_515 ec60404_5613_1_521 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec60404_5613_1_1935 i K d) ec60404_5613_1_474 Bool.false (nat_lit 1048575) (ec60404_5613_1_1957 i K d ec60404_5613_1_176 ec60404_5613_1_426 ec60404_5613_1_270 ec60404_5613_1_277 (ec60404_5613_1_1937 i K d ec60404_5613_1_127 ec60404_5613_1_231 (nat_lit 2) (ec60404_5613_1_1941 i K d (nat_lit 1) ec60404_5613_1_127 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) (ec60404_5613_1_1954 i K d))) (ec60404_5613_1_1960 i K d ec60404_5613_1_31 ec60404_5613_1_426 ec60404_5613_1_292 (ec60404_5613_1_1938 i K d)) ec60404_5613_1_809)) (ec60404_5613_1_1957 i K d ec60404_5613_1_434 (ec60404_5613_1_1955 i K d) ec60404_5613_1_356 ec60404_5613_1_347 (ec60404_5613_1_1937 i K d ec60404_5613_1_426 ec60404_5613_1_304 (nat_lit 1048576) (ec60404_5613_1_1941 i K d ec60404_5613_1_31 ec60404_5613_1_426 ec60404_5613_1_292 (ec60404_5613_1_1938 i K d))) (ec60404_5613_1_1960 i K d ec60404_5613_1_85 (ec60404_5613_1_1955 i K d) ec60404_5613_1_583 (ec60404_5613_1_1950 i K d)) (ec60404_5613_1_1956 i K d ec60404_5613_1_426 (ec60404_5613_1_1948 i K d ec60404_5613_1_179 ec60404_5613_1_446 (ec60404_5613_1_1438 i K d))).1))) (ec60404_5613_1_1933 i K d (nat_lit 0) (ec60404_5613_1_1823 z) (ec60404_5613_1_1765 i K d (nat_lit 0) (ec60404_5613_1_1802 z) (ec60404_5613_1_2008 i K d B z genericMarker)))))) (ec60404_5613_1_1903 z))))))))

private theorem ec60404_5613_1_2901 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1283 ec60404_5613_1_1365) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2737 i K d B z genericMarker m (ec60404_5613_1_2421 i K d z m ec60404_5613_1_1360 Bool.false (nat_lit 26214399) (ec60404_5613_1_2417 i K d z m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_1782 z) (ec60404_5613_1_2028 m)) (ec60404_5613_1_2048 z m) ec60404_5613_1_1156 ec60404_5613_1_908 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_5613_1_2410 i K d z m) (ec60404_5613_1_1782 z) (ec60404_5613_1_2028 m) ec60404_5613_1_898 ec60404_5613_1_716 (ec60404_5613_1_2413 i K d z m ec60404_5613_1_593 (ec60404_5613_1_1782 z) (ec60404_5613_1_2394 i K d z m) (ec60404_5613_1_2539 i K d z m)) (ec60404_5613_1_2413 i K d z m ec60404_5613_1_303 (ec60404_5613_1_2028 m) (ec60404_5613_1_2240 i d z m) (ec60404_5613_1_2619 i K d z m))) (ec60404_5613_1_2415 i K d z m ec60404_5613_1_602 (ec60404_5613_1_2048 z m) (ec60404_5613_1_2397 i K d z m) (ec60404_5613_1_2411 i K d z m)) ((ec60404_5613_1_2065 z m).2.2.2.2.2.2.2.2.2.2.1 (ec60404_5613_1_2486 i K d B z genericMarker m genericMarker_1))))

private theorem ec60404_5613_1_3007 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1323 ec60404_5613_1_1254) (Bool.or Bool.false Bool.false) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2419 i K d z m ec60404_5613_1_1323 ec60404_5613_1_1254 Bool.false Bool.false (ec60404_5613_1_2421 i K d z m ec60404_5613_1_1315 Bool.false (nat_lit 26214399) (ec60404_5613_1_2422 i K d z m (ec60404_5613_1_1927 d z) (ec60404_5613_1_1928 d z) ec60404_5613_1_705 ec60404_5613_1_1163 (ec60404_5613_1_2413 i K d z m ec60404_5613_1_224 (ec60404_5613_1_1927 d z) (ec60404_5613_1_2223 i d z m) (ec60404_5613_1_2621 i K d z m)) (ec60404_5613_1_2424 i K d z m (ec60404_5613_1_421 d) (ec60404_5613_1_1813 z) ec60404_5613_1_835 ec60404_5613_1_848 (ec60404_5613_1_2415 i K d z m ec60404_5613_1_478 (ec60404_5613_1_421 d) (ec60404_5613_1_2350 i K d z m) (ec60404_5613_1_2599 i K d z m)) (ec60404_5613_1_2415 i K d z m ec60404_5613_1_504 (ec60404_5613_1_1813 z) (ec60404_5613_1_2356 i K d z m) (ec60404_5613_1_2594 i K d z m))) (ec60404_5613_1_1913 d z (ec60404_5613_1_1994 i K d B z genericMarker)))) (ec60404_5613_1_2759 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3008 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) ec60404_5613_1_1600 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1528 ec60404_5613_1_1600) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2419 i K d z m ec60404_5613_1_1528 ec60404_5613_1_1600 Bool.false Bool.true (ec60404_5613_1_3007 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3069 :
    ∀ (i K d z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1454 ec60404_5613_1_1567) (Bool.or Bool.false Bool.false) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2670 i K d z m (ec60404_5613_1_2876 i K d z m)

private theorem ec60404_5613_1_3074 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1274 ec60404_5613_1_1398) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2763 i K d B z genericMarker m (ec60404_5613_1_2817 i K d z m)

private theorem ec60404_5613_1_3079 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) ec60404_5613_1_1633 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1569 ec60404_5613_1_1633) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2419 i K d z m ec60404_5613_1_1569 ec60404_5613_1_1633 Bool.true Bool.false (ec60404_5613_1_3074 i K d B z genericMarker m)

private theorem ec60404_5613_1_3087 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1298 ec60404_5613_1_1485) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2711 i K d hi B z genericMarker m genericMarker_1 (ec60404_5613_1_2878 i K d hi hk B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3111 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1430 ec60404_5613_1_1561) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2765 i K d z m (ec60404_5613_1_2901 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3112 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) ec60404_5613_1_1647 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1629 ec60404_5613_1_1647) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2419 i K d z m ec60404_5613_1_1629 ec60404_5613_1_1647 Bool.true Bool.true (ec60404_5613_1_3111 i K d B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3335 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1528 ec60404_5613_1_1600) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3008 i K d B z genericMarker m genericMarker_1 (ec60404_5613_1_3087 i K d hi hk B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3357 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1569 ec60404_5613_1_1633) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_3079 i K d B z genericMarker m (ec60404_5613_1_3069 i K d z m)

private theorem ec60404_5613_1_3360 :
    ∀ (i K d : Nat) (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) ec60404_5613_1_1681 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1666 ec60404_5613_1_1681) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) ↦ ec60404_5613_1_2419 i K d z m ec60404_5613_1_1666 ec60404_5613_1_1681 Bool.true Bool.true (ec60404_5613_1_3357 i K d B z genericMarker m)

private theorem ec60404_5613_1_3448 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1629 ec60404_5613_1_1647) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3112 i K d B z genericMarker m genericMarker_1 (ec60404_5613_1_3335 i K d hi hk B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3533 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2410 i K d z m) (Nat.add ec60404_5613_1_1666 ec60404_5613_1_1681) (Bool.or Bool.true Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3360 i K d B z genericMarker m (ec60404_5613_1_3448 i K d hi hk B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3539 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @LT.lt Real Real.instLT (ec60404_5613_1_2147 i K d z m) (ec60404_5613_1_2052 z m) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 6718547818531869943907995018854700) ec60404_5613_1_622 (ec60404_5613_1_2408 i K d z m) (Nat.add ec60404_5613_1_1666 ec60404_5613_1_1681) (ec60404_5613_1_2147 i K d z m) (ec60404_5613_1_2052 z m) (Nat.add ec60404_5613_1_889 ec60404_5613_1_681) (ec60404_5613_1_624 ec60404_5613_1_549) (ec60404_5613_1_2424 i K d z m (ec60404_5613_1_2135 i K d z m) ec60404_5613_1_481 ec60404_5613_1_889 ec60404_5613_1_681 (ec60404_5613_1_2415 i K d z m ec60404_5613_1_562 (ec60404_5613_1_2135 i K d z m) (ec60404_5613_1_2381 i K d z m) (ec60404_5613_1_2583 i K d z m)) (ec60404_5613_1_2418 i K d z m ec60404_5613_1_445 ec60404_5613_1_675 (nat_lit 1) (ec60404_5613_1_2415 i K d z m ec60404_5613_1_77 ec60404_5613_1_445 (ec60404_5613_1_2138 i d z m) (ec60404_5613_1_2624 i K d z m)))) (ec60404_5613_1_2413 i K d z m ec60404_5613_1_549 (ec60404_5613_1_2052 z m) (ec60404_5613_1_2370 i K d z m) (ec60404_5613_1_2585 i K d z m)) (nat_lit 26214399) (@Eq.refl Bool Bool.true) (ec60404_5613_1_3533 i K d hi hk B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3540 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_5613_1_2025 z m) (ec60404_5613_1_2128 i K d z m) → False :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec60404_5613_1_2025 z m) (ec60404_5613_1_2128 i K d z m)) (ec60404_5613_1_2052 z m) (ec60404_5613_1_2147 i K d z m) (ec60404_5613_1_115 (ec60404_5613_1_2025 z m) (ec60404_5613_1_2116 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_2014 z m) (ec60404_5613_1_2025 z m) (ec60404_5613_1_2486 i K d B z genericMarker m genericMarker_1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_5613_1_2025 z m) (ec60404_5613_1_2014 z m) (ec60404_5613_1_2406 z m)))) (ec60404_5613_1_3539 i K d hi hk B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3541 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → @LT.lt Real Real.instLT (ec60404_5613_1_2128 i K d z m) (ec60404_5613_1_2025 z m) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec60404_5613_1_2025 z m) (ec60404_5613_1_2128 i K d z m) (ec60404_5613_1_3540 i K d hi hk B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3542 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2444 i K d z m) (Nat.add ec60404_5613_1_618 ec60404_5613_1_524) Bool.true :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2454 i K d z m (ec60404_5613_1_2128 i K d z m) (ec60404_5613_1_2025 z m) ec60404_5613_1_618 ec60404_5613_1_524 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec60404_5613_1_2444 i K d z m) (ec60404_5613_1_2116 i K d z m) ec60404_5613_1_606 (nat_lit 2) (ec60404_5613_1_2445 i K d z m ec60404_5613_1_374 (ec60404_5613_1_2116 i K d z m) (ec60404_5613_1_2395 i K d z m) (ec60404_5613_1_2584 i K d z m))) (ec60404_5613_1_2446 i K d z m ec60404_5613_1_65 (ec60404_5613_1_2025 z m) (ec60404_5613_1_2219 i K d z m) (ec60404_5613_1_2604 i K d z m)) (ec60404_5613_1_3541 i K d hi hk B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3543 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2444 i K d z m) ec60404_5613_1_860 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2444 i K d z m) (Nat.add ec60404_5613_1_861 ec60404_5613_1_860) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2449 i K d z m ec60404_5613_1_861 ec60404_5613_1_860 Bool.true Bool.false (ec60404_5613_1_3542 i K d hi hk B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3545 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2444 i K d z m) (Nat.add ec60404_5613_1_861 ec60404_5613_1_860) (Bool.or Bool.true Bool.false) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_3543 i K d hi hk B z genericMarker m genericMarker_1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_2444 i K d z m) (ec60404_5613_1_2107 K d z m) (ec60404_5613_1_2131 i K d z m) ec60404_5613_1_627 ec60404_5613_1_510 (ec60404_5613_1_2445 i K d z m ec60404_5613_1_419 (ec60404_5613_1_2107 K d z m) (ec60404_5613_1_2429 i K d z m) (ec60404_5613_1_2447 i K d z m)) (ec60404_5613_1_2610 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec60404_5613_1_2107 K d z m) ec60404_5613_1_127 (ec60404_5613_1_54 i) (ec60404_5613_1_2107 K d z m) (ec60404_5613_1_2131 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_5613_1_2123 K d z m ec60404_5613_1_127) (ec60404_5613_1_2107 K d z m) (ec60404_5613_1_2132 K d z m) (ec60404_5613_1_2119 K d z m ec60404_5613_1_127 (ec60404_5613_1_2132 K d z m) ec60404_5613_1_127 (ec60404_5613_1_2132 K d z m) (ec60404_5613_1_2374 K d z m) ec60404_5613_1_131 (ec60404_5613_1_2141 K d z m)) (ec60404_5613_1_2374 K d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_5613_1_2123 K d z m (ec60404_5613_1_54 i)) (ec60404_5613_1_2131 i K d z m) (ec60404_5613_1_2143 i K d z m) (ec60404_5613_1_2119 K d z m (ec60404_5613_1_54 i) (ec60404_5613_1_2132 K d z m) (ec60404_5613_1_389 i) (ec60404_5613_1_2143 i K d z m) (ec60404_5613_1_2374 K d z m) (ec60404_5613_1_97 i) (ec60404_5613_1_72 i (ec60404_5613_1_2132 K d z m) ec60404_5613_1_127 (ec60404_5613_1_2132 K d z m) (ec60404_5613_1_2141 K d z m))) (ec60404_5613_1_2484 i K d z m)) ((ec60404_5613_1_2134 K d z m).1 (ec60404_5613_1_1910 K hk) (ec60404_5613_1_2166 d z m (ec60404_5613_1_2495 i K d B z genericMarker m genericMarker_1) (ec60404_5613_1_2218 d z m))) (ec60404_5613_1_1917 i hi)))

private theorem ec60404_5613_1_3548 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2444 i K d z m) (Nat.add ec60404_5613_1_1101 ec60404_5613_1_1188) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2449 i K d z m ec60404_5613_1_1101 ec60404_5613_1_1188 Bool.false Bool.true (ec60404_5613_1_2451 i K d z m (ec60404_5613_1_2175 i K d z m) (ec60404_5613_1_2196 i K d z m) ec60404_5613_1_572 ec60404_5613_1_921 (ec60404_5613_1_2445 i K d z m ec60404_5613_1_291 (ec60404_5613_1_2175 i K d z m) (ec60404_5613_1_2354 i K d z m) (ec60404_5613_1_2593 i K d z m)) (ec60404_5613_1_2450 i K d z m (ec60404_5613_1_2130 i K d z m) (ec60404_5613_1_2107 K d z m) ec60404_5613_1_619 ec60404_5613_1_631 (ec60404_5613_1_2446 i K d z m ec60404_5613_1_398 (ec60404_5613_1_2130 i K d z m) (ec60404_5613_1_2409 i K d z m) (ec60404_5613_1_2551 i K d z m)) (ec60404_5613_1_2446 i K d z m ec60404_5613_1_419 (ec60404_5613_1_2107 K d z m) (ec60404_5613_1_2429 i K d z m) (ec60404_5613_1_2447 i K d z m))) (ec60404_5613_1_2509 i K d z m)) (ec60404_5613_1_3545 i K d hi hk B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3554 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2444 i K d z m) (Nat.add ec60404_5613_1_1245 ec60404_5613_1_1431) (Bool.or Bool.false Bool.true) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ ec60404_5613_1_2449 i K d z m ec60404_5613_1_1245 ec60404_5613_1_1431 Bool.false Bool.true (ec60404_5613_1_2449 i K d z m ec60404_5613_1_1068 ec60404_5613_1_626 Bool.false Bool.false (ec60404_5613_1_2453 i K d z m ec60404_5613_1_1053 Bool.false (nat_lit 1) (ec60404_5613_1_2451 i K d z m (ec60404_5613_1_2094 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec60404_5613_1_2099 i d z m) (ec60404_5613_1_2116 i K d z m)) ec60404_5613_1_550 ec60404_5613_1_892 (ec60404_5613_1_2445 i K d z m ec60404_5613_1_216 (ec60404_5613_1_2094 i K d z m) (ec60404_5613_1_2344 i K d z m) (ec60404_5613_1_2595 i K d z m)) (ec60404_5613_1_2450 i K d z m (ec60404_5613_1_2099 i d z m) (ec60404_5613_1_2116 i K d z m) ec60404_5613_1_588 ec60404_5613_1_615 (ec60404_5613_1_2446 i K d z m ec60404_5613_1_331 (ec60404_5613_1_2099 i d z m) (ec60404_5613_1_2384 i K d z m) (ec60404_5613_1_2589 i K d z m)) (ec60404_5613_1_2446 i K d z m ec60404_5613_1_374 (ec60404_5613_1_2116 i K d z m) (ec60404_5613_1_2395 i K d z m) (ec60404_5613_1_2584 i K d z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.gapR (ec60404_5613_1_2085 i d z m) ec60404_5613_1_171 (ec60404_5613_1_52 K) (ec60404_5613_1_2099 i d z m) (ec60404_5613_1_2094 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec60404_5613_1_2099 i d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec60404_5613_1_2092 i d z m (ec60404_5613_1_52 K)) (ec60404_5613_1_2094 i K d z m) (ec60404_5613_1_2095 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec60404_5613_1_2085 i d z m) (ec60404_5613_1_52 K) (ec60404_5613_1_2069 i d z m) (ec60404_5613_1_392 K) (ec60404_5613_1_2095 i K d z m) (ec60404_5613_1_2404 i d z m) (ec60404_5613_1_98 K) (ec60404_5613_1_61 i (ec60404_5613_1_2034 d z m) (ec60404_5613_1_392 K) (ec60404_5613_1_2068 K d z m) (ec60404_5613_1_57 K (ec60404_5613_1_2034 d z m) ec60404_5613_1_127 (ec60404_5613_1_2034 d z m) (ec60404_5613_1_2056 d z m)))) (ec60404_5613_1_1926 i K (ec60404_5613_1_2059 d z m) (ec60404_5613_1_1921 i K) (ec60404_5613_1_2034 d z m) (ec60404_5613_1_2095 i K d z m) (ec60404_5613_1_1909 i K) (ec60404_5613_1_2352 d z m) (ec60404_5613_1_1912 i K (ec60404_5613_1_2034 d z m) (ec60404_5613_1_2068 K d z m) (ec60404_5613_1_293 K (ec60404_5613_1_2034 d z m) (ec60404_5613_1_2034 d z m) (ec60404_5613_1_2060 d z m)))))))) (ec60404_5613_1_2453 i K d z m ec60404_5613_1_614 Bool.false (nat_lit 1) (ec60404_5613_1_2451 i K d z m (ec60404_5613_1_2099 i d z m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_585 (nat_lit 0) (ec60404_5613_1_2445 i K d z m ec60404_5613_1_331 (ec60404_5613_1_2099 i d z m) (ec60404_5613_1_2384 i K d z m) (ec60404_5613_1_2589 i K d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_5613_1_2444 i K d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear (ec60404_5613_1_2099 i d z m) (ec60404_5613_1_2085 i d z m) Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec60404_5613_1_2085 i d z m) ec60404_5613_1_171 Bool.false (nat_lit 0) (nat_lit 1) ec60404_5613_1_113))))) (ec60404_5613_1_3548 i K d hi hk B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3567 :
    ∀ (z m : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec60404_5613_1_2024 z m))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec60404_5613_1_2024 z m))) (ec60404_5613_1_2024 z m)) :=
  fun (z m : Nat) ↦ ec60404_5613_1_2038 z m

private theorem ec60404_5613_1_3569 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m) ec60404_5613_1_5 (ec60404_5613_1_2127 z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2611 i K d z m

private theorem ec60404_5613_1_3570 :
    ∀ (i K d z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2444 i K d z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2444 i K d z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2444 i K d z m) (Nat.add k l) (Bool.or s t) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2449 i K d z m

private theorem ec60404_5613_1_3571 :
    ∀ (i K d z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_436 d_1) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2446 i K d z m

private theorem ec60404_5613_1_3574 :
    ∀ (i K d z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_436 d_1) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2445 i K d z m

private theorem ec60404_5613_1_3575 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → Not (ec60404_5613_1_16 (ec60404_5613_1_2171 i K d z m) (ec60404_5613_1_2036 z m)) → False :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) (h : Not (ec60404_5613_1_16 (ec60404_5613_1_2171 i K d z m) (ec60404_5613_1_2036 z m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 56) ec60404_5613_1_436 (ec60404_5613_1_2443 i K d z m) (Nat.add ec60404_5613_1_1489 ec60404_5613_1_1579) (ec60404_5613_1_3570 i K d z m ec60404_5613_1_1489 ec60404_5613_1_1579 Bool.true Bool.true (ec60404_5613_1_3570 i K d z m ec60404_5613_1_1056 ec60404_5613_1_1348 Bool.true Bool.false (ec60404_5613_1_3570 i K d z m ec60404_5613_1_723 ec60404_5613_1_717 Bool.true Bool.false (ec60404_5613_1_2454 i K d z m (ec60404_5613_1_3565 z m) (ec60404_5613_1_3572 i K d z m) ec60404_5613_1_468 ec60404_5613_1_533 (ec60404_5613_1_3574 i K d z m (nat_lit 1) (ec60404_5613_1_3565 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56)) (ec60404_5613_1_3569 i K d z m)) (ec60404_5613_1_3571 i K d z m ec60404_5613_1_129 (ec60404_5613_1_3572 i K d z m) (ec60404_5613_1_2244 i K d z m) (ec60404_5613_1_2600 i K d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec60404_5613_1_3566 z m) (ec60404_5613_1_3573 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec60404_5613_1_3573 i K d z m) (ec60404_5613_1_3566 z m) h) (ec60404_5613_1_3567 z m).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_5613_1_2444 i K d z m) (ec60404_5613_1_3568 z m) (ec60404_5613_1_3565 z m) ec60404_5613_1_518 ec60404_5613_1_469 (ec60404_5613_1_3574 i K d z m ec60404_5613_1_65 (ec60404_5613_1_3568 z m) (ec60404_5613_1_2219 i K d z m) (ec60404_5613_1_2604 i K d z m)) (ec60404_5613_1_3571 i K d z m (nat_lit 1) (ec60404_5613_1_3565 z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56)) (ec60404_5613_1_3569 i K d z m)) (ec60404_5613_1_3567 z m).2)) (ec60404_5613_1_2853 i K d z m)) (ec60404_5613_1_3554 i K d hi hk B z genericMarker m genericMarker_1)) (@Eq.refl Bool Bool.true)

private theorem ec60404_5613_1_3576 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → ec60404_5613_1_16 (ec60404_5613_1_2171 i K d z m) (ec60404_5613_1_2036 z m) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ @Classical.byContradiction (ec60404_5613_1_16 (ec60404_5613_1_2171 i K d z m) (ec60404_5613_1_2036 z m)) (ec60404_5613_1_3575 i K d hi hk B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3577 :
    ∀ (i K d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → ec60404_5613_1_16 (ec60404_5613_1_2146 i K d z m) (Real.exp (ec60404_5613_1_222 (ec60404_5613_1_1963 z m) (ec60404_5613_1_1962 z m))) :=
  fun (i K d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) ↦ @id (ec60404_5613_1_16 (ec60404_5613_1_2146 i K d z m) (Real.exp (ec60404_5613_1_222 (ec60404_5613_1_1963 z m) (ec60404_5613_1_1962 z m)))) (ec60404_5613_1_3576 i K d hi hk B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3579 :
    ∀ (d z m : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec60404_5613_1_401 d) (ec60404_5613_1_2019 z m)) :=
  fun (d z m : Nat) ↦ ec60404_5613_1_2400 d z m

private theorem ec60404_5613_1_3581 :
    ∀ (i K d z m : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2313 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2313 i K d z m) y l → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2313 i K d z m) (Nat.add k l) Bool.false :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2329 i K d z m

private theorem ec60404_5613_1_3585 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2302 i K d z m) ec60404_5613_1_15 (ec60404_5613_1_2193 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2500 i K d z m

private theorem ec60404_5613_1_3586 :
    ∀ (i K d z m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2313 i K d z m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2313 i K d z m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec60404_5613_1_2313 i K d z m) (Nat.add k l) (Bool.or s t) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2318 i K d z m

private theorem ec60404_5613_1_3588 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2302 i K d z m) ec60404_5613_1_63 (ec60404_5613_1_2249 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2442 i K d z m

private theorem ec60404_5613_1_3590 :
    ∀ (i K d z m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2302 i K d z m) ec60404_5613_1_150 (ec60404_5613_1_2302 i K d z m) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2315 i K d z m

private theorem ec60404_5613_1_3591 :
    ∀ (i K d z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2302 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2302 i K d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec60404_5613_1_150 d_1) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2311 i K d z m

private theorem ec60404_5613_1_3593 :
    ∀ (i K d z m d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2302 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2302 i K d z m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec60404_5613_1_150 d_1) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2312 i K d z m

private theorem ec60404_5613_1_3597 :
    ∀ (i K d z m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec60404_5613_1_2313 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (i K d z m : Nat) ↦ ec60404_5613_1_2320 i K d z m

private theorem ec60404_5613_1_3598 :
    ∀ (i K D d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → (∀ (T tiny : Real), ec60404_5613_1_199 T → ec60404_5613_1_16 T (Real.exp (ec60404_5613_1_222 (ec60404_5613_1_41 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_5613_1_4 z m))) (ec60404_5613_1_41 (ec60404_5613_1_29 (ec60404_5613_1_4 z m))))) → ec60404_5613_1_232 tiny → ec60404_5613_1_16 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_5613_1_4 z m)) → ec60404_5613_1_1757 i K D (OAI.NumberTheory.Transcendence.Exponential.ME.Param.L (ec60404_5613_1_4 z m)) (ec60404_5613_1_1732 K B) T tiny) → ec60404_5613_1_232 (ec60404_5613_1_2227 i K d B z m) → ec60404_5613_1_16 (ec60404_5613_1_2227 i K d B z m) (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_5613_1_4 z m)) → ec60404_5613_1_1757 i K D (OAI.NumberTheory.Transcendence.Exponential.ME.Param.L (ec60404_5613_1_4 z m)) (ec60404_5613_1_1732 K B) (ec60404_5613_1_2146 i K d z m) (ec60404_5613_1_2227 i K d B z m) :=
  fun (i K D d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) (h : ∀ (T tiny : Real), ec60404_5613_1_199 T → ec60404_5613_1_16 T (Real.exp (ec60404_5613_1_222 (ec60404_5613_1_41 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_5613_1_4 z m))) (ec60404_5613_1_41 (ec60404_5613_1_29 (ec60404_5613_1_4 z m))))) → ec60404_5613_1_232 tiny → ec60404_5613_1_16 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_5613_1_4 z m)) → ec60404_5613_1_1757 i K D (OAI.NumberTheory.Transcendence.Exponential.ME.Param.L (ec60404_5613_1_4 z m)) (ec60404_5613_1_1732 K B) T tiny) ↦ h (ec60404_5613_1_2146 i K d z m) (ec60404_5613_1_2227 i K d B z m) (@id (ec60404_5613_1_199 (ec60404_5613_1_2146 i K d z m)) (@Classical.byContradiction (ec60404_5613_1_199 (ec60404_5613_1_2171 i K d z m)) fun (h : Not (ec60404_5613_1_199 (ec60404_5613_1_2171 i K d z m))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 12) ec60404_5613_1_150 (ec60404_5613_1_2302 i K d z m) (Nat.add ec60404_5613_1_535 ec60404_5613_1_693) (ec60404_5613_1_3586 i K d z m ec60404_5613_1_535 ec60404_5613_1_693 Bool.false Bool.true (ec60404_5613_1_3586 i K d z m ec60404_5613_1_345 ec60404_5613_1_366 Bool.false Bool.false (ec60404_5613_1_3581 i K d z m (ec60404_5613_1_3584 i K d z m) (nat_lit 0) ec60404_5613_1_308 (ec60404_5613_1_3597 i K d z m) (ec60404_5613_1_3593 i K d z m ec60404_5613_1_15 (ec60404_5613_1_3584 i K d z m) (ec60404_5613_1_3583 i K d z m) (ec60404_5613_1_3588 i K d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_3582 i K d z m) (ec60404_5613_1_3584 i K d z m) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_3587 i K d z m) (ec60404_5613_1_3582 i K d z m) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec60404_5613_1_3578 i K) (ec60404_5613_1_2059 d z m)).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_3578 i K) ((ec60404_5613_1_111 i (ec60404_5613_1_52 K)).1 (ec60404_5613_1_203 (ec60404_5613_1_698 i) ec60404_5613_1_818 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_54 i) (nat_lit 0) ec60404_5613_1_338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_5613_1_784 i)) (ec60404_5613_1_781 i ec60404_5613_1_63 (ec60404_5613_1_54 i) (ec60404_5613_1_600 i) (ec60404_5613_1_772 i)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_5613_1_805 i ec60404_5613_1_345 ec60404_5613_1_687 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_784 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_171 (nat_lit 0) ec60404_5613_1_308 (ec60404_5613_1_804 i) (ec60404_5613_1_791 i ec60404_5613_1_15 ec60404_5613_1_171 (ec60404_5613_1_490 i) (ec60404_5613_1_1278 i)) ec60404_5613_1_566) (ec60404_5613_1_805 i ec60404_5613_1_258 ec60404_5613_1_599 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_784 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_412 i) (nat_lit 0) ec60404_5613_1_196 (ec60404_5613_1_804 i) (ec60404_5613_1_791 i (nat_lit 1) (ec60404_5613_1_412 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1434 i)) (ec60404_5613_1_1916 i hi)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_5613_1_784 i) (ec60404_5613_1_412 i) (ec60404_5613_1_361 i) ec60404_5613_1_204 ec60404_5613_1_502 (ec60404_5613_1_781 i (nat_lit 1) (ec60404_5613_1_412 i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1434 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_5613_1_784 i) (ec60404_5613_1_54 i) ec60404_5613_1_187 ec60404_5613_1_332 ec60404_5613_1_281 (ec60404_5613_1_791 i ec60404_5613_1_63 (ec60404_5613_1_54 i) (ec60404_5613_1_600 i) (ec60404_5613_1_772 i)) (ec60404_5613_1_781 i ec60404_5613_1_15 ec60404_5613_1_171 (ec60404_5613_1_490 i) (ec60404_5613_1_1278 i))) (ec60404_5613_1_336 i))))) (ec60404_5613_1_203 (ec60404_5613_1_696 K) ec60404_5613_1_841 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_52 K) (nat_lit 0) ec60404_5613_1_281 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_5613_1_768 K)) (ec60404_5613_1_778 K ec60404_5613_1_15 (ec60404_5613_1_52 K) ec60404_5613_1_357 (ec60404_5613_1_1276 K)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec60404_5613_1_799 K ec60404_5613_1_258 ec60404_5613_1_711 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec60404_5613_1_768 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_171 (nat_lit 0) ec60404_5613_1_196 (ec60404_5613_1_801 K) (ec60404_5613_1_776 K (nat_lit 1) ec60404_5613_1_171 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1418 K)) ec60404_5613_1_566) (ec60404_5613_1_799 K ec60404_5613_1_366 ec60404_5613_1_597 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_768 K) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec60404_5613_1_417 K) (nat_lit 0) ec60404_5613_1_332 (ec60404_5613_1_801 K) (ec60404_5613_1_776 K ec60404_5613_1_63 (ec60404_5613_1_417 K) (ec60404_5613_1_460 K) (ec60404_5613_1_788 K)) (ec60404_5613_1_1918 K hk)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec60404_5613_1_768 K) (ec60404_5613_1_417 K) (ec60404_5613_1_362 K) ec60404_5613_1_338 ec60404_5613_1_442 (ec60404_5613_1_778 K ec60404_5613_1_63 (ec60404_5613_1_417 K) (ec60404_5613_1_460 K) (ec60404_5613_1_788 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec60404_5613_1_768 K) (ec60404_5613_1_52 K) ec60404_5613_1_187 ec60404_5613_1_308 ec60404_5613_1_204 (ec60404_5613_1_776 K ec60404_5613_1_15 (ec60404_5613_1_52 K) ec60404_5613_1_357 (ec60404_5613_1_1276 K)) (ec60404_5613_1_778 K (nat_lit 1) ec60404_5613_1_171 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_1418 K))) (ec60404_5613_1_340 K))))))) (ec60404_5613_1_3579 d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_5613_1_3582 i K d z m) (ec60404_5613_1_3587 i K d z m) (ec60404_5613_1_2546 i K d z m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_5613_1_3584 i K d z m) (ec60404_5613_1_3582 i K d z m) (ec60404_5613_1_2378 i K d z m)))) (ec60404_5613_1_3581 i K d z m (ec60404_5613_1_3580 K d z m) (nat_lit 0) ec60404_5613_1_332 (ec60404_5613_1_3597 i K d z m) (ec60404_5613_1_3593 i K d z m ec60404_5613_1_63 (ec60404_5613_1_3580 K d z m) (ec60404_5613_1_3592 i K d z m) (ec60404_5613_1_3590 i K d z m)) ((ec60404_5613_1_2134 K d z m).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules K).1 (ec60404_5613_1_2163 d z m (ec60404_5613_1_3579 d z m) (ec60404_5613_1_2218 d z m))))) (ec60404_5613_1_3586 i K d z m ec60404_5613_1_301 ec60404_5613_1_590 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec60404_5613_1_3589 i K d z m) (ec60404_5613_1_3594 i K d z m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec60404_5613_1_204 (nat_lit 0) (ec60404_5613_1_3591 i K d z m (nat_lit 1) (ec60404_5613_1_3594 i K d z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_3585 i K d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec60404_5613_1_3589 i K d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS (ec60404_5613_1_3594 i K d z m) (ec60404_5613_1_3595 i K d z m) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec60404_5613_1_3595 i K d z m) (ec60404_5613_1_3594 i K d z m) (ec60404_5613_1_2180 i K d z m)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW (ec60404_5613_1_3595 i K d z m) ec60404_5613_1_170 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec60404_5613_1_3596 i K d z m) ec60404_5613_1_127 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe ec60404_5613_1_127 (ec60404_5613_1_3596 i K d z m) h) ((ec60404_5613_1_2174 i K d z m).1 (ec60404_5613_1_2288 i d z m))) ec60404_5613_1_317))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec60404_5613_1_3589 i K d z m) (ec60404_5613_1_2196 i K d z m) (ec60404_5613_1_3594 i K d z m) ec60404_5613_1_498 ec60404_5613_1_196 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec60404_5613_1_3589 i K d z m) (ec60404_5613_1_3584 i K d z m) (ec60404_5613_1_3580 K d z m) ec60404_5613_1_281 ec60404_5613_1_338 (ec60404_5613_1_3591 i K d z m ec60404_5613_1_15 (ec60404_5613_1_3584 i K d z m) (ec60404_5613_1_3583 i K d z m) (ec60404_5613_1_3588 i K d z m)) (ec60404_5613_1_3591 i K d z m ec60404_5613_1_63 (ec60404_5613_1_3580 K d z m) (ec60404_5613_1_3592 i K d z m) (ec60404_5613_1_3590 i K d z m))) (ec60404_5613_1_3593 i K d z m (nat_lit 1) (ec60404_5613_1_3594 i K d z m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec60404_5613_1_3585 i K d z m)) (ec60404_5613_1_2509 i K d z m)))) (@Eq.refl Bool Bool.true))) (ec60404_5613_1_3577 i K d hi hk B z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3599 :
    ∀ (i K D d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → ∀ (B : Real) (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → (∀ (T tiny : Real), ec60404_5613_1_199 T → ec60404_5613_1_16 T (Real.exp (ec60404_5613_1_222 (ec60404_5613_1_41 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_5613_1_4 z m))) (ec60404_5613_1_41 (ec60404_5613_1_29 (ec60404_5613_1_4 z m))))) → ec60404_5613_1_232 tiny → ec60404_5613_1_16 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_5613_1_4 z m)) → ec60404_5613_1_1757 i K D (OAI.NumberTheory.Transcendence.Exponential.ME.Param.L (ec60404_5613_1_4 z m)) (ec60404_5613_1_1732 K B) T tiny) → ec60404_5613_1_16 (ec60404_5613_1_2227 i K d B z m) (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_5613_1_4 z m)) → ec60404_5613_1_1757 i K D (OAI.NumberTheory.Transcendence.Exponential.ME.Param.L (ec60404_5613_1_4 z m)) (ec60404_5613_1_1732 K B) (ec60404_5613_1_2146 i K d z m) (ec60404_5613_1_2227 i K d B z m) :=
  fun (i K D d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (B : Real) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) (h : ∀ (T tiny : Real), ec60404_5613_1_199 T → ec60404_5613_1_16 T (Real.exp (ec60404_5613_1_222 (ec60404_5613_1_41 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_5613_1_4 z m))) (ec60404_5613_1_41 (ec60404_5613_1_29 (ec60404_5613_1_4 z m))))) → ec60404_5613_1_232 tiny → ec60404_5613_1_16 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_5613_1_4 z m)) → ec60404_5613_1_1757 i K D (OAI.NumberTheory.Transcendence.Exponential.ME.Param.L (ec60404_5613_1_4 z m)) (ec60404_5613_1_1732 K B) T tiny) ↦ ec60404_5613_1_3598 i K D d hi hk B z genericMarker m genericMarker_1 h (@id (ec60404_5613_1_232 (ec60404_5613_1_2227 i K d B z m)) (@id (ec60404_5613_1_232 (ec60404_5613_1_166 (ec60404_5613_1_2165 i d z m) (ec60404_5613_1_2156 i K d B z m))) (@ec60404_5613_1_101 (ec60404_5613_1_2165 i d z m) (ec60404_5613_1_323 (ec60404_5613_1_2157 i d B z m) K) ec60404_5613_1_18 ec60404_5613_1_93 (@ec60404_5613_1_2061 i d z m (ec60404_5613_1_2115 z m) ec60404_5613_1_18 ec60404_5613_1_93 (ec60404_5613_1_2142 i d z m) (Real.exp_pos (ec60404_5613_1_2102 z m))) (@ec60404_5613_1_106 (ec60404_5613_1_2157 i d B z m) ec60404_5613_1_93 ec60404_5613_1_91 (@add_pos' Real _ _ _ _ _ (@Mathlib.Meta.Positivity.pos_of_isNat Real ec60404_5613_1_127 (nat_lit 1) Real.semiring Real.partialOrder Real.instIsOrderedRing Real.instNontrivial (@Mathlib.Meta.NormNum.isNat_ofNat Real ec60404_5613_1_99 ec60404_5613_1_127 (nat_lit 1) (@Nat.cast_one Real ec60404_5613_1_99)) (@Eq.refl Bool (Nat.ble ec60404_5613_1_102 (nat_lit 1)))) (@ec60404_5613_1_101 (ec60404_5613_1_54 i) (ec60404_5613_1_2148 i d B z m) ec60404_5613_1_18 ec60404_5613_1_93 (@Iff.mpr (@LT.lt Real (@Preorder.toLT Real ec60404_5613_1_18) (@ec60404_5613_1_33 (@Zero.toOfNat0 Real (@AddZero.toZero Real (@AddZeroClass.toAddZero Real (@AddMonoid.toAddZeroClass Real (@AddMonoidWithOne.toAddMonoid Real ec60404_5613_1_99)))))) (@Nat.cast Real (@AddMonoidWithOne.toNatCast Real ec60404_5613_1_99) i)) (@LT.lt Nat instLTNat ec60404_5613_1_64 i) (@Nat.cast_pos' Real ec60404_5613_1_99 Real.partialOrder ec60404_5613_1_100 Real.instZeroLEOneClass (@NeZero.charZero_one Real ec60404_5613_1_99 (@FloorSemiring.instCharZero Real (@Ring.toSemiring Real Real.instRing) Real.partialOrder (@FloorRing.toFloorSemiring Real Real.instRing Real.linearOrder Real.instFloorRing))) i) hi) (@ec60404_5613_1_101 (ec60404_5613_1_2129 i d z m) (Real.exp B) ec60404_5613_1_18 ec60404_5613_1_93 (@ec60404_5613_1_2061 i d z m (ec60404_5613_1_2000 d z m) ec60404_5613_1_18 ec60404_5613_1_93 (ec60404_5613_1_2142 i d z m) (ec60404_5613_1_1995 d z m)) (Real.exp_pos B)))) K))))

private theorem ec60404_5613_1_3710 :
    ∀ (i K D d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d → ∀ (B : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B → ∀ (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → (∀ (T tiny : Real), ec60404_5613_1_199 T → ec60404_5613_1_16 T (Real.exp (ec60404_5613_1_222 (ec60404_5613_1_41 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_5613_1_4 z m))) (ec60404_5613_1_41 (ec60404_5613_1_29 (ec60404_5613_1_4 z m))))) → ec60404_5613_1_232 tiny → ec60404_5613_1_16 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_5613_1_4 z m)) → ec60404_5613_1_1757 i K D (OAI.NumberTheory.Transcendence.Exponential.ME.Param.L (ec60404_5613_1_4 z m)) (ec60404_5613_1_1732 K B) T tiny) → ec60404_5613_1_1757 i K D (OAI.NumberTheory.Transcendence.Exponential.ME.Param.L (ec60404_5613_1_4 z m)) (ec60404_5613_1_1732 K B) (ec60404_5613_1_2146 i K d z m) (ec60404_5613_1_2227 i K d B z m) :=
  fun (i K D d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d) (B : Real) (hb : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) (h : ∀ (T tiny : Real), ec60404_5613_1_199 T → ec60404_5613_1_16 T (Real.exp (ec60404_5613_1_222 (ec60404_5613_1_41 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_5613_1_4 z m))) (ec60404_5613_1_41 (ec60404_5613_1_29 (ec60404_5613_1_4 z m))))) → ec60404_5613_1_232 tiny → ec60404_5613_1_16 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_5613_1_4 z m)) → ec60404_5613_1_1757 i K D (OAI.NumberTheory.Transcendence.Exponential.ME.Param.L (ec60404_5613_1_4 z m)) (ec60404_5613_1_1732 K B) T tiny) ↦ ec60404_5613_1_3599 i K D d hi hk B z genericMarker m genericMarker_1 h (ec60404_5613_1_3709_q847 i K d hi hk hd B hb z genericMarker m genericMarker_1)

private theorem ec60404_5613_1_3711 :
    ∀ (i K D d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d → ∀ (B : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B → ∀ (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → ∀ (m : Nat), ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m → (∀ (T tiny : Real), ec60404_5613_1_199 T → ec60404_5613_1_16 T (Real.exp (ec60404_5613_1_222 (ec60404_5613_1_41 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_5613_1_4 z m))) (ec60404_5613_1_41 (ec60404_5613_1_29 (ec60404_5613_1_4 z m))))) → ec60404_5613_1_232 tiny → ec60404_5613_1_16 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_5613_1_4 z m)) → ec60404_5613_1_1757 i K D (OAI.NumberTheory.Transcendence.Exponential.ME.Param.L (ec60404_5613_1_4 z m)) (ec60404_5613_1_1732 K B) T tiny) → ec60404_5613_1_1750 i K D (OAI.NumberTheory.Transcendence.Exponential.ME.Param.L (ec60404_5613_1_1915 z m)) B (ec60404_5613_1_2000 d z m) (ec60404_5613_1_1939 z m) :=
  fun (i K D d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d) (B : Real) (hb : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) (m : Nat) (genericMarker_1 : ec60404_5613_1_87 (ec60404_5613_1_1889 i K d B z) m) (h : ∀ (T tiny : Real), ec60404_5613_1_199 T → ec60404_5613_1_16 T (Real.exp (ec60404_5613_1_222 (ec60404_5613_1_41 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_5613_1_4 z m))) (ec60404_5613_1_41 (ec60404_5613_1_29 (ec60404_5613_1_4 z m))))) → ec60404_5613_1_232 tiny → ec60404_5613_1_16 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_5613_1_4 z m)) → ec60404_5613_1_1757 i K D (OAI.NumberTheory.Transcendence.Exponential.ME.Param.L (ec60404_5613_1_4 z m)) (ec60404_5613_1_1732 K B) T tiny) ↦ @id (ec60404_5613_1_1750 i K D (OAI.NumberTheory.Transcendence.Exponential.ME.Param.L (ec60404_5613_1_1915 z m)) B (ec60404_5613_1_2000 d z m) (ec60404_5613_1_1939 z m)) (ec60404_5613_1_3710 i K D d hi hk hd B hb z genericMarker m genericMarker_1 h)

private theorem ec60404_5613_1_3714 :
    ∀ (i K D d : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d → ∀ (B : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B → ∀ (z : Nat), ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z → @Filter.Eventually Nat (fun (m : Nat) ↦ (∀ (T tiny : Real), ec60404_5613_1_199 T → ec60404_5613_1_16 T (Real.exp (ec60404_5613_1_222 (ec60404_5613_1_41 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_5613_1_3712 z m))) (ec60404_5613_1_41 (ec60404_5613_1_29 (ec60404_5613_1_3712 z m))))) → ec60404_5613_1_232 tiny → ec60404_5613_1_16 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_5613_1_3712 z m)) → ec60404_5613_1_1757 i K D (ec60404_5613_1_3713 z m) (ec60404_5613_1_1732 K B) T tiny) → ec60404_5613_1_1750 i K D (ec60404_5613_1_3713 z m) B (Real.exp (ec60404_5613_1_494 d (OAI.NumberTheory.Transcendence.Exponential.ME.Param.budget (ec60404_5613_1_3712 z m)))) (OAI.NumberTheory.Transcendence.Exponential.ME.Param.precision (ec60404_5613_1_3712 z m))) ec60404_5613_1_39 :=
  fun (i K D d : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (hk : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) K) (hd : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) d) (B : Real) (hb : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) B) (z : Nat) (genericMarker : ec60404_5613_1_87 (ec60404_5613_1_1660 i K d B) z) ↦ @ec60404_5613_1_86 (fun (m : Nat) ↦ (∀ (T tiny : Real), ec60404_5613_1_199 T → ec60404_5613_1_16 T (Real.exp (ec60404_5613_1_222 (ec60404_5613_1_41 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_5613_1_3712 z m))) (ec60404_5613_1_41 (ec60404_5613_1_29 (ec60404_5613_1_3712 z m))))) → ec60404_5613_1_232 tiny → ec60404_5613_1_16 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_5613_1_3712 z m)) → ec60404_5613_1_1757 i K D (ec60404_5613_1_3713 z m) (ec60404_5613_1_1732 K B) T tiny) → ec60404_5613_1_1750 i K D (ec60404_5613_1_3713 z m) B (Real.exp (ec60404_5613_1_494 d (OAI.NumberTheory.Transcendence.Exponential.ME.Param.budget (ec60404_5613_1_3712 z m)))) (OAI.NumberTheory.Transcendence.Exponential.ME.Param.precision (ec60404_5613_1_3712 z m))) (ec60404_5613_1_1889 i K d B z) (ec60404_5613_1_3711 i K D d hi hk hd B hb z genericMarker)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem LWEstimates.assemblyStep : LWEstimates := by
  intro i K D d hi hk hD hd B hb
  have hr : 1 ≤ 1 + K*B := le_add_of_nonneg_right (by positivity)
  refine (lw_small (i^K) D (by positivity) hD _ hr).mp (iterated ?_)
  exact (@ec60404_5613_1_86 (fun (z : Nat) ↦ @Filter.Eventually Nat (fun (m : Nat) ↦ (∀ (T tiny : Real), ec60404_5613_1_199 T → ec60404_5613_1_16 T (Real.exp (ec60404_5613_1_222 (ec60404_5613_1_41 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_5613_1_3715 z m))) (ec60404_5613_1_41 (ec60404_5613_1_29 (ec60404_5613_1_3715 z m))))) → ec60404_5613_1_232 tiny → ec60404_5613_1_16 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_5613_1_3715 z m)) → ec60404_5613_1_385 i K D (ec60404_5613_1_3716 z m) (ec60404_5613_1_507 K B) T tiny) → ec60404_5613_1_56 i K D (ec60404_5613_1_3716 z m) B (Real.exp (ec60404_5613_1_494 d (OAI.NumberTheory.Transcendence.Exponential.ME.Param.budget (ec60404_5613_1_3715 z m)))) (OAI.NumberTheory.Transcendence.Exponential.ME.Param.precision (ec60404_5613_1_3715 z m))) ec60404_5613_1_39) (ec60404_5613_1_1660 i K d B) (ec60404_5613_1_3714 i K D d hi hk hd B hb))

end OAI.NumberTheory.Transcendence.Exponential.ME
end

section
-- module Solutions.OAIQ847CP.Transcendence_Proofs_LogarithmIndependence
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Logarithm Independence -/

section

theorem OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.ME.LWEstimates.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.LWEstimates :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.LWEstimates.assemblyStep

theorem OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ME.HeightInput.assembled)
    (@OAI.NumberTheory.Transcendence.Exponential.ME.LWEstimates.assembled)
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

theorem OAI.NumberTheory.Transcendence.Exponential.ME.LindemannWeierstrass.assembled :
    OAI.NumberTheory.Transcendence.Exponential.ME.LindemannWeierstrass :=
  @OAI.NumberTheory.Transcendence.Exponential.ME.LindemannWeierstrass.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ME.LWSeparation.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiTranscendental.assembled_q847_oai :
    OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiTranscendental :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiTranscendental.assemblyStep
    (@OAI.NumberTheory.Transcendence.Exponential.ME.LindemannWeierstrass.assembled)
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiTranscendental.assembled_q847_oai := @OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiTranscendental.assembled_q847_oai
