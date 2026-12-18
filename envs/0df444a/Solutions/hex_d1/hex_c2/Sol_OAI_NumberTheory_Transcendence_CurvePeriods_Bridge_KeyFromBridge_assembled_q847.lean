-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromBridge.assembled_q847
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T22:24:47.065044+00:00
-- url     : https://prove2.me/submissions/edda8ac8-e6cf-41cc-bde2-6bf1727bc0fd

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
import Definitions.hex_69.hex_ba.Def_OAIQ847CP013
import Theorems.hex_1f.hex_75.Thm_OAI_NumberTheory_Transcendence_Tensor_RobustPrice_assembled_q847

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.frameCost_self _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

lemma arch_nonneg (v : P) {a : ℝ} (h : 0 ≤ a) : 0 ≤ arch v a :=
  (arch_zero _).symm.trans_le (arch_mono v h)

/-! ## Light functions -/

export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)

section

variable [Laws P] {f g : P → ℝ}

lemma Light.mono (hg : Light g) (h : ∀ v, |f v| ≤ |g v|) : Light f :=
  Laws.light_of_le hg h

lemma Light.add (hf : Light f) (hg : Light g) : Light fun v => f v + g v :=
  Laws.light_add hf hg

lemma Light.const_mul (c : ℝ) (hf : Light f) : Light fun v => c * f v :=
  Laws.light_mul c hf

lemma Light.neg (hf : Light f) : Light fun v => - f v :=
  hf.mono (fun _ => (abs_neg _).le)

lemma Light.sub (hf : Light f) (hg : Light g) : Light fun v => f v - g v := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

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

theorem hasMean_arch (c : ℝ) : HasMean (fun v : P => arch v c) c :=
  ⟨light_arch c, mean_arch c⟩

theorem hasMean_log (x : K) : HasMean (fun v : P => log (abv v x)) 0 :=
  ⟨light_log _, product_formula _⟩

theorem HasMean.sub (hf : HasMean f a) (hg : HasMean g b) :
    HasMean (fun v => f v - g v) (a - b) :=
  ⟨hf.light.sub hg.light, by rw [mean_sub hf.light hg.light, hf.eq, hg.eq]⟩

theorem HasMean.const_mul (c : ℝ) (hf : HasMean f a) :
    HasMean (fun v => c * f v) (c * a) :=
  ⟨hf.light.const_mul c, by rw [mean_mul c hf.light, hf.eq]⟩

end

/-! ## Local seminorms -/

/-! ## Local gauges -/

/-! ## Global gauges -/

/-! ## Sup and test gauges -/

/-! ## Estimates via a basis -/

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
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.localMean_const _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fin_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.inf_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.supNormAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

lemma weight_le_one (v : Place K) : v.weight ≤ 1 := by
  rw [← sum_weight_base K v.base]
  refine le_trans ?_ (single_le_finsum v ?_ ?_)
  · simp
  · exact (finite_base K v.base).subset fun u hu => of_not_not fun h => hu (ite_eq_right h)
  · intro u
    split
    · exact u.weight_pos.le
    · exact le_rfl

lemma deg_le_finrank (v : Place K) : v.deg ≤ Module.finrank ℚ K := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  exact_mod_cast (div_le_one hd).mp v.weight_le_one

@[simp] lemma rat_deg (v : Place ℚ) : v.deg = 1 :=
  Nat.le_antisymm (by simpa using v.deg_le_finrank) v.deg_pos

@[simp] lemma rat_weight (v : Place ℚ) : v.weight = 1 := by simp [weight]

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_NFLaws
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

theorem exists_light_of_eventually {R : Place K → ℝ → Prop}
    (h : ∀ v, ∃ c, R v c) (he : ∀ᶠ v in cofinite, R v 0) :
    ∃ E, Light E ∧ ∀ v, R v (E v) := by
  choose c hc using h
  exact ⟨fun v => if R v 0 then 0 else c v, light_iff_eventually.mpr
    (he.mono fun v hv => ite_eq_left hv), fun v => by beta_reduce; split <;> [assumption; exact hc v]⟩

/-! ## The `Good` predicate via agreement at almost all places -/

/-! ## Tests in the completion -/

/-! ## Existence of rounding budgets -/

universe u

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Gauge_SinglePlace
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.elim_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fin_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.inf_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.mem_inf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.supNormAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

lemma Place.abv_intCast_le (v : Place K) (z : ℤ) : v.abv z ≤ ‖z‖ := by
  rw [← Place.norm_algebraMap, map_intCast]
  simpa using norm_zsmul_le z (1 : v.Completion)

open Gauge in
lemma Place.one_le_abv_intCast_mul (v : Place K) {z : ℤ} (hz : z ≠ 0) :
    1 ≤ v.abv z * ‖z‖ := by
  have h1 : 1 ≤ ‖z‖ := by
    rw [Int.norm_eq_abs]
    exact_mod_cast (show 1 ≤ |z| by have := abs_pos.mpr hz; omega)
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hu (w : Place ℚ) : w.abv z ≤ exp (arch w (log ‖z‖)) := by
    by_cases hw : Gauge.IsArch w
    · rw [arch_eq hw, exp_log hp]
      exact w.abv_intCast_le z
    · rw [arch_eq_zero hw, exp_zero]
      exact (w.isNonarchimedean hw).apply_intCast_le_one
  have hl := (hasMean_arch _).lower_bound hu (by exact_mod_cast hz)
    (v.comap (algebraMap ℚ K))
  rw [Place.rat_weight, div_one, exp_sub, exp_log hp, div_le_iff₀ hp,
    Place.abv_comap, map_intCast] at hl
  exact (Real.one_le_exp (Gauge.arch_nonneg _ (log_nonneg h1))).trans hl

end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Geometry_Transfer
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transference interface for dual approximation arguments

Classical geometry of numbers: inhomogeneous approximation in terms of dual
obstructions. Polynomial losses suffice here. We use this to transport
information through algebraic approximations in the tensor arguments.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Module Matrix
open scoped InnerProductSpace

theorem mem_gaussian {z : ℂ} :
    z ∈ gaussian ↔ ∃ a b : ℤ, z = a + b * Complex.I := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_, _, GaussianInt.toComplex_def w⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨⟨a,b⟩, GaussianInt.toComplex_def' ..⟩

theorem I_mem_gaussian : Complex.I ∈ gaussian :=
  mem_gaussian.mpr ⟨0, 1, by simp⟩

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Geometry_Transference
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A polynomial-loss transference principle, by hyperplane induction

We prove the estimates for Euclidean space and deduce the variant for
a complex matrix via an ellipsoid (image of Euclidean ball). This discharges
the TransferLaws assembly node.

For the Euclidean version we argue by induction on dimension n at scales
h fixed, primal radius n^(3/2)/h, dual radius √n h.

* If the group has a short nonzero vector (length ≤ 2n/h), project
  transversely. Dual tests for the projection are tests for the original;
  rounding along the segment contributes squared error ≤ (n/h)^2.
* If the group doesn't span, pass to a hyperplane after noting the target
  can have at most a small error in the transverse direction by the tests.
* Otherwise it's a lattice and Blichfeldt implies the existence of a short
  **dual** vector w (length ≤ h), made primitive. Translate the target by
  a lattice point to make its pairing with w small; by testing multiples of
  w it's even very small (≤ ‖w‖/h). Now intersect with the kernel of w,
  projecting the target into this hyperplane. A dual test here can be
  interpolated between two lifts differing by w that show up in the original
  test, establishing the induction hypothesis.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real
open Module (Basis finrank)
open scoped Classical


open scoped RealInnerProductSpace

namespace TransferProof
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Blichfeldt

open MeasureTheory ZSpan
open scoped Pointwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem exists_short (e : OrthonormalBasis ι ℝ E) (b : Basis ι ℝ E)
    {r : ℝ} (hr : 0 < r) (hd : |e.toBasis.det b| < r ^ finrank ℝ E) :
    ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ ‖x‖ ≤ r * √(finrank ℝ E) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hm : MeasurableSet (r • fundamentalDomain e.toBasis) :=
    (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding.measurableSet_image'
      (fundamentalDomain_measurableSet _)
  have (p : Submodule ℤ E) : VAddInvariantMeasure p E μ :=
    inferInstanceAs (VAddInvariantMeasure p.toAddSubgroup E μ)
  have hmeas (p : Submodule ℤ E) : MeasurableVAdd p E :=
    inferInstanceAs (MeasurableVAdd p.toAddSubgroup E)
  have hlt : μ (fundamentalDomain b) < μ (r • fundamentalDomain e.toBasis) := by
    rw [measure_fundamentalDomain b μ e.toBasis, μ.addHaar_smul_of_nonneg hr.le]
    exact (ENNReal.mul_lt_mul_iff_left
      ((ZSpan.isAddFundamentalDomain e.toBasis μ).measure_ne_zero (NeZero.ne μ))
      (fundamentalDomain_isBounded _).measure_lt_top.ne).mpr
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hd)
  obtain ⟨x, y, hxy, h⟩ := exists_pair_mem_lattice_not_disjoint_vadd
    (ZSpan.isAddFundamentalDomain b μ) hm.nullMeasurableSet hlt
  obtain ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, _, ⟨t, ht, rfl⟩, he⟩ := Set.not_disjoint_iff.mp h
  refine ⟨_, (x-y).property, fun h => sub_ne_zero.mpr hxy (Subtype.ext h), ?_⟩
  change y.val + r • t = x.val + r • s at he
  rw [show (x-y).val = r • (t-s) by
       rw [Submodule.coe_sub, smul_sub]; linear_combination (norm := abel) -he,
      norm_smul, Real.norm_of_nonneg hr.le]
  apply mul_le_mul_of_nonneg_left _ hr.le
  rw [le_sqrt (norm_nonneg _) (by positivity), ← e.sum_sq_norm_inner_right]
  rw [Module.finrank_eq_card_basis b]
  apply le_trans (b := ∑ _i : ι, (1 : ℝ)) _ (by simp)
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_one₀ (norm_nonneg _)
  have hs := hs i
  have ht := ht i
  simp only [e.coe_toBasis_repr_apply, e.repr_apply_apply, Set.mem_Ico] at hs ht
  rw [Real.norm_eq_abs, abs_le, inner_sub_right]
  constructor <;> linarith

private theorem dual_basis (e : OrthonormalBasis ι ℝ E) (b : Basis ι ℝ E) :
    ∃ c : Basis ι ℝ E, (∀ i x, ⟪c i, x⟫ = b.repr x i) ∧
      |e.toBasis.det c| * |e.toBasis.det b| = 1 := by
  let D : E ≃ₗ[ℝ] StrongDual ℝ E := (InnerProductSpace.toDual ℝ E).toLinearEquiv
  let c := b.dualBasis.map (LinearMap.toContinuousLinearMap.trans D.symm)
  have h (i : ι) (x : E) : ⟪c i, x⟫ = b.repr x i := by
    change D (c i) x = _
    rw [Basis.map_apply, LinearEquiv.trans_apply, D.apply_symm_apply]
    exact b.dualBasis_apply i x
  refine ⟨c, h, ?_⟩
  have hd : (e.toBasis.toMatrix c).transpose * e.toBasis.toMatrix b = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Basis.toMatrix_apply,
      e.coe_toBasis_repr_apply, e.repr_apply_apply, real_inner_comm (c i)]
    rw [e.sum_inner_mul_inner, h]
    simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [← abs_mul, Basis.det_apply, Basis.det_apply, ← Matrix.det_transpose,
    ← Matrix.det_mul, hd, Matrix.det_one, abs_one]

end Blichfeldt

private theorem short_dual [Nontrivial E] (Γ : Submodule ℤ E)
    (hspan : Submodule.span ℝ (Γ : Set E) = ⊤)
    {h : ℝ} (hh : 0 < h) (hΓ : ∀ x ∈ Γ, x ≠ 0 → 2 * finrank ℝ E < ‖x‖ * h) :
    ∃ y, Dual Γ y ∧ y ≠ 0 ∧ ‖y‖ ≤ h := by
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have : DiscreteTopology Γ := by
    apply discreteTopology_of_isOpen_singleton_zero
    rw [Metric.isOpen_iff]
    rintro _ rfl
    refine ⟨2 * finrank ℝ E / h, by positivity, fun x hx => Subtype.ext ?_⟩
    rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ hh] at hx
    exact of_not_not (fun h => hx.asymm (hΓ _ x.property h))
  have : IsZLattice ℝ Γ := ⟨hspan⟩
  let b := Module.finBasisOfFinrankEq ℤ Γ (ZLattice.rank ℝ Γ)
  let a := b.ofZLatticeBasis ℝ Γ
  let e := stdOrthonormalBasis ℝ E
  let s := √(finrank ℝ E)
  have hs : 0 < s := by positivity
  have hs' : s ^ 2 = (finrank ℝ E : ℝ) := sq_sqrt hn.le
  have hd : (2*s/h) ^ finrank ℝ E ≤ |e.toBasis.det a| := by
    by_contra! hh'
    obtain ⟨x, hx, hx0, hxn⟩ := exists_short _ _ (by positivity) hh'
    rw [b.ofZLatticeBasis_span ℝ] at hx
    refine (hΓ x hx hx0).not_ge ((mul_le_mul_of_nonneg_right hxn hh.le).trans ?_)
    change 2*s/h*s*h ≤ _
    rw [mul_right_comm, div_mul_cancel₀ _ hh.ne', mul_assoc, ← sq, hs']
  obtain ⟨c, hc, hcd⟩ := dual_basis e a
  have hd' : |e.toBasis.det c| < (h/s) ^ finrank ℝ E := by
    by_contra! hh'
    have := mul_le_mul hh' hd (by positivity) (abs_nonneg _)
    rw [hcd, ← mul_pow, show h / s * (2*s/h) = 2 by field_simp] at this
    exact (one_lt_pow₀ (by norm_num) Module.finrank_pos.ne').not_ge this
  obtain ⟨y, hy, hy0, hyn⟩ := exists_short _ _ (by positivity) hd'
  refine ⟨y, ?_, hy0, hyn.trans (div_mul_cancel₀ _ hs.ne').le⟩
  obtain ⟨m, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hy
  suffices ∀ z : Γ, ∃ n : ℤ, ⟪∑ i, m i • c i, (z : E)⟫ = n from
    fun z hz => this ⟨z, hz⟩
  intro z
  use ∑ i, m i * b.repr z i
  rw [sum_inner, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hc,
    b.ofZLatticeBasis_repr_apply ℝ, Int.cast_mul]

omit [FiniteDimensional ℝ E] in
private theorem primitive (Γ : Submodule ℤ E) (hs : Submodule.span ℝ (Γ : Set E) = ⊤)
    {y : E} (hd : Dual Γ y) (hy : y ≠ 0) :
    ∃ w, Dual Γ w ∧ ‖w‖ ≤ ‖y‖ ∧ ∃ z ∈ Γ, ⟪w, z⟫ = 1 := by
  let f := innerₛₗ ℝ y
  let H := ((f.toAddMonoidHom).comp Γ.toAddSubgroup.subtype).range.comap (Int.castAddHom ℝ)
  obtain ⟨d, hd'⟩ := IsAddCyclic.exists_generator (α := H)
  obtain ⟨z, hz⟩ := d.property
  change ⟪y, (z : E)⟫ = d.val at hz
  have ha (x : E) (hx : x ∈ Γ) : ∃ m : ℤ, ⟪y, x⟫ = m * (d.val : ℝ) := by
    obtain ⟨n, hn⟩ := hd x hx
    obtain ⟨m, hm⟩ := hd' ⟨n, ⟨⟨x, hx⟩, hn⟩⟩
    refine ⟨m, hn.trans ?_⟩
    have hm' : n = m * d.val := congrArg Subtype.val hm.symm
    exact_mod_cast hm'
  have hd0 : d.val ≠ 0 := by
    intro h
    have : Submodule.span ℝ (Γ : Set E) ≤ LinearMap.ker f :=
      Submodule.span_le.mpr fun x hx => by
        obtain ⟨m, hm⟩ := ha x hx
        exact show ⟪y, x⟫ = 0 by simp [hm, h]
    exact hy (inner_self_eq_zero.mp (@this y (by simp [hs])))
  have hd1 : 1 ≤ |(d.val : ℝ)| := by exact_mod_cast (show 1 ≤ |d.val| by have := abs_pos.mpr hd0; omega)
  have hd2 : (d.val : ℝ) ≠ 0 := by exact_mod_cast hd0
  refine ⟨(d.val : ℝ)⁻¹ • y, ?_, ?_, z, z.property, by
    rw [real_inner_smul_left, hz, inv_mul_cancel₀ hd2]⟩
  · intro x hx
    obtain ⟨m, hm⟩ := ha x hx
    exact ⟨m, by rw [real_inner_smul_left, hm]; field_simp⟩
  · rw [norm_smul, norm_inv, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hd1)

open Submodule

variable {n : ℕ} {h : ℝ} {Γ : Submodule ℤ E} {x : E}

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
private theorem short_sq (hh : 0 < h) {w : E} (hw : ‖w‖ ≤ h) :
    ‖w‖^2 ≤ (↑(n+1 : ℕ):ℝ) * h^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) hw _).trans
    (le_mul_of_one_le_left (by positivity) (by simp))

omit [FiniteDimensional ℝ E] in
private theorem combine (hh : 0 < h) {w : E} (hw : w ≠ 0)
    (ho : ‖(ℝ ∙ w)ᗮ.orthogonalProjectionOnto x‖^2 * h^2 ≤ (n:ℝ)^3)
    (hi : |⟪w, x⟫| * h ≤ (n+1) * ‖w‖) :
    ‖x‖^2 * h^2 ≤ (↑(n+1 : ℕ):ℝ)^3 := by
  have hpos := norm_pos_iff.mpr hw
  have hl : ‖(ℝ ∙ w).orthogonalProjectionOnto x‖ * h ≤ n + 1 := by
    change ‖(ℝ ∙ w).starProjection x‖ * h ≤ _
    rw [starProjection_singleton, RCLike.ofReal_real_eq_id, norm_smul,
      Real.norm_eq_abs, abs_div, id_eq, abs_of_pos (sq_pos_of_pos hpos)]
    field_simp
    rwa [mul_comm ‖w‖]
  rw [norm_sq_eq_add_norm_sq_projection x (ℝ ∙ w), add_mul, ← mul_pow]
  refine (add_le_add (pow_le_pow_left₀ (by positivity) hl _) ho).trans ?_
  push_cast
  nlinarith

private theorem near_small {r : ℝ} (hn : Near r) (hb : |r| ≤ 1/2) : |r| ≤ 1/8 := by
  obtain ⟨m, hm⟩ := hn
  have h : |m| < 1 := by
    have : |(m:ℝ)| < 1 := by rw [abs_le] at hb hm; rw [abs_lt]; constructor <;> linarith
    exact_mod_cast this
  have hm0 : m = 0 := by rw [abs_lt] at h; omega
  simpa [hm0] using hm
-- If the group contains a short segment, project along it.
-- The projection step also handles the case of deficient span.
private theorem project (hh : 0 < h) (ih : Claim h n) (hn : finrank ℝ E = n+1)
    (hx : Hyp (n+1) h Γ x) {w : E} (hw : w ≠ 0)
    (he : (w ∈ Γ ∧ ‖w‖ * h ≤ 2 * (n+1)) ∨ (∀ z ∈ Γ, ⟪w, z⟫ = 0)) :
    ∃ z ∈ Γ, ‖x-z‖^2 * h^2 ≤ (↑(n+1 : ℕ):ℝ)^3 := by
  have hpos := norm_pos_iff.mpr hw
  have : Fact (finrank ℝ E = n+1) := ⟨hn⟩
  let W := (ℝ ∙ w)ᗮ
  let P := W.orthogonalProjectionOnto
  let Λ := Γ.map (P.toLinearMap.restrictScalars ℤ)
  have h₁ : Hyp n h Λ (P x) := by
    intro u hu hn
    rw [inner_orthogonalProjectionOnto_eq_of_mem_left]
    apply hx u.val _ (hn.trans (by gcongr; omega))
    intro z hz
    rw [← inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hu _ ⟨_, hz, rfl⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hb⟩ := ih (finrank_orthogonal_span_singleton hw) _ _ h₁
  change ‖P x - P z‖^2 * _ ≤ _ at hb
  rcases he with ⟨hwΓ, hwh⟩ | he
  · let r := ⟪w, x-z⟫ / ‖w‖^2
    refine ⟨_, Γ.add_mem hz (Γ.smul_mem (round r) hwΓ), combine hh hw ?_ ?_⟩
    · rwa [map_sub, map_add, map_zsmul,
        orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
    · have hr : r * ‖w‖^2 = ⟪w, x-z⟫ := div_mul_cancel₀ _ (by positivity)
      rw [← sub_sub, inner_sub_right, ← hr, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right,
        real_inner_self_eq_norm_sq, ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖w‖)]
      calc
        _ = |r - (round r : ℝ)| * (‖w‖ * h) * ‖w‖ := by ring
        _ ≤ 1/2 * (2 * (n+1)) * ‖w‖ := by gcongr; exact abs_sub_round r
        _ = _ := by ring
  · refine ⟨_, hz, combine hh hw (by rwa [map_sub]) ?_⟩
    rw [inner_sub_right, he _ hz, sub_zero]
    refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg _) (by simp))
    by_contra! hbig
    have hne : ⟪w, x⟫ ≠ 0 := by intro h; rw [h, abs_zero, zero_mul] at hbig; exact hpos.asymm hbig
    let t := 1/2 / ⟪w, x⟫
    have hd : Dual Γ (t • w) := fun u hu =>
      ⟨0, by rw [real_inner_smul_left, he _ hu, mul_zero, Int.cast_zero]⟩
    have hs : ‖t • w‖ ≤ h := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      field_simp
      linarith
    have hnear := hx _ hd (short_sq hh hs)
    rw [real_inner_smul_left, div_mul_cancel₀ _ hne] at hnear
    have := near_small hnear (by norm_num)
    norm_num at this

-- A short dual normal. Once the small residue is chosen, testing
-- multiples makes the transverse error small on the primal scale too.
omit [FiniteDimensional ℝ E] in
private theorem residue (hh : 0 < h) (hx : Hyp (n+1) h Γ x)
    {w : E} (hw : Dual Γ w) (hd : |⟪w, x⟫| ≤ 1/8) :
    |⟪w, x⟫| * h ≤ ‖w‖ := by
  by_contra! hbig
  have hd0 : 0 < |⟪w, x⟫| := pos_of_mul_pos_left ((norm_nonneg _).trans_lt hbig) hh.le
  let m := ⌈1/4 / |⟪w, x⟫|⌉
  have hm : 1/4 ≤ m * |⟪w, x⟫| := (div_le_iff₀ hd0).mp (Int.le_ceil _)
  have hm' : m * |⟪w, x⟫| ≤ 1/2 := by
    have : ((m:ℝ)-1) * |⟪w, x⟫| < 1/4 :=
      (lt_div_iff₀ hd0).mp (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _))
    linarith
  have hm0 : 0 < (m:ℝ) := pos_of_mul_pos_left (by linarith : 0 < m * |⟪w, x⟫|) hd0.le
  have hd : Dual Γ ((m:ℝ) • w) := by
    intro z hz
    obtain ⟨k, hk⟩ := hw z hz
    use m*k
    rw [real_inner_smul_left, hk, Int.cast_mul]
  have hs : ‖(m:ℝ) • w‖ ≤ h := by
    rw [norm_smul, Real.norm_of_nonneg hm0.le]
    linarith [mul_le_mul_of_nonneg_left hbig.le hm0.le,
      mul_le_mul_of_nonneg_right hm' hh.le]
  have hb := near_small (hx _ hd (short_sq hh hs))
  rw [real_inner_smul_left, abs_mul, abs_of_pos hm0] at hb
  linarith [hb hm']

-- Interpolate on an edge in the dual group; the allowed errors are
-- small enough that there is no ambiguity modulo 1.
private theorem interpolate {t a d : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hd : |d| ≤ 1/8) (h₁ : Near (a + t*d)) (h₂ : Near (a + (t-1)*d)) : Near a := by
  obtain ⟨m, hm⟩ := h₁
  have hk : |a+(t-1)*d-m| ≤ 1/8 := near_small (by
      obtain ⟨k, hk⟩ := h₂
      exact ⟨k-m, by rwa [Int.cast_sub, sub_sub_sub_cancel_right]⟩)
    (by rw [abs_le] at *; constructor <;> linarith)
  use m
  rcases le_total d 0 with h|h <;> rw [abs_le] at * <;>
    constructor <;> nlinarith

omit [FiniteDimensional ℝ E] in
private theorem restrict (hx : Hyp (n+1) h Γ x)
    {w z : E} (hw : Dual Γ w) (hs : ‖w‖ ≤ h) (hd : |⟪w, x⟫| ≤ 1/8)
    (hz : z ∈ Γ) (ho : ⟪w, z⟫ = 1) :
    let W := (ℝ ∙ w)ᗮ
    Hyp n h (Γ.comap (W.subtype.restrictScalars ℤ)) (W.orthogonalProjectionOnto x) := by
  intro W u hu hn
  have step (s : ℝ) (k : ℤ) (hk : ⟪(u:E), z⟫ + s = k) (hs' : |s| ≤ 1) :
      Near (⟪(u:E), x⟫ + s*⟪w, x⟫) := by
    rw [← real_inner_smul_left, ← inner_add_left]
    apply hx
    · intro v hv
      obtain ⟨m, hm⟩ := hw v hv
      have hv' : v - m • z ∈ W := mem_orthogonal_singleton_iff_inner_right.mpr (by
        rw [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hm, ho]
        ring)
      obtain ⟨l, hl⟩ := hu ⟨_, hv'⟩ (Γ.sub_mem hv (Γ.smul_mem m hz))
      change ⟪(u:E), v - m • z⟫ = _ at hl
      rw [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right] at hl
      use l + k*m
      rw [inner_add_left, real_inner_smul_left, hm, Int.cast_add, Int.cast_mul, ← hl, ← hk]
      ring
    · have hsw : ‖s • w‖ ≤ h := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs').trans hs
      have : ⟪w, (u:E)⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.mp u.property
      rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm w, this,
        mul_zero, mul_zero, add_zero, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add hn (pow_le_pow_left₀ (norm_nonneg _) hsw 2)
  let k := ⌈⟪(u:E), z⟫⌉
  let t := k - ⟪(u:E), z⟫
  have ht : 0 ≤ t := sub_nonneg.mpr (Int.le_ceil _)
  have ht' : t ≤ 1 := sub_le_iff_le_add'.mpr (Int.ceil_lt_add_one _).le
  rw [inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact interpolate ht ht' hd
    (step _ k (by dsimp [t] <;> ring) (by rwa [abs_of_nonneg ht]))
    (step _ (k-1) (by dsimp [t]; push_cast <;> ring) (by rw [abs_le]; constructor <;> linarith))

private theorem main (hh : 0 < h) (N : ℕ) : Claim h N := by
  induction N with
  | zero =>
      intro E _ _ _ hn Γ x hx
      have : Subsingleton E := Module.finrank_zero_iff.mp hn
      exact ⟨0, Γ.zero_mem, by simp [Subsingleton.elim x 0]⟩
  | succ n ih =>
      intro E _ _ _ hn Γ x hx
      have : Fact (finrank ℝ E = n+1) := ⟨hn⟩
      have : Nontrivial E := Module.finrank_pos_iff.mp (by rw [hn]; omega)
      by_cases hopen : Submodule.span ℝ (Γ : Set E) ≠ ⊤
      · have horth := mt orthogonal_eq_bot_iff.mp hopen
        obtain ⟨w, hw, hw0⟩ := exists_mem_ne_zero_of_ne_bot horth
        exact project hh ih hn hx hw0 (.inr fun z hz => by
          rw [real_inner_comm]; exact hw z (subset_span hz))
      rw [not_ne_iff] at hopen
      by_cases hΓ : ∀ u ∈ Γ, u ≠ 0 → 2 * finrank ℝ E < ‖u‖ * h
      swap
      · push Not at hΓ
        obtain ⟨u, hu, hu0, hs⟩ := hΓ
        exact project hh ih hn hx hu0 (.inl ⟨hu, by simpa [hn] using hs⟩)
      obtain ⟨y, hd, hy, hys⟩ := short_dual Γ hopen hh hΓ
      obtain ⟨w, hw, hws, z, hz, ho⟩ := primitive Γ hopen hd hy
      have hw0 : w ≠ 0 := by rintro rfl; simp at ho
      have hs := hws.trans hys
      obtain ⟨m, hm⟩ := hx w hw (short_sq hh hs)
      let x' := x - m • z
      have hd : |⟪w, x'⟫| ≤ 1/8 := by
        dsimp [x']
        rwa [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, ho, mul_one]
      have hx' : Hyp (n+1) h Γ x' := by
        intro u hu hs
        obtain ⟨k, hk⟩ := hx _ hu hs
        obtain ⟨l, hl⟩ := hu _ (Γ.smul_mem m hz)
        exact ⟨k-l, by dsimp [x']; rwa [inner_sub_right, hl, Int.cast_sub,
          sub_sub_sub_cancel_right]⟩
      obtain ⟨u, hu, hb⟩ := ih (finrank_orthogonal_span_singleton hw0) _ _
        (restrict hx' hw hs hd hz ho)
      refine ⟨m • z + (u:E), Γ.add_mem (Γ.smul_mem m hz) hu, ?_⟩
      rw [← sub_sub]
      apply combine hh hw0
      · rwa [map_sub, orthogonalProjectionOnto_mem_subspace_eq_self]
      · rw [inner_sub_right, mem_orthogonal_singleton_iff_inner_right.mp u.property, sub_zero]
        exact (residue hh hx' hw hd).trans (le_mul_of_one_le_left (norm_nonneg _) (by simp))

private theorem euclidean (Γ : Submodule ℤ E) (x : E) (H : ℝ) (hH : 0 < H)
    (hx : ∀ y, ‖y‖ ≤ H → Dual Γ y → Near ⟪y, x⟫) :
    ∃ z ∈ Γ, ‖z-x‖ ≤ (finrank ℝ E : ℝ)^2 / H := by
  cases subsingleton_or_nontrivial E
  · exact ⟨0, Γ.zero_mem, by rw [Subsingleton.elim x 0, sub_zero, norm_zero]; positivity⟩
  let n : ℝ := finrank ℝ E
  have hn : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  let h := H / √n
  have he : n * h^2 = H^2 := by
    rw [div_pow, sq_sqrt hn.le]
    field_simp
  have hx' : Hyp (finrank ℝ E) h Γ x := fun y hd hs =>
    hx y ((sq_le_sq₀ (norm_nonneg _) hH.le).mp (hs.trans_eq he)) hd
  obtain ⟨z, hz, hs⟩ := main (by positivity : 0 < h) _ rfl Γ x hx'
  refine ⟨z, hz, ?_⟩
  change ‖z-x‖ ≤ n^2 / H
  rw [norm_sub_rev, le_div_iff₀ hH, ← sq_le_sq₀ (by positivity) (by positivity),
    mul_pow, ← he]
  change _ ≤ n^3 at hs
  linear_combination n * hs

private theorem ellipsoid {F : Type} [AddCommGroup F] [Module ℝ F]
    (T : E →ₗ[ℝ] F) (hs : Function.Surjective T)
    (Γ : Submodule ℤ F) (x : F) (H : ℝ) (hH : 0 < H)
    (hx : ∀ f : Module.Dual ℝ F, (∀ u, f (T u) ≤ H * ‖u‖) →
      (∀ z ∈ Γ, ∃ n : ℤ, f z = n) → Near (f x)) :
    ∃ u, x - T u ∈ Γ ∧ ‖u‖ ≤ (finrank ℝ F : ℝ)^2 / H := by
  let W := T.kerᗮ
  let P := W.orthogonalProjectionOnto
  let S := T.domRestrict W
  have hp (u : E) : S (P u) = T u := by
    have h : u - W.starProjection u ∈ Wᗮ := sub_starProjection_mem_orthogonal u
    rw [orthogonal_orthogonal] at h
    exact (sub_eq_zero.mp (by rw [← map_sub]; exact h) : T u = T (P u)).symm
  have hb : Function.Bijective S := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun w hw => Subtype.ext ?_, ?_⟩
    · exact inner_self_eq_zero.mp (w.property w hw)
    · intro z
      obtain ⟨u, rfl⟩ := hs z
      exact ⟨_, hp u⟩
  let e := (LinearEquiv.ofBijective _ hb).symm
  let Λ := Γ.comap (S.restrictScalars ℤ)
  have he (z : F) : S (e z) = z := e.symm_apply_apply z
  obtain ⟨w, hw, hd⟩ := euclidean Λ (e x) H hH (fun y hy hd => by
    apply hx ((innerₛₗ ℝ y).comp e.toLinearMap)
    · intro u
      change ⟪y, e (T u)⟫ ≤ _
      rw [show e (T u) = P u from hb.1 ((he _).trans (hp u).symm),
        inner_orthogonalProjectionOnto_eq_of_mem_left]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
    · intro z hz
      exact hd _ (show S (e z) ∈ Γ by rwa [he]))
  refine ⟨((e x - w : W) : E), ?_, ?_⟩
  · change x - S (e x - w) ∈ Γ
    rw [map_sub, he, sub_sub_cancel]
    exact hw
  · change ‖e x - w‖ ≤ _
    rwa [e.finrank_eq, norm_sub_rev]

variable {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem dual_dot {K : Type} [Field K] (f : Module.Dual K (ι → K)) (z : ι → K) :
    (fun i => f (Pi.single i 1)) ⬝ᵥ z = f z := by
  have h : ∑ i, z i • Pi.single i (1:K) = z := by ext; simp [Pi.single_apply]
  simpa only [map_sum, map_smul, dotProduct, smul_eq_mul, mul_comm] using congrArg f h

open WithLp

private theorem sup_norm (Γ : Submodule ℤ (ι → ℝ)) (x : ι → ℝ) (H : ℝ) (hH : 0 < H)
    (hx : ∀ y : ι → ℝ, (∀ i, |y i| ≤ H) →
      (∀ z ∈ Γ, ∃ n : ℤ, y ⬝ᵥ z = n) → Near (y ⬝ᵥ x)) :
    ∃ z ∈ Γ, ‖z - x‖ ≤ (Fintype.card ι : ℝ)^2 / H := by
  let Λ := Γ.comap ((WithLp.linearEquiv 2 ℝ _).toLinearMap.restrictScalars ℤ)
  have he (y : EuclideanSpace ℝ ι) (z : ι → ℝ) : ⟪y, toLp 2 z⟫ = y.ofLp ⬝ᵥ z := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  obtain ⟨w, hw, hd⟩ := euclidean Λ (toLp 2 x) H hH (fun y hy hd => by
    rw [he]
    apply hx _ (fun i => (PiLp.norm_apply_le _ _).trans hy)
    intro z hz
    rw [← he]
    exact hd _ hz)
  refine ⟨w.ofLp, hw, ?_⟩
  rw [← finrank_euclideanSpace (𝕜 := ℝ)]
  refine le_trans ?_ hd
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (PiLp.norm_apply_le (w - toLp 2 x))

open Matrix

-- Complex version with Gaussian periods.
private theorem complex_ellipsoid {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (T : F →ₗ[ℂ] (ι → ℂ)) (hs : Function.Surjective T)
    (x : ι → ℂ) (H : ℝ) (hH : 0 < H)
    (hx : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
      (∀ u, ‖p ⬝ᵥ T u‖ ≤ H * ‖u‖) → p ⬝ᵥ x = 0) :
    ∃ u, (∀ i, x i - T u i ∈ gaussian) ∧ ‖u‖ ≤ (2 * Fintype.card ι : ℝ)^2 / H := by
  let Γ := Submodule.pi Set.univ (fun _ : ι => gaussian.toAddSubgroup.toIntSubmodule)
  have hn : (finrank ℝ (ι → ℂ) : ℝ) = 2 * Fintype.card ι := by
    simp [Module.finrank_pi_fintype, mul_comm,
      Module.finrank_eq_card_basis Complex.basisOneI]
  rw [← hn]
  let := InnerProductSpace.rclikeToReal ℂ F
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  apply Exists.imp (fun u h => ⟨fun i => h.1 i trivial, h.2⟩)
    (ellipsoid (T.restrictScalars ℝ) hs Γ x H hH ?_)
  intro f hb hd
  let p := fun i => f.extendRCLike (Pi.single i 1) (𝕜 := ℂ)
  have hp := dual_dot (f.extendRCLike (𝕜 := ℂ))
  rw [← f.re_extendRCLike_apply (𝕜 := ℂ), ← hp, hx p, map_zero]
  · exact ⟨0, by norm_num⟩
  · intro i
    have he : Pi.single i 1 ∈ Γ := by
      intro j _
      change (Pi.single i (1:ℂ) : ι → ℂ) j ∈ gaussian
      rw [Pi.single_apply]
      split
      · exact gaussian.one_mem
      · exact gaussian.zero_mem
    obtain ⟨m, hm⟩ := hd _ he
    obtain ⟨n, hn⟩ := hd (Complex.I • Pi.single i 1) (fun j hj =>
      gaussian.mul_mem I_mem_gaussian (he j hj))
    dsimp [p]
    rw [f.extendRCLike_apply]
    change (↑(f _) : ℂ) - Complex.I * ↑(f (Complex.I • Pi.single i 1)) ∈ _
    rw [hm, hn, Complex.ofReal_intCast, Complex.ofReal_intCast]
    exact gaussian.sub_mem (intCast_mem gaussian _)
      (gaussian.mul_mem I_mem_gaussian (intCast_mem gaussian _))
  · intro u
    rw [hp]
    have ha : ‖f.extendRCLike (T u) (𝕜 := ℂ)‖ ^2 ≤
        H * (‖f.extendRCLike (T u) (𝕜 := ℂ)‖ * ‖u‖) := by
      rw [f.norm_extendRCLike_apply_sq, ← map_smul]
      apply (hb _).trans
      rw [norm_smul, Complex.norm_conj]
    nlinarith [show 0 ≤ H * ‖u‖ by positivity]

private theorem torus (X : Matrix ι κ ℂ) (y : ι → ℂ) (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε)
    (hy : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
      (∀ i, ε * ‖p i‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
      (∀ j, B * ‖(p ᵥ* X) j‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
      p ⬝ᵥ y = 0) :
    ∃ z : κ → ℂ, (∀ j, ‖z j‖ ≤ B) ∧
      ∀ i, ∃ g ∈ gaussian, ‖y i - (X *ᵥ z) i - g‖ ≤ ε := by
  let F := EuclideanSpace ℂ (ι ⊕ κ)
  let L : F →ₗ[ℂ] (ι → ℂ) := ⟨⟨fun u i => u (.inl i), by intros; rfl⟩, by intros; rfl⟩
  let R : F →ₗ[ℂ] (κ → ℂ) := ⟨⟨fun u i => u (.inr i), by intros; rfl⟩, by intros; rfl⟩
  let T := (ε : ℂ) • L + X.mulVecLin.comp ((B : ℂ) • R)
  have ht (u : F) : T u = (ε : ℂ) • L u + X *ᵥ ((B : ℂ) • R u) := rfl
  have hs : Function.Surjective T := by
    intro v
    refine ⟨toLp 2 (Sum.elim ((ε : ℂ)⁻¹ • v) 0), ?_⟩
    change (ε : ℂ) • (ε : ℂ)⁻¹ • v + X *ᵥ ((B : ℂ) • 0) = v
    rw [smul_inv_smul₀ (by exact_mod_cast hε.ne'), smul_zero, mulVec_zero, add_zero]
  let H := 100 * ((Fintype.card ι : ℝ)+1)^3
  have hH : 0 < H := by positivity
  obtain ⟨u, hu, hd⟩ := complex_ellipsoid T hs y H hH (by
    intro p hp hb
    apply hy p hp
    · intro i
      let v : F := PiLp.single 2 (.inl i) 1
      have hl : L v = Pi.single i 1 := by
        funext j
        change v (.inl j) = _
        simp [v, PiLp.single_apply, Pi.single_apply]
      have hr : R v = 0 := by
        funext j
        change v (.inr j) = 0
        simp [v]
      specialize hb v
      rw [show ‖v‖ = 1 by rw [PiLp.norm_single, norm_one], mul_one] at hb
      simpa only [ht, hl, hr, smul_zero, mulVec_zero, add_zero, dotProduct_smul,
        dotProduct_single, mul_one, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le] using hb
    · intro j
      let v : F := PiLp.single 2 (.inr j) 1
      have hl : L v = 0 := by
        funext i
        change v (.inl i) = 0
        simp [v]
      have hr : R v = Pi.single j 1 := by
        funext i
        change v (.inr i) = _
        simp [v, PiLp.single_apply, Pi.single_apply]
      specialize hb v
      rw [show ‖v‖ = 1 by rw [PiLp.norm_single, norm_one], mul_one] at hb
      simpa only [ht, hl, hr, smul_zero, zero_add, dotProduct_mulVec, dotProduct_smul,
        dotProduct_single, mul_one, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB.le] using hb)
  have hd' : ‖u‖ ≤ 1 := by
    refine hd.trans ((div_le_one hH).mpr ?_)
    dsimp [H]
    nlinarith [show (0:ℝ) ≤ (Fintype.card ι : ℝ)^3 by positivity]
  refine ⟨(B : ℂ) • R u, fun j => ?_, fun i => ⟨_, hu i, ?_⟩⟩
  · rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB.le]
    exact mul_le_of_le_one_right hB.le ((PiLp.norm_apply_le u (.inr j)).trans hd')
  · rw [ht, Pi.add_apply, sub_sub_sub_cancel_left, add_sub_cancel_right, Pi.smul_apply,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    exact mul_le_of_le_one_right hε.le ((PiLp.norm_apply_le u (.inl i)).trans hd')

end TransferProof

theorem TransferLaws.assemblyStep : TransferLaws where
  euclidean := TransferProof.euclidean
  real := TransferProof.sup_norm
  torus := TransferProof.torus

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Arith_Place_Budget
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instMembershipPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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
-- module Solutions.OAIQ847CP.Transcendence_Shared_MvPolynomial_Coefficient
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficient extraction in multi-index order -/

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

theorem coeff_sub_apply {T : Type*} [CommRing T] (m : σ →₀ ℕ)
    (p q : MvPolynomial σ T) : coeff m (p - q) = coeff m p - coeff m q := by
  rw [sub_eq_add_neg, coeff_add_apply, coeff_neg_apply, ← sub_eq_add_neg]

theorem coeff_map_apply {T : Type*} [CommSemiring T] (f : R →+* T)
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) : coeff m (map f p) = f (coeff m p) :=
  coeff_map f p m

theorem coeff_C_apply [DecidableEq σ] (m : σ →₀ ℕ) (a : R) :
  coeff m (C a : MvPolynomial σ R) = if 0 = m then a else 0 :=
  coeff_C m a

theorem coeff_C_mul_apply (m : σ →₀ ℕ) (a : R) (p : MvPolynomial σ R) :
    coeff m (C a * p) = a * coeff m p :=
  coeff_C_mul m a p

theorem coeff_X_mul_apply [DecidableEq σ] (m : σ →₀ ℕ) (i : σ)
    (p : MvPolynomial σ R) :
    coeff m (X i * p) = if i ∈ m.support then coeff (m - Finsupp.single i 1) p else 0 :=
  coeff_X_mul' m i p

end MvPolynomial
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_MvPolynomial_Norm
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# ℓ¹ norm of a multivariate polynomial

* `open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm` puts the norm `∑ d, ‖coeff d p‖` on polynomials
  over a (semi)normed commutative ring.
* `MvPolynomial.l1 v r` is the ring seminorm `∑ d, v (coeff d p) * r^d` for any seminorm `v`
  on coefficients and nonnegative polyradius `r`.

Tip: when using nested polynomial rings, `set_option maxSynthPendingDepth 4` (or larger as
needed) helps avoid mysterious unification failures from nested typeclass synthesis
(polynomial types have instance parameters).
-/

section

noncomputable section

open scoped NNReal

namespace MvPolynomial

variable {σ R : Type*}

section Radius

variable (r : σ → ℝ≥0)

lemma radiusWeight_const (c : ℝ≥0) (d : σ →₀ ℕ) :
    radiusWeight (fun _ => c) d = (c : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..

end Radius

end MvPolynomial

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm

open MvPolynomial

variable {σ R : Type*}

variable [SeminormedCommRing R]

scoped instance instNormOneClassMvPolynomial_solutions [NormOneClass R] : NormOneClass (MvPolynomial σ R) where
  norm_one := (norm_C (σ := σ) (1 : R)).trans norm_one

end OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace MvPolynomial

/-! ## Norm bounds for evaluation. -/

variable {σ τ R S : Type*}

section Weighted

variable [CommRing R] [CommRing S]
  {F G : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  [FunLike G S ℝ] [RingSeminormClass G S ℝ]
  {v : F} {w : G}

/-- Evaluation is bounded by the ℓ¹ seminorm at any polyradius bounding images of variables.
Does not require the given seminorms to be normalized. -/
lemma eval₂Hom_le_l1 {φ : R →+* S} {x : σ → S} {r : σ → ℝ≥0}
    (hφ : ∀ a, w (φ a) ≤ v a) (hx : ∀ i, w (x i) ≤ r i)
    (p : MvPolynomial σ R) : w (eval₂Hom φ x p) ≤ l1 v r p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  suffices ∀ (d : σ →₀ ℕ) a, w (eval₂Hom φ x (monomial d a)) ≤ v a * radiusWeight r d from
    this d _
  intro e a
  induction e using Finsupp.induction₂ with
  | zero =>
    change w (eval₂Hom φ x (C a)) ≤ _
    rw [eval₂Hom_C, radiusWeight_zero, mul_one]
    exact hφ a
  | add_single i n e _ hn ih =>
    rw [monomial_add_single, map_mul, map_pow, eval₂Hom_X', radiusWeight_add,
      radiusWeight_single, ← mul_assoc]
    refine (map_mul_le_mul ..).trans (mul_le_mul ih ?_ (apply_nonneg w _) ?_)
    · exact (map_pow_le_pow w _ hn).trans (pow_le_pow_left₀ (apply_nonneg w _) (hx i) n)
    · exact mul_nonneg (apply_nonneg v _) (radiusWeight_nonneg ..)

lemma l1_bind₁_le {x : σ → MvPolynomial τ R} {r : σ → ℝ≥0} {r' : τ → ℝ≥0}
    (hx : ∀ i, l1 v r' (x i) ≤ r i) (p : MvPolynomial σ R) :
    l1 v r' (bind₁ x p) ≤ l1 v r p :=
  eval₂Hom_le_l1 (φ := C) (fun _ => (l1_C ..).le) hx p

lemma l1_le_of_radiusWeight_le (v : F) {r : σ → ℝ≥0} {A : ℝ} {p : MvPolynomial σ R}
    (h : ∀ d ∈ p.support, radiusWeight r d ≤ A) :
    l1 v r p ≤ l1 v 1 p * A := by
  rw [l1_apply, l1_apply_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d hd) (apply_nonneg v _)

lemma l1_le_of_coeff_le (r : σ → ℝ≥0) {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, v (coeff d p) ≤ w (coeff d q)) :
    l1 v r p ≤ l1 w r q := by
  classical
  rw [l1_apply_of_support_subset _ _ (s := p.support ∪ q.support) Finset.subset_union_left,
      l1_apply_of_support_subset _ _ Finset.subset_union_right]
  exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (h d) (radiusWeight_nonneg ..)

lemma l1_map (r : σ → ℝ≥0) {φ : R →+* S} (h : ∀ a, w (φ a) = v a)
    (p : MvPolynomial σ R) : l1 w r (map φ p) = l1 v r p := by
  rw [l1_apply_of_support_subset _ _ (support_map_subset ..), l1_apply]
  simp_rw [coeff_map_apply, h]

lemma radiusWeight_mapDomain (r : τ → ℝ≥0) (f : σ → τ) (d : σ →₀ ℕ) :
    radiusWeight r (d.mapDomain f) = radiusWeight (r ∘ f) d :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ => pow_add _)

lemma l1_rename_le (v : F) (r : τ → ℝ≥0) (f : σ → τ) (p : MvPolynomial σ R) :
    l1 v r (rename f p) ≤ l1 v (r ∘ f) p := by
  conv_lhs => rw [p.as_sum, map_sum]
  rw [l1_apply v (r ∘ f)]
  refine (map_sum_le_sum ..).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial, l1_monomial, radiusWeight_mapDomain]

end Weighted

variable [SeminormedCommRing R] [SeminormedCommRing S]

lemma norm_le_of_coeff_le {p : MvPolynomial σ R} {q : MvPolynomial σ S}
    (h : ∀ d, ‖coeff d p‖ ≤ ‖coeff d q‖) : ‖p‖ ≤ ‖q‖ := by
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_le_of_coeff_le _ h

lemma norm_map {φ : R →+* S} (h : ∀ a, ‖φ a‖ = ‖a‖) (p : MvPolynomial σ R) :
    ‖map φ p‖ = ‖p‖ := by
  rw [norm_eq_l1, norm_eq_l1]
  exact l1_map _ h p

lemma norm_rename_le (f : σ → τ) (p : MvPolynomial σ R) : ‖rename f p‖ ≤ ‖p‖ :=
  l1_rename_le (SeminormedRing.toRingSeminorm R) 1 f p

variable {B : ℝ}

lemma norm_eval₂Hom_le {φ : R →+* S} {x : σ → S}
    (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval₂Hom φ x p‖ ≤ ‖p‖ :=
  eval₂Hom_le_l1 (v := SeminormedRing.toRingSeminorm R) (w := SeminormedRing.toRingSeminorm S)
    (r := 1) hφ hx p

lemma norm_eval_le {x : σ → R} (hx : ∀ i, ‖x i‖ ≤ 1) (p : MvPolynomial σ R) :
    ‖eval x p‖ ≤ ‖p‖ :=
  norm_eval₂Hom_le (φ := RingHom.id R) (fun _ => le_rfl) hx p

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Boost_Approx
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Arithmetic deformation interface

Paper 6 bridge-to-boost interface. Arrays (tensor coordinates) are here treated simply
as families of polynomials. The high prediction `D` and low models `X` are in *base*
coordinates, i.e. after the respective changes of variables to the common base.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Boost

open MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {I τ V : Type*}

variable {views : (qbar →+* ℂ) → τ → Prop} {model : τ → (I → MvPolynomial V ℂ) → Prop}
  {h p : ℝ}

theorem ArithApprox.weaken {h' p' : ℝ} {D d H}
    (ha : ArithApprox views model h p D d H) (hh : h ≤ h') (hp : p' ≤ p) :
    ArithApprox views model h' p' D d H where
  ne := ha.ne
  integral_den := ha.integral_den
  house_den σ := (ha.house_den σ).trans (Real.exp_le_exp.mpr hh)
  integral := ha.integral
  house σ i := (ha.house σ i).trans (Real.exp_le_exp.mpr hh)
  high i := (ha.high i).trans (Real.exp_le_exp.mpr (neg_le_neg hp))
  low σ t hv := by
    obtain ⟨X, hm, he⟩ := ha.low σ t hv
    exact ⟨X, hm, fun i => (he i).trans (Real.exp_le_exp.mpr (neg_le_neg hp))⟩

theorem Deform.weaken {h' p' : ℝ} {T}
    (ha : Deform views model h p T) (hh : h ≤ h') (hp : p' ≤ p) :
    Deform views model h' p' T := by
  obtain ⟨D, h0, ha⟩ := ha
  refine ⟨D, h0, fun z hz => ?_⟩
  obtain ⟨d, H, hH⟩ := ha z hz
  exact ⟨_, _, hH.weaken hh hp⟩

section Affine

variable [Fintype I] {J : Type*} {model' : τ → (J → MvPolynomial V ℂ) → Prop} {g : ℝ}

private theorem error_affine (a : I → ℂ) (b : ℂ) (hb : ‖b‖ + ∑ i, ‖a i‖ ≤ Real.exp g)
    {X Y : I → MvPolynomial V ℂ} (hxy : ∀ i, ‖X i - Y i‖ ≤ Real.exp (-p)) :
    ‖(C b + ∑ i, C (a i) * X i) - (C b + ∑ i, C (a i) * Y i)‖ ≤ Real.exp (-(p - g)) := by
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, neg_sub, sub_eq_add_neg,
    Real.exp_add]
  have ha : ∑ i, ‖a i‖ ≤ Real.exp g := (le_add_of_nonneg_left (norm_nonneg b)).trans hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)
  rw [Finset.sum_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub]
  refine (norm_mul_le ..).trans ?_
  rw [norm_C]
  exact mul_le_mul_of_nonneg_left (hxy i) (norm_nonneg _)

private theorem house_affine (a : I → ℂ) (b : ℂ)
    (hb : ‖b‖ + ∑ i, ‖a i‖ ≤ Real.exp g) (hh : 0 ≤ h)
    {X : I → MvPolynomial V ℂ} (hx : ∀ i, ‖X i‖ ≤ Real.exp h) :
    ‖C b + ∑ i, C (a i) * X i‖ ≤ Real.exp (h + g) := by
  rw [add_comm h, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)
  rw [add_mul, Finset.sum_mul]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [norm_C]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp hh)
  · refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_mul_le ..).trans ?_
    rw [norm_C]
    exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)

theorem ArithApprox.affine {D d H}
    (ha : ArithApprox views model h p D d H)
    (a : J → I → qbar) (b : J → qbar)
    (hh : 0 ≤ h) (hg : 0 ≤ g)
    (hai : ∀ j i, IsIntegral ℤ (a j i)) (hbi : ∀ j, IsIntegral ℤ (b j))
    (hsize : ∀ (σ : qbar →+* ℂ) j, ‖σ (b j)‖ + ∑ i, ‖σ (a j i)‖ ≤ Real.exp g)
    (hmodel : ∀ σ t, views σ t → ∀ X, model t X →
      model' t (fun j => C (σ (b j)) + ∑ i, C (σ (a j i)) * X i)) :
    ArithApprox views model' (h + g) (p - g)
      (fun j => C (algebraMap qbar ℂ (b j)) + ∑ i, C (algebraMap qbar ℂ (a j i)) * D i) d
      (fun j => C (b j) + ∑ i, C (a j i) * H i) where
  ne := ha.ne
  integral_den := ha.integral_den
  house_den σ := (ha.house_den σ).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right hg))
  integral j c := by
    classical
    rw [coeff_add_apply, coeff_C_apply, coeff_sum_apply, mul_add, Finset.mul_sum]
    apply IsIntegral.add
    · split
      · exact ha.integral_den.mul (hbi j)
      · rw [mul_zero]; exact isIntegral_zero
    · refine IsIntegral.sum _ fun i _ => ?_
      rw [coeff_C_mul_apply, mul_left_comm]
      exact (hai j i).mul (ha.integral i c)
  house σ j := by
    simp only [map_add, map_sum, map_mul, map_C]
    exact house_affine _ _ (hsize σ j) hh (ha.house σ)
  high j := by
    simp only [map_add, map_sum, map_mul, map_C]
    exact error_affine _ _ (hsize _ j) ha.high
  low σ t hv := by
    obtain ⟨X, hm, he⟩ := ha.low σ t hv
    refine ⟨_, hmodel σ t hv X hm, fun j => ?_⟩
    simp only [map_add, map_sum, map_mul, map_C]
    exact error_affine _ _ (hsize σ j) he

/-- Transport deformation by a controlled integral affine map. -/
theorem Deform.affine {T} (ha : Deform views model h p T)
    (a : J → I → qbar) (b : J → qbar)
    (hh : 0 ≤ h) (hg : 0 ≤ g)
    (hai : ∀ j i, IsIntegral ℤ (a j i)) (hbi : ∀ j, IsIntegral ℤ (b j))
    (hsize : ∀ (σ : qbar →+* ℂ) j, ‖σ (b j)‖ + ∑ i, ‖σ (a j i)‖ ≤ Real.exp g)
    (hmodel : ∀ σ t, views σ t → ∀ X, model t X →
      model' t (fun j => C (σ (b j)) + ∑ i, C (σ (a j i)) * X i)) :
    Deform views model' (h + g) (p - g)
      (fun j => C (algebraMap qbar ℂ (b j)) + ∑ i, C (algebraMap qbar ℂ (a j i)) * T i) := by
  obtain ⟨D, h0, hD⟩ := ha
  refine ⟨fun j => Polynomial.C (C (algebraMap qbar ℂ (b j))) +
    ∑ i, Polynomial.C (C (algebraMap qbar ℂ (a j i))) * D i, ?_, ?_⟩
  · simp [Polynomial.eval_finsetSum, h0]
  · intro z hz
    obtain ⟨d, H, ha⟩ := hD z hz
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_mul]
    exact ⟨_, _, ha.affine a b hh hg hai hbi hsize hmodel⟩

end Affine

end OAI.NumberTheory.Transcendence.CurvePeriods.Boost
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Core_Pace
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pace of asymptotics in the Sharp proof

Parameters from §i7 'Scales and order of limits' of Paper 6. The asymptotics
are for `L` tending to infinity, then along the `fast L` filter of compatible
data, called Paces. This just takes sample scales increasing sufficiently
fast (but not according to any particular formula), and requires divisibility
to avoid rounding lengths.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Pace

namespace Pace
open Filter

theorem tendsto_T (L : ℕ) : Tendsto T (fast L) atTop :=
  tendsto_comap

variable {L : ℕ} (p : Pace L)

theorem w_pos (i : Samples L) : 0 < p.w i :=
  (pow_pos p.T_pos _).trans_le (p.w_lb i)

theorem m_pos (L : ℕ) : 0 < m L :=
  pow_pos (by decide : 0 < (2 : ℕ)) _

instance instNeZeroNatM : NeZero (m L) := ⟨(m_pos L).ne'⟩

theorem N_lb : p.T^20 ≤ p.N := by
  rw [show 20 = 10+10 from rfl, pow_add]
  exact (Nat.mul_le_mul (p.w_lb 0) (p.D_lb 0)).trans_eq (p.N_eq 0)

theorem N_pos : 0 < p.N :=
  (pow_pos p.T_pos _).trans_le p.N_lb

end Pace

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_MvPolynomial_Support
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tracking monomials under polynomial substitution

`MvPolynomial.mem_support_bind₁_rel`: Any output monomial lifts to an input monomial to which
it is related, for any relation respecting addition and relating each variable to each
monomial in its image. `mem_support_bind₁_le` and `mem_support_bind₁_eq` specialize to weights.
-/

section

namespace MvPolynomial

variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]

lemma eq_single_of_mem_support_X {i : σ} {e : σ →₀ ℕ}
    (h : e ∈ (X i : MvPolynomial σ R).support) : e = Finsupp.single i 1 :=
  eq_of_mem_support_monomial h

open scoped Pointwise in
lemma mem_support_prod {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∏ i ∈ s, p i).support) :
    ∃ d : ι → σ →₀ ℕ, (∀ i ∈ s, d i ∈ (p i).support) ∧ ∑ i ∈ s, d i = e := by
  classical
  have : e ∈ ∑ i ∈ s, ((p i).support : Set (σ →₀ ℕ)) := by
    induction s using Finset.induction_on generalizing e with
    | empty =>
      rw [Finset.sum_empty, Set.mem_zero]
      rw [Finset.prod_empty] at h
      exact eq_zero_of_mem_support_C (a := (1 : R)) h
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi] at h
      obtain ⟨d, hd, d', hd', rfl⟩ := mem_support_mul h
      rw [Finset.sum_insert hi]
      exact Set.add_mem_add hd (ih hd')
  obtain ⟨d, hd, hsum⟩ := (Set.mem_finsetSum ..).mp this
  exact ⟨d, fun _ => hd, hsum⟩

end MvPolynomial
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Core_Pump
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Variable changes (pumps) in the selected lanes

Variable set `ℓ × σ`: lanes × samples. In a pump step we select lanes by an injection
`e : ι ↪ ℓ`, then apply linear changes of these variables, independently for each sample.
Thus on monomials, the total degree in each selected block, and degrees off the selected
lanes, are preserved (`SameGrade`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open MvPolynomial

variable {ι ℓ σ : Type*} [Fintype ι]

lemma blockDeg_add (e : ι ↪ ℓ) (d d' : ℓ × σ →₀ ℕ) :
    blockDeg e (d + d') = blockDeg e d + blockDeg e d' := by
  ext; simp [blockDeg, Finset.sum_add_distrib]

namespace SameGrade

variable {e : ι ↪ ℓ} {a b c d : ℓ × σ →₀ ℕ}

lemma trans (hab : SameGrade e a b) (hbc : SameGrade e b c) : SameGrade e a c :=
  ⟨fun l hl i => (hab.off l hl i).trans (hbc.off l hl i), hab.block.trans hbc.block⟩

instance instTransFinsuppProdNat : Trans (SameGrade (σ := σ) e) (SameGrade e) (SameGrade e) := ⟨trans⟩

lemma add (hab : SameGrade e a b) (hcd : SameGrade e c d) : SameGrade e (a + c) (b + d) :=
  ⟨fun l hl i => congrArg₂ (·+·) (hab.off l hl i) (hcd.off l hl i),
   by rw [blockDeg_add, blockDeg_add, hab.block, hcd.block]⟩

lemma single (e : ι ↪ ℓ) (j k : ι) (i : σ) (n : ℕ) :
    SameGrade e (Finsupp.single (e j, i) n) (Finsupp.single (e k, i) n) := by
  classical
  constructor
  · intro l hl i'
    have ne (x : ι) : e x ≠ l := fun h => hl ⟨x, h⟩
    simp [ne]
  · ext i'
    by_cases h : i = i' <;> simp [blockDeg, Finsupp.single_apply, h]

end SameGrade

lemma sum_eq_block_add_off {A : Type*} [AddCommMonoid A] [Fintype ℓ] [DecidableEq ℓ]
    (e : ι ↪ ℓ) (f : ℓ → A) :
    ∑ l, f l = ∑ j, f (e j) + ∑ l ∈ (Finset.univ.map e)ᶜ, f l := by
  rw [← Finset.sum_add_sum_compl (Finset.univ.map e), Finset.sum_map]

variable {e : ι ↪ ℓ} {d d' : ℓ × σ →₀ ℕ}

lemma SameGrade.sum_eq [Fintype ℓ] (h : SameGrade e d d') (i : σ) :
    ∑ l, d (l, i) = ∑ l, d' (l, i) := by
  classical
  rw [sum_eq_block_add_off e]
  conv_rhs => rw [sum_eq_block_add_off e]
  refine congrArg₂ (·+·) (congrFun h.block i)
    (Finset.sum_congr rfl fun l hl => h.off l ?_ i)
  simpa [Set.mem_range] using hl

lemma SameGrade.degree_eq [Finite ℓ] [Finite σ] (h : SameGrade e d d') : d.degree = d'.degree := by
  let := Fintype.ofFinite ℓ
  let := Fintype.ofFinite σ
  simp [Finsupp.degree_eq_sum, Fintype.sum_prod_type_right, h.sum_eq]

section Mass

variable [Fintype σ]

variable (e) (w : σ → ℕ)

lemma blockMass_eq_sum (d : ℓ × σ →₀ ℕ) :
    blockMass e w d = ∑ i, (w i : ℝ) * blockDeg e d i := by
  simp only [blockMass, laneMass, blockDeg, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_comm

lemma SameGrade.blockMass_eq {e : ι ↪ ℓ} (h : SameGrade e d d') :
    blockMass e w d = blockMass e w d' := by
  simp only [blockMass_eq_sum, h.block]

lemma SameGrade.laneMass_off {e : ι ↪ ℓ} (h : SameGrade e d d') {l} (hl : l ∉ Set.range e) :
    laneMass w d l = laneMass w d' l := by
  simp only [laneMass, h.off l hl]

lemma laneMass_nonneg (d : ℓ × σ →₀ ℕ) (l : ℓ) : 0 ≤ laneMass w d l := by
  unfold laneMass
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma blockMass_nonneg (d : ℓ × σ →₀ ℕ) : 0 ≤ blockMass e w d :=
  Finset.sum_nonneg fun _ _ => laneMass_nonneg ..

lemma laneMass_mono (h : d ≤ d') (l : ℓ) : laneMass w d l ≤ laneMass w d' l :=
  Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h _)) (Nat.cast_nonneg _)

lemma laneMass_le_blockMass (d : ℓ × σ →₀ ℕ) (j : ι) :
    laneMass w d (e j) ≤ blockMass e w d :=
  Finset.single_le_sum (f := fun j => laneMass w d (e j))
    (fun _ _ => laneMass_nonneg ..) (Finset.mem_univ j)

end Mass

section Pump

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (e) (M : σ → Matrix ι ι R)

lemma pump_X (j : ι) (i : σ) :
    pump e M (X (e j, i)) = ∑ k, C (M i j k) * X (e k, i) := by
  simp only [pump, bind₁_X_right, e.injective.extend_apply]

lemma pump_X_off {l : ℓ} (hl : l ∉ Set.range e) (i : σ) :
    pump e M (X (l, i)) = X (l, i) := by
  rw [pump, bind₁_X_right]
  exact Function.extend_apply' _ _ _ hl

lemma pump_one [DecidableEq ι] (f : MvPolynomial (ℓ × σ) R) : pump e 1 f = f := by
  refine DFunLike.congr_fun (g := AlgHom.id R _) (algHom_ext ?_) f
  rintro ⟨l, i⟩
  rw [AlgHom.id_apply]
  by_cases h : l ∈ Set.range e
  · obtain ⟨j, rfl⟩ := h
    simp [pump_X, Matrix.one_apply]
  · rw [pump_X_off _ _ h]

lemma pump_pump (N : σ → Matrix ι ι R) (f : MvPolynomial (ℓ × σ) R) :
    pump e N (pump e M f) = pump e (M * N) f := by
  refine DFunLike.congr_fun (f := (pump e N).comp (pump e M)) (algHom_ext ?_) f
  rintro ⟨l, i⟩
  rw [AlgHom.comp_apply]
  by_cases h : l ∈ Set.range e
  · obtain ⟨j, rfl⟩ := h
    simp only [pump_X, map_sum, map_mul, pump_C, Pi.mul_apply, Matrix.mul_apply,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · simp only [pump_X_off _ _ h]

lemma map_pump (φ : R →+* S) (f : MvPolynomial (ℓ × σ) R) :
    map φ (pump e M f) = pump e (fun i => (M i).map φ) (map φ f) := by
  refine DFunLike.congr_fun (f := (map φ).comp (pump e M).toRingHom)
    (g := (pump e (fun i => (M i).map φ)).toRingHom.comp (map φ)) (ringHom_ext ?_ ?_) f
  · simp
  · rintro ⟨l, i⟩
    by_cases h : l ∈ Set.range e
    · obtain ⟨j, rfl⟩ := h
      simp [pump_X]
    · simp [pump_X_off _ _ h]

/-- Support principle: any additive relation holding along matrix edges. -/
lemma mem_support_pump_rel
    (r : (ℓ × σ →₀ ℕ) → (ℓ × σ →₀ ℕ) → Prop)
    (hrefl : ∀ d, r d d)
    (hadd : ∀ {a b c d}, r a b → r c d → r (a + c) (b + d))
    (hedge : ∀ i j k, M i j k ≠ 0 →
      r (Finsupp.single (e j, i) 1) (Finsupp.single (e k, i) 1))
    {f} (h : d ∈ (pump e M f).support) :
    ∃ d' ∈ f.support, r d' d := by
  have he : pump e M = bind₁ (fun x => pump e M (X x)) :=
    algHom_ext fun x => by rw [bind₁_X_right]
  rw [he] at h
  refine mem_support_bind₁_rel r (hrefl _) hadd ?_ h
  rintro ⟨l, i⟩ g hg
  by_cases hl : l ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hl
    rw [pump_X] at hg
    obtain ⟨k, -, hk⟩ := mem_support_sum hg
    have hne : M i j k ≠ 0 := by intro hz; simp [hz] at hk
    rw [C_mul_X_eq_monomial] at hk
    rw [eq_of_mem_support_monomial hk]
    exact hedge _ _ _ hne
  · rw [pump_X_off _ _ hl] at hg
    rw [eq_single_of_mem_support_X hg]
    exact hrefl _

variable {e M}

lemma mem_support_pump {f} (h : d ∈ (pump e M f).support) :
    ∃ d' ∈ f.support, SameGrade e d' d :=
  mem_support_pump_rel e M _ (SameGrade.refl e) SameGrade.add
    (fun _ _ _ _ => SameGrade.single ..) h

lemma sameGrade_of_pump_monomial {a : R}
    (h : coeff d' (pump e M (monomial d a)) ≠ 0) : SameGrade e d d' := by
  obtain ⟨_, hg, hgr⟩ := mem_support_pump (mem_support_iff.mpr h)
  exact eq_of_mem_support_monomial hg ▸ hgr

variable (e M)

lemma coeff_pump (f : MvPolynomial (ℓ × σ) R) (d : ℓ × σ →₀ ℕ) :
    coeff d (pump e M f) =
      ∑ c ∈ f.support, coeff c f * coeff d (pump e M (monomial c 1)) := by
  conv_lhs => rw [f.as_sum, map_sum, coeff_sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← coeff_C_mul_apply, ← pump_C e M (coeff c f), ← map_mul, C_mul_monomial, mul_one]

end Pump

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Geometry_Marks
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_exp _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_zero _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_deg _root_.OAI.NumberTheory.Transcendence.Arith.Place.rat_weight _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv _root_.OAI.NumberTheory.Transcendence.Arith.RootI.norm_equiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qFinPlace_resPrime _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.supNormAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

end Marks

/-! ## Ordinary height and joint property -/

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

lemma smul [Zero R] {S : Type*} [Zero S] [SMulWithZero S R]
    (h : RespectsWeight wt M) (s : S) : RespectsWeight wt (s • M) := by
  intro i j hij
  simp only [Matrix.smul_apply, h hij, smul_zero]

end RespectsWeight
end

variable {K : Type} [Field K] [NumberField K]
variable {n : Type} [Fintype n] [DecidableEq n]

variable {S : Marks K} {cmp : Comparison K n}

namespace Betti

variable (i : RootI K) (B : Betti S cmp)

lemma unit_finiteTest (p : S.finite) : IsUnit (B.finiteTest p) := B.unit_r_map _ _

lemma map_finiteTest (p : S.finite) {R : Type*} [Field R] [CharZero R] (f : K →+* R) :
    (B.finiteTest p).map f = (B.r (S.fin p)).map (algebraMap ℚ R) := by
  ext
  exact map_ratCast f _

lemma map_finiteTest_test (p : S.finite) :
    (B.finiteTest p).map (algebraMap K _) = B.test i (S.fin p) :=
  B.map_finiteTest p _

lemma map_test_inf (v : InfinitePlace K) :
    (B.test i (S.inf v)).map (i.equiv v) = B.chart v (S.inf v) := by
  ext
  exact RingEquiv.apply_symm_apply _ _

lemma unit_eval (u : S) {X : Matrix n n K} (h : IsUnit X) : IsUnit (B.eval i u X) :=
  (B.unit_test i u).mul (h.map (algebraMap K _).mapMatrix)

lemma eval_inf (v : InfinitePlace K) (X : Matrix n n K) :
    (B.eval i (S.inf v) X).map (i.equiv v) =
      B.chart v (S.inf v) * X.map (i.embedding v) := by
  refine Eq.trans Matrix.map_mul ?_
  exact congrArg (· * X.map (i.embedding v)) (B.map_test_inf i v)

lemma eval_fin (p : S.finite) (X : Matrix n n K) :
    B.eval i (S.fin p) X = (B.finiteTest p * X).map (algebraMap K _) := by
  rw [eval, Matrix.map_mul, B.map_finiteTest_test i]

lemma norm_eval_inf (v : InfinitePlace K) (X : Matrix n n K) (j k : n) :
    ‖B.eval i (S.inf v) X j k‖ =
      ‖(B.chart v (S.inf v) * X.map (i.embedding v)) j k‖ := by
  rw [← eval_inf]
  exact (i.norm_equiv v _).symm

lemma norm_eval_fin (p : S.finite) (X : Matrix n n K) (j k : n) :
    ‖B.eval i (S.fin p) X j k‖ = p.val.abv ((B.finiteTest p * X) j k) := by
  rewrite [eval_fin, Matrix.map_apply, Place.norm_algebraMap]
  rfl

end Betti

namespace KeyData

variable {i : RootI K} (D : KeyData i cmp S)

/-- Low finite views differ from the rational test coordinates by a
matrix preserving weights. -/
lemma Low_compat (L : ℕ) (v : InfinitePlace K) (p : S.finite) :
    RespectsWeight (D.wt (S.fin p))
      (D.Low L (v, S.fin p) * ((D.finiteTest p).map (i.embedding v))⁻¹) := by
  rw [Low, smul_mul_assoc, D.map_finiteTest]
  exact (D.compat p v).smul _

lemma Unbounded.spaced {D : KeyData i cmp S} (h : D.Unbounded) (m : ℕ) (B : ℝ) :
    ∃ (w : Fin m → ℕ) (X : Fin m → Matrix n n K),
      (∀ j, D.Sample (w j) (X j)) ∧ (∀ j, B ≤ w j) ∧
      ∀ j k, j < k → B * w j ≤ (w k : ℝ) := by
  obtain ⟨b, hb⟩ := exists_nat_gt (max 1 B)
  obtain ⟨hb1, hbB⟩ := max_lt_iff.mp hb
  have hb1' : 1 ≤ b := by exact_mod_cast hb1.le
  choose W hW hX using h
  let w : ℕ → ℕ := Nat.rec (W b) (fun _ k ↦ W (b*k))
  have nxt j : b * w j ≤ w (j+1) := hW _
  have mono : Monotone w :=
    monotone_nat_of_le_succ (fun j ↦ le_trans (Nat.le_mul_of_pos_left _ hb1') (nxt j))
  have H (j : Fin m) : ∃ X, D.Sample (w j) X := by
    cases j.val with
    | zero => exact hX b
    | succ _ => exact hX _
  choose X hX using H
  refine ⟨fun j ↦ w j, X, hX, fun j ↦ hbB.le.trans ?_, ?_⟩
  · exact_mod_cast le_trans (hW b) (mono (Nat.zero_le j.val))
  · intro j k hjk
    refine le_trans (mul_le_mul_of_nonneg_right hbB.le (Nat.cast_nonneg _)) ?_
    exact_mod_cast (nxt j.val).trans (mono (show j.val + 1 ≤ k.val from hjk))

end KeyData

lemma map_matrix_inv {F L : Type*} [Field F] [Field L] (f : F →+* L) (A : Matrix n n F) :
    A⁻¹.map f = (A.map f)⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv,
      ← RingHom.mapMatrix_apply f A, ← f.map_det, ← f.map_adjugate, ← map_inv₀]
  ext
  exact map_mul f _ _

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_RootI
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Archimedean embeddings over ℚ(i)

For a number field K containing a specified square root `i` of -1,
work with embeddings sending it to the standard square root of -1.
Every absolute value above infinity is accounted for.

This file provides notation for the embeddings of K obtained when
composing with embeddings of qbar, to index the archimedean places of
(possibly varying) extensions while leaving them implicit.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.RootI
open NumberField

lemma QI_sq : QI ^ 2 = -1 := Subtype.ext Complex.I_sq

lemma good_conj {σ : qbar →+* ℂ} (h : ¬ Good σ) :
    Good ((starRingEnd ℂ).comp σ) := by
  have he : σ QI ^ 2 = Complex.I ^ 2 := by rw [← map_pow, QI_sq, map_neg, map_one, Complex.I_sq]
  have he' := (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left h
  unfold Good
  simp [he']

end OAI.NumberTheory.Transcendence.Arith.RootI
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_MvPolynomial_CoeffsSubring
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Subring of polynomials with coefficients in a given subring

See also `MvPolynomial.coeffsIn` (submodule version).
-/

section
noncomputable section

namespace MvPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

variable {σ τ : Type*} {s : Subring R} {t : Subring S} {p : MvPolynomial σ R}

lemma mem_coeffsSubring : p ∈ coeffsSubring σ s ↔ ∀ d, coeff d p ∈ s := Iff.rfl

@[simp]
lemma monomial_mem_coeffsSubring {d : σ →₀ ℕ} {a : R} :
    monomial d a ∈ coeffsSubring σ s ↔ a ∈ s := by
  classical
  rw [mem_coeffsSubring]
  constructor
  · intro h; simpa using h d
  · intro h e
    rw [coeff_monomial_apply]
    split <;> simp [h]

@[simp]
lemma C_mem_coeffsSubring {a : R} : C a ∈ coeffsSubring σ s ↔ a ∈ s :=
  monomial_mem_coeffsSubring (d := 0)

@[simp]
lemma X_mem_coeffsSubring (i : σ) : X i ∈ coeffsSubring σ s :=
  monomial_mem_coeffsSubring.mpr s.one_mem

lemma mem_coeffsSubring_iff_coeffs_subset :
    p ∈ coeffsSubring σ s ↔ (p.coeffs : Set R) ⊆ s :=
  mem_coeffsIn_iff_coeffs_subset (M := s.toAddSubgroup.toIntSubmodule)

lemma range_map_eq_coeffsSubring (φ : R →+* S) : (map (σ := σ) φ).range = coeffsSubring σ φ.range := by
  ext q
  rw [mem_coeffsSubring_iff_coeffs_subset]
  exact mem_range_map_iff_coeffs_subset

lemma coeffsSubring_bot :
    coeffsSubring σ (⊥ : Subring R) = (map (Int.castRingHom R)).range :=
  (range_map_eq_coeffsSubring (Int.castRingHom R)).symm

lemma map_mem_coeffsSubring {φ : R →+* S} (hp : p ∈ coeffsSubring σ s)
    (hφ : ∀ a ∈ s, φ a ∈ t) : map φ p ∈ coeffsSubring σ t := by
  intro d
  rw [coeff_map_apply]
  exact hφ _ (hp d)

lemma eval₂Hom_mem_of_coeffsSubring {φ : R →+* S} {x : σ → S}
    (hp : p ∈ coeffsSubring σ s) (hφ : ∀ a ∈ s, φ a ∈ t) (hx : ∀ i, x i ∈ t) :
    eval₂Hom φ x p ∈ t := by
  change eval₂ φ x p ∈ t
  rw [← eval_map]
  exact eval_mem (fun d _ => map_mem_coeffsSubring hp hφ d) hx

lemma bind₁_mem_coeffsSubring {x : σ → MvPolynomial τ R}
    (hp : p ∈ coeffsSubring σ s) (hx : ∀ i, x i ∈ coeffsSubring τ s) :
    bind₁ x p ∈ coeffsSubring τ s :=
  eval₂Hom_mem_of_coeffsSubring (φ := C) hp (fun _ => C_mem_coeffsSubring.mpr) hx

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Dual_SplitPower
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Split powers

Coordinates for the degree-`j` term of `(a+t*b)^{⊗ n}`. These are used for vanishing
to high multiplicity against an integral linear functional.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Polynomial Finset

section SplitPower
variable {I R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Coefficient expansion over subsets. -/
lemma coeff_prod_affine [DecidableEq I] (s : Finset I) (a b : I → R) (j : ℕ) :
    (∏ k ∈ s, (C (a k) + X * C (b k))).coeff j =
      ∑ t ∈ s.powersetCard j, (∏ k ∈ t, b k) * ∏ k ∈ s \ t, a k := by
  have h : s.powersetCard j = s.powerset.filter (fun t ↦ j = t.card) := by
    ext; simp [eq_comm]
  simp_rw [add_comm (C _) (X * _)]
  rw [Finset.prod_add, finsetSum_coeff, h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.prod_mul_distrib, prod_const, mul_assoc, ← _root_.map_prod C, ← _root_.map_prod C,
    ← _root_.map_mul C, mul_comm, coeff_C_mul_X_pow]

lemma splitPower_sum (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i =
      ∑ s ∈ univ.powersetCard j, (∏ k ∈ s, b (i k)) * ∏ k ∈ univ \ s, a (i k) :=
  coeff_prod_affine univ (a ∘ i) (b ∘ i) j

lemma splitPower_sum_ite (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i =
      ∑ s ∈ univ.powersetCard j, ∏ k, if k ∈ s then b (i k) else a (i k) := by
  have h (s : Finset (Fin n)) : univ \ s = univ.filter (· ∉ s) := by ext; simp
  simp [splitPower_sum, Finset.prod_ite, h]

lemma map_splitPower (φ : R →+* S) (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    φ (splitPower n j a b i) = splitPower n j (φ ∘ a) (φ ∘ b) i := by
  unfold splitPower
  rw [← coeff_map, Polynomial.map_prod]
  simp

lemma splitPower_perm (n j : ℕ) (a b : I → R) (i : Fin n → I) (e : Equiv.Perm (Fin n)) :
    splitPower n j a b (i ∘ e) = splitPower n j a b i := by
  unfold splitPower
  rw [← Equiv.prod_comp e (fun k ↦ C (a (i k)) + X * C (b (i k)))]
  rfl

lemma splitPower_zero (n : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n 0 a b i = ∏ k, a (i k) := by
  simp [splitPower_sum]

lemma splitPower_of_lt {n j : ℕ} (h : n < j) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i = 0 := by
  rw [splitPower_sum, Finset.powersetCard_eq_empty.mpr (by simpa using h), Finset.sum_empty]

lemma splitPower_smul_right (n j : ℕ) (a b : I → R) (z : R) (i : Fin n → I) :
    splitPower n j a (z • b) i = z ^ j * splitPower n j a b i := by
  rw [splitPower_sum, splitPower_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp [Finset.prod_mul_distrib, (mem_powersetCard.mp hs).2, mul_assoc]

lemma splitPower_smul_left (n j : ℕ) (a b : I → R) (z : R) (i : Fin n → I) :
    splitPower n j (z • a) b i = z ^ (n - j) * splitPower n j a b i := by
  rw [splitPower_sum, splitPower_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp [Finset.prod_mul_distrib, Finset.card_sdiff_of_subset, (mem_powersetCard.mp hs).2]
  exact mul_left_comm _ _ _

end SplitPower

section SplitDot
variable {I R S : Type*} [Finite I] [CommRing R] [CommRing S] {n : ℕ}

lemma splitDot_sum [inst : Fintype (Fin n → I)] (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    splitDot f j a b = ∑ i, (f i : R) * splitPower n j a b i := by
  rw [show inst = Fintype.ofFinite _ from Subsingleton.elim _ _]
  rfl

lemma map_splitDot (φ : R →+* S) (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    φ (splitDot f j a b) = splitDot f j (φ ∘ a) (φ ∘ b) := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, map_sum, map_mul, map_intCast, map_splitPower]

lemma splitDot_zero [Fintype (Fin n → I)] (f : (Fin n → I) → ℤ) (a b : I → R) :
    splitDot f 0 a b = ∑ i, (f i : R) * ∏ k, a (i k) := by
  simp [splitDot_sum, splitPower_zero]

lemma splitDot_of_lt (f : (Fin n → I) → ℤ) {j : ℕ} (h : n < j) (a b : I → R) :
    splitDot f j a b = 0 := by
  let := Fintype.ofFinite I
  simp [splitDot_sum, splitPower_of_lt h]

lemma splitDot_smul_left (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) (z : R) :
    splitDot f j (z • a) b = z ^ (n - j) * splitDot f j a b := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, splitPower_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

lemma splitDot_smul_right (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) (z : R) :
    splitDot f j a (z • b) = z ^ j * splitDot f j a b := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, splitPower_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

namespace PairVanishes
variable {f : (Fin n → I) → ℤ} {θ : ℝ} {a b : I → R}

lemma of_le_degree (h : ∀ j : ℕ, (j : ℝ) ≤ θ * n → j ≤ n → splitDot f j a b = 0) :
    PairVanishes f θ a b := by
  intro j hj
  exact (le_or_gt j n).elim (h j hj) (fun h' ↦ splitDot_of_lt f h' a b)

lemma map (h : PairVanishes f θ a b) (φ : R →+* S) :
    PairVanishes f θ (φ ∘ a) (φ ∘ b) := by
  intro j hj
  rw [← map_splitDot, h j hj, map_zero]

end PairVanishes
end SplitDot

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Seed_Shape
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The four-site external interface for P6

Tensor arrays, local maps, restrictions, in coordinates. We work over arbitrary
commutative semirings (eventually polynomial rings). The parameterization of restriction
maps is used for universal-coefficient arguments: all local entries independently
variable.

This is just a convenience wrapper keyed to sites W, A, B, C. For pricing we'll
use the common Tensor library (ShapePrice).

* `Shape`: format. `T : X.Idx → R`: tensor of shape X.
* `Shape.act`: apply tuple of local maps (in `X.Local Y R`).
* `Shape.Res T U` when T can realize U (U is a restriction of T).
* `Shape.tmul`: tensor product grouping at the sites, on shape `X.prod Y`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

namespace Shape

variable {X Y Z X' Y' Z' : Shape} {R S : Type}

section act

variable [CommSemiring R]

section map
variable [CommSemiring S] (f : R →+* S) (p : X.Local Y R) (T : X.Idx → R)

theorem map_kernel (x y) : f (p.kernel x y) = Local.kernel (f ∘ p) x y := by
  simp only [Local.kernel, map_mul]
  rfl

theorem map_act (y) : f (act p T y) = act (f ∘ p) (f ∘ T) y := by
  simp only [act, map_sum, map_mul, map_kernel, Function.comp_apply]

theorem Res.map {T : X.Idx → R} {U : Y.Idx → R} (h : Res T U) :
    Res (f ∘ T) (f ∘ U) := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨_, funext (map_act f q T)⟩

end map

private theorem pair_factor {I J : Type} [Fintype I] [Fintype J] (f : I → R) (g : J → R) :
    (∑ i, f i) * ∑ j, g j = ∑ p : I × J, f p.1 * g p.2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]

theorem Local.kernel_thenMap (p : X.Local Y R) (q : Y.Local Z R)
    (x : X.Idx) (z : Z.Idx) :
    (p.thenMap q).kernel x z = ∑ y, p.kernel x y * q.kernel y z := by
  simp only [kernel, thenMap, w_mk, a_mk, b_mk, c_mk]
  rw [mul_assoc, mul_assoc, pair_factor, pair_factor, pair_factor]
  refine Finset.sum_congr rfl fun y _ => ?_
  ac_rfl

theorem act_thenMap (p : X.Local Y R) (q : Y.Local Z R) (T : X.Idx → R) :
    act (p.thenMap q) T = act q (act p T) := by
  funext z
  simp only [act, Local.kernel_thenMap, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem Res.trans {T : X.Idx → R} {U : Y.Idx → R} {V : Z.Idx → R}
    (h : Res T U) (h' : Res U V) : Res T V := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨q, rfl⟩ := h'
  exact ⟨_, (act_thenMap p q T).symm⟩

open Classical in
/-- Local selector from each leg to a source leg value, with a weight. -/
theorem res_select (T : X.Idx → R)
    (w : Y.W → X.W) (kw : Y.W → R)
    (a : Y.A → X.A) (ka : Y.A → R)
    (b : Y.B → X.B) (kb : Y.B → R)
    (c : Y.C → X.C) (kc : Y.C → R) :
    Res T (fun y : Y.Idx =>
      T (w y.1, a y.2.1, b y.2.2.1, c y.2.2.2) *
        (kw y.1 * ka y.2.1 * kb y.2.2.1 * kc y.2.2.2)) := by
  let p : X.Local Y R := .mk
    (fun i j => if i = w j then kw j else 0)
    (fun i j => if i = a j then ka j else 0)
    (fun i j => if i = b j then kb j else 0)
    (fun i j => if i = c j then kc j else 0)
  refine ⟨p, funext fun y => Eq.symm ?_⟩
  simp [act, Fintype.sum_prod_type, Local.kernel, p, ite_mul, mul_ite]

theorem res_pull {T : X.Idx → R} {U : Y.Idx → R}
    (w : Y.W → X.W) (a : Y.A → X.A) (b : Y.B → X.B) (c : Y.C → X.C)
    (h : ∀ y : Y.Idx, U y = T (w y.1, a y.2.1, b y.2.2.1, c y.2.2.2)) : Res T U := by
  rw [show U = _ from funext h]
  simpa only [mul_one] using
    res_select T (Y := Y) w (fun _ => 1) a (fun _ => 1) b (fun _ => 1) c (fun _ => 1)

theorem res_refl (T : X.Idx → R) : Res T T :=
  res_pull id id id id (fun _ => rfl)

end act

theorem sum_pair [AddCommMonoid R] (f : (X.prod Y).Idx → R) :
    ∑ z, f z = ∑ x, ∑ y, f (pair x y) := by
  rw [← (split X Y).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

theorem card_prod_idx (X Y : Shape) :
    Fintype.card (X.prod Y).Idx = Fintype.card X.Idx * Fintype.card Y.Idx := by
  rw [Fintype.card_congr (split X Y), Fintype.card_prod]

section
variable [CommSemiring R]

theorem Local.kernel_parallel (p : X.Local X' R) (q : Y.Local Y' R) (x y x' y') :
    (p.parallel q).kernel (pair x y) (pair x' y') = p.kernel x x' * q.kernel y y' := by
  simp only [kernel, parallel, w_mk, a_mk, b_mk, c_mk]
  ac_rfl

theorem pair_induction {motive : (X.prod Y).Idx → Prop} (z) (h : ∀ x y, motive (pair x y)) :
    motive z :=
  h (split X Y z).1 (split X Y z).2

theorem act_parallel (p : X.Local X' R) (q : Y.Local Y' R)
    (T : X.Idx → R) (U : Y.Idx → R) :
    act (p.parallel q) (tmul T U) = tmul (act p T) (act q U) := by
  funext z
  induction z using pair_induction with
  | _ x y =>
    rw [tmul_pair]
    unfold act
    rw [Fintype.sum_mul_sum, sum_pair]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [tmul_pair, Local.kernel_parallel]
    ac_rfl

theorem Res.prod {T : X.Idx → R} {U : Y.Idx → R}
    {T' : X'.Idx → R} {U' : Y'.Idx → R}
    (h : Res T T') (k : Res U U') :
    Res (tmul T U) (tmul T' U') := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨q, rfl⟩ := k
  exact ⟨_, (act_parallel p q T U).symm⟩

variable (T : X.Idx → R) (U : Y.Idx → R) (V : Z.Idx → R)

theorem res_comm : Res (tmul T U) (tmul U T) :=
  res_pull Prod.swap Prod.swap Prod.swap Prod.swap
    (fun _ => mul_comm _ _)

theorem res_assoc : Res (tmul (tmul T U) V) (tmul T (tmul U V)) :=
  res_pull
    (fun x => ((x.1, x.2.1), x.2.2))
    (fun x => ((x.1, x.2.1), x.2.2))
    (fun x => ((x.1, x.2.1), x.2.2))
    (fun x => ((x.1, x.2.1), x.2.2))
    (fun _ => (mul_assoc _ _ _).symm)

theorem res_assoc' : Res (tmul T (tmul U V)) (tmul (tmul T U) V) :=
  res_pull
    (fun x => (x.1.1, x.1.2, x.2))
    (fun x => (x.1.1, x.1.2, x.2))
    (fun x => (x.1.1, x.1.2, x.2))
    (fun x => (x.1.1, x.1.2, x.2))
    (fun _ => mul_assoc _ _ _)

theorem map_tmul [CommSemiring S] (f : R →+* S) :
    f ∘ tmul T U = tmul (f ∘ T) (f ∘ U) :=
  funext (fun _ => map_mul f _ _)

end

section
variable [CommSemiring R] (T : X.Idx → R)

theorem res_unit : Res (tmul T one) T :=
  res_pull (fun x => (x, ())) (fun x => (x, ())) (fun x => (x, ())) (fun x => (x, ()))
    (fun _ => (mul_one _).symm)

end

end Shape
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Seed_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inl _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inr _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The P6 seed

Counterpart of `sec:i8`. The carrier containing many clocks from A to C is the
*scalar register*. Here we use **dual clocks**: polynomials in the ordinary
monomial basis on the input side; a "shift" translates them. On top of
this translation one may apply small divided derivatives and monomial
multiplications. The translation steps depend on a family of variables
indexed by `Pace.Vars`, the same variables in every stage of descent.

`scalar` is a four-site polynomial tensor carrying this register with
the choice of operation at B. `Bundle.tensor` is an auxiliary tensor
**without** variables. One such bundle is available for each step of
descent; think of it as a dormant package, containing slow clocks on
a simplex and some free labels/wires.

Crucially these are raw resources: they do not specify a final external
format or local restrictions. Actual tensor terms can then be built by
taking their products, tensoring passive wires (or other already-bounded
tensors), and restricting by local maps.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Seed

open Pace

/-! ## Indices -/

namespace Simplex

variable {d : Type} [Fintype d] {n : ℕ}

theorem card (d : Type) [Fintype d] (n : ℕ) :
    Fintype.card (Simplex d n) = (n + Fintype.card d).choose (Fintype.card d) := by
  classical
  let e : Simplex d n ≃ {f : Option d → ℕ // ∑ j, f j = n} := {
    toFun x := ⟨fun s => Option.elim s (n - ∑ j, x.val j) x.val, by
      simpa [Fintype.sum_option] using (Nat.sub_add_cancel x.bound)⟩
    invFun y := ⟨(fun j => y.val (some j)), by
      have := y.2
      rw [Fintype.sum_option] at this
      omega⟩
    left_inv x := rfl
    right_inv y := by
      apply Subtype.ext
      funext j
      cases j with
      | none =>
        change n - ∑ j, y.val (some j) = y.val none
        have := y.2
        rw [Fintype.sum_option] at this
        omega
      | some _ => rfl
  }
  rw [Fintype.card_congr (e.trans (Sym.equivNatSumOfFintype _ _).symm),
    Sym.card_sym_eq_choose, Fintype.card_option,
    show Fintype.card d + 1 + n - 1 = n + Fintype.card d by omega]
  exact Nat.choose_symm_add

end Simplex

/-! ## Scalar register -/

variable {L : ℕ}

theorem map_op {R S : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : R) (a b k i : ℕ) :
    f (op x a b k i) = op (f x) a b k i := by
  simp [op, pascal, apply_ite f]

theorem map_scalarAt {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (p : Pace L) (s : ℕ) (x : Vars L → R)
    (e : (scalarShape p s).Idx) :
    f (scalarAt p s x e) = scalarAt p s (f ∘ x) e := by
  simp [scalarAt, step, map_op]

/-! ## Slow clock and bundles -/

namespace Bundle

variable (b : Bundle) (p : Pace L) (d : Type) [Fintype d]

theorem map_tensorOver {R S : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (e) :
    f (b.tensorOver p d R e) = b.tensorOver p d S e := by
  simp [tensorOver, apply_ite f, slow, map_op]

end Bundle
end OAI.NumberTheory.Transcendence.CurvePeriods.Seed
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Core_Growth
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inl _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inr _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pace estimates

Some asymptotics as `L` increases, and as the integer parameters vary in
the fast filter with fixed L. Includes estimates on the seed dimensions,
degree allowances, etc. where divisibility removes rounding errors.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
open Filter Topology Asymptotics

namespace Pace

/-! ## Outer limits and design parameters -/

theorem tendsto_m : Tendsto m atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))

theorem tendsto_R : Tendsto R atTop atTop :=
  tendsto_pow_atTop (by decide)

theorem pow_little_m (k : ℕ) :
    (fun L : ℕ => (L : ℝ)^k) =o[atTop] fun L => (m L : ℝ) := by
  simpa only [m, Nat.cast_pow, Nat.cast_ofNat] using
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k (by norm_num : 1 < (2:ℝ)))

theorem pow_le_m (k : ℕ) (c : ℝ) :
    ∀ᶠ L : ℕ in atTop, c * (L : ℝ)^k ≤ (m L : ℝ) := by
  filter_upwards [((pow_little_m k).const_mul_left c).eventuallyLE] with L h
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  exact (le_abs_self _).trans h

theorem pow_le_m_nat (k c : ℕ) :
    ∀ᶠ L : ℕ in atTop, c * L^k ≤ m L := by
  filter_upwards [pow_le_m k c] with L h
  exact_mod_cast h

theorem lam_pos (L : ℕ) : 0 < lam L := by
  unfold lam; positivity

theorem lam_le_one (L : ℕ) : lam L ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem lam_small (k : ℕ) :
    Tendsto (fun L => lam L * (m L : ℝ)^k) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun L => mul_nonneg (lam_pos L).le (by positivity)) _
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tendsto_m).inv_tendsto_atTop
  filter_upwards [eventually_ge_atTop (k+1)] with L h
  change lam L * (m L : ℝ)^k ≤ (m L : ℝ)⁻¹
  simp only [lam, m, Nat.cast_pow, Nat.cast_ofNat]
  rw [inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), ← pow_succ, ← pow_mul, sq L]
  apply pow_le_pow_right₀ (by norm_num)
  gcongr

theorem tendsto_lam : Tendsto lam atTop (𝓝 0) := by
  simpa using lam_small 0

theorem lam_poly (k : ℕ) :
    Tendsto (fun L => lam L * (L : ℝ)^k) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun L => mul_nonneg (lam_pos L).le (by positivity)) _
    (lam_small 1)
  filter_upwards [pow_le_m k 1] with L h
  rw [one_mul] at h
  simpa only [pow_one] using mul_le_mul_of_nonneg_left h (lam_pos L).le

theorem H_pos {L : ℕ} (h : 0 < L) : 0 < H L := mul_pos (pow_pos (m_pos _) _) (pow_pos h _)

theorem r_pos {L : ℕ} (h : 0 < L) : 0 < r L := pow_pos h _

theorem bend_nonneg (L : ℕ) : 0 ≤ bend L := by
  unfold bend; positivity

theorem bend_mul_H (L : ℕ) : bend L * H L = (R L : ℝ) := by
  rcases Nat.eq_zero_or_pos L with h|h
  · subst L; simp [H, R]
  · have := H_pos h
    exact div_mul_cancel₀ _ (by positivity)

theorem bend_rule (L : ℕ) :
    bend L * (m L : ℝ)^2 = (L : ℝ)^18 := by
  rcases Nat.eq_zero_or_pos L with h|h
  · subst L; simp [bend, R]
  · unfold bend R H
    have := m_pos L
    push_cast
    field_simp

theorem bend_small (k : ℕ) :
    Tendsto (fun L => bend L * (L : ℝ)^k * (m L : ℝ)) atTop (𝓝 0) := by
  apply (pow_little_m (18+k)).tendsto_div_nhds_zero.congr
  intro L
  rw [pow_add, ← bend_rule]
  have := m_pos L
  field_simp

theorem tendsto_bend : Tendsto bend atTop (𝓝 0) := by
  apply squeeze_zero bend_nonneg _ (bend_small 0)
  intro L
  simp only [pow_zero, mul_one]
  exact le_mul_of_one_le_right (bend_nonneg _) (by exact_mod_cast m_pos L)

theorem K_mono (L : ℕ) : Monotone (K L) := by
  intro a b h
  unfold K
  apply Nat.pow_le_pow_right (by decide)
  gcongr

theorem K_lower {L : ℕ} (h : 0 < L) (s : ℕ) :
    2 ^ (3 * m L * L^2) ≤ K L s ^ r L := by
  rw [K, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (Nat.lt_div_mul_add (r_pos h)).le (by
    rw [add_mul, add_mul, one_mul]
    exact Nat.le_add_right ..)

theorem K_eq (L s : ℕ) : K L s = 2 ^ Kbits L s := rfl

theorem Kbits_upper : ∀ᶠ L in atTop, ∀ s ≤ depth L,
    Kbits L s * r L ≤ 4 * m L * L^2 := by
  filter_upwards [pow_le_m_nat 5 2, pow_le_m_nat 34 2, eventually_ge_atTop 1] with L h₁ h₂ h s hs
  have hb : (1 + s * (L * R L)) * r L ≤ m L := by
    calc
      _ ≤ (1 + depth L * (L * R L)) * r L := by gcongr
      _ = L^5 + L^34 := by unfold depth R r; ring
      _ ≤ _ := by omega
  rw [Kbits, add_assoc, add_mul]
  calc
    _ ≤ 3 * m L * L^2 + m L := Nat.add_le_add (Nat.div_mul_le_self ..) hb
    _ ≤ 3 * m L * L^2 + m L * L^2 := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (pow_pos h _)) _
    _ = _ := by ring

/-! ## Inner scales -/

variable {L : ℕ} (p : Pace L)

theorem T_le_w (i : Samples L) : p.T ≤ p.w i :=
  (Nat.le_self_pow (by decide : 10 ≠ 0) _).trans (p.w_lb i)

theorem T_le_D (i : Samples L) : p.T ≤ p.D i :=
  (Nat.le_self_pow (by decide : 10 ≠ 0) _).trans (p.D_lb i)

theorem D_le_N (i : Samples L) : p.D i ≤ p.N := by
  rw [← p.N_eq i]
  exact Nat.le_mul_of_pos_left _ (p.w_pos _)

theorem D_sep {i j : Samples L} (h : i < j) : p.T * p.D j ≤ p.D i := by
  apply Nat.le_of_mul_le_mul_left _ (p.w_pos i)
  rw [p.N_eq, ← p.N_eq j, ← mul_assoc, mul_comm (p.w _)]
  exact Nat.mul_le_mul_right _ (p.sep h)

theorem wD (i : Samples L) : (p.w i : ℝ) * p.D i = p.N := by
  exact_mod_cast p.N_eq i

theorem light_mul : p.light * p.T = p.N :=
  div_mul_cancel₀ _ (by have := p.T_pos; positivity)

theorem light_pos : 0 < p.light := div_pos (by exact_mod_cast p.N_pos) (by exact_mod_cast p.T_pos)

theorem D_light (i : Samples L) : (p.T : ℝ) * p.D i ≤ p.light := by
  apply (mul_le_mul_iff_left₀ (by exact_mod_cast p.T_pos : 0 < (p.T:ℝ))).mp
  rw [p.light_mul]
  rw [mul_right_comm, ← p.wD i]
  have h : p.T * p.T ≤ p.w i :=
    le_trans (by rw [← sq]; exact Nat.pow_le_pow_right p.T_pos (by decide)) (p.w_lb i)
  exact_mod_cast Nat.mul_le_mul_right (p.D i) h

theorem D_le_light (i : Samples L) : (p.D i : ℝ) ≤ p.light :=
  le_trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast p.T_pos)) (p.D_light i)

theorem T_le_light : (p.T : ℝ) ≤ p.light :=
  (Nat.cast_le.mpr (p.T_le_D 0)).trans (p.D_le_light _)

theorem light_ge_one : 1 ≤ p.light := le_trans (by exact_mod_cast p.T_pos) p.T_le_light

theorem tendsto_light (L : ℕ) : Tendsto light (fast L) atTop :=
  tendsto_atTop_mono (fun p => p.T_le_light) (tendsto_natCast_atTop_atTop.comp (tendsto_T _))

theorem eventually_dvd (L : ℕ) {d : ℕ} (h : 0 < d) :
    ∀ᶠ p in fast L, ∀ i, d ∣ p.D i := by
  filter_upwards [(tendsto_T L).eventually_ge_atTop d] with p hp
  exact p.div h.ne' hp

theorem little_fast {f g : Pace L → ℝ} (hn : ∀ p, 0 ≤ f p)
    (h : ∀ p, (p.T : ℝ) * f p ≤ g p) : f =o[fast L] g := by
  rw [isLittleO_iff_nat_mul_le]
  intro n
  filter_upwards [(tendsto_T L).eventually_ge_atTop n] with p hp
  rw [Real.norm_of_nonneg (hn p)]
  exact le_trans (le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (hn p)) (h p))
    (le_abs_self _)

theorem D_little {i j : Samples L} (h : i < j) :
    (fun p => (p.D j : ℝ)) =o[fast L] fun p => (p.D i : ℝ) :=
  little_fast (fun _ => Nat.cast_nonneg _) (fun p => by exact_mod_cast p.D_sep h)

theorem D_little_light (i : Samples L) :
    (fun p => (p.D i : ℝ)) =o[fast L] light :=
  little_fast (fun _ => Nat.cast_nonneg _) (fun p => p.D_light i)

theorem light_little (L : ℕ) : light =o[fast L] fun p => (p.N : ℝ) :=
  little_fast (fun p => p.light_pos.le) (fun p => by rw [mul_comm, light_mul])

theorem const_little_light (L : ℕ) (c : ℝ) : (fun _ => c) =o[fast L] light :=
  isLittleO_const_left.mpr (Or.inr (tendsto_atTop_mono (fun _ => le_abs_self _) (tendsto_light L)))

theorem log_N_little (L : ℕ) : (fun p => Real.log p.N) =o[fast L] light := by
  apply IsBigO.trans_isLittleO _
    ((Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_light L)).const_mul_left 2)
  apply isBigO_of_le
  intro p
  rw [Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast p.N_pos))]
  apply le_trans _ (le_abs_self _)
  change Real.log p.N ≤ 2 * Real.log p.light
  rw [two_mul, ← Real.log_mul p.light_pos.ne' p.light_pos.ne']
  exact Real.log_le_log (by exact_mod_cast p.N_pos) (by
    rw [← light_mul]
    exact mul_le_mul_of_nonneg_left p.T_le_light p.light_pos.le)

theorem little_light_bound {f : Pace L → ℝ} (h : f =o[fast L] light)
    {c : ℝ} (hc : 0 < c) : ∀ᶠ p in fast L, f p ≤ c * p.light := by
  filter_upwards [h.bound hc] with p hp
  rw [Real.norm_of_nonneg p.light_pos.le] at hp
  exact (le_abs_self _).trans hp

theorem D_tail_little (i : Samples L) :
    (fun p => ∑ j ∈ Finset.Ioi i, (p.D j : ℝ)) =o[fast L] fun p => (p.D i : ℝ) :=
  by
    have h : (∑ j ∈ Finset.Ioi i, fun p : Pace L => (p.D j : ℝ)) =
        (fun p => ∑ j ∈ Finset.Ioi i, (p.D j : ℝ)) := by
      funext p
      exact Finset.sum_apply _ _ _
    rw [← h]
    exact IsLittleO.sum (A := fun j (p : Pace L) => (p.D j : ℝ))
      (s := Finset.Ioi i) (fun _ hj => D_little (Finset.mem_Ioi.mp hj))

theorem D_tail_le (L : ℕ) (c : ℝ) :
    ∀ᶠ p in fast L, ∀ i, c * ∑ j ∈ Finset.Ioi i, (p.D j : ℝ) ≤ (p.D i : ℝ) := by
  rw [eventually_all]
  intro i
  filter_upwards [((D_tail_little i).const_mul_left c).eventuallyLE] with p hp
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at hp
  exact (le_abs_self _).trans hp

/-! ## Sub-light costs

A convenient way to compose dimension and height estimates of the
form exp(o(light)).
-/

namespace Sublight

variable {f g : Pace L → ℝ}

theorem bound (hf : Sublight f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in fast L, f p ≤ Real.exp (ε * p.light) := by
  filter_upwards [hf ε hε] with p hp
  exact (le_abs_self _).trans hp

theorem bound_one (hf : Sublight f) :
    ∀ᶠ p in fast L, f p ≤ Real.exp p.light := by
  simpa only [one_mul] using hf.bound zero_lt_one

theorem mono' (hf : Sublight f) (h : ∀ᶠ p in fast L, |g p| ≤ f p) : Sublight g := by
  intro ε hε
  filter_upwards [hf.bound hε, h] with p hf hg
  exact hg.trans hf

theorem mono (hf : Sublight f) (hn : ∀ p, 0 ≤ g p) (h : ∀ p, g p ≤ f p) : Sublight g :=
  hf.mono' (Eventually.of_forall fun p => (abs_of_nonneg (hn p)).trans_le (h p))

theorem congr (hf : Sublight f) (h : ∀ p, f p = g p) : Sublight g :=
  (funext h) ▸ hf

theorem exp (h : f =o[fast L] light) : Sublight (fun p => Real.exp (f p)) := by
  intro ε hε
  filter_upwards [little_light_bound h hε] with p hp
  simpa only [Real.abs_exp] using Real.exp_le_exp.mpr hp

theorem const (c : ℝ) : Sublight (fun _ : Pace L => c) :=
  (exp (const_little_light L |c|)).mono'
    (Eventually.of_forall fun _ => le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))

theorem mul (hf : Sublight f) (hg : Sublight g) : Sublight (fun p => f p * g p) := by
  intro ε hε
  filter_upwards [hf _ (half_pos hε), hg _ (half_pos hε)] with p hp hq
  rw [abs_mul]
  apply le_trans (mul_le_mul hp hq (abs_nonneg _) (Real.exp_pos _).le)
  rw [← Real.exp_add, ← add_mul, add_halves]

theorem abs_max (hf : Sublight f) (hg : Sublight g) :
    Sublight (fun p => max |f p| |g p|) := by
  intro ε hε
  filter_upwards [hf _ hε, hg _ hε] with p hp hq
  rw [abs_of_nonneg (by positivity : 0 ≤ max |f p| |g p|)]
  exact max_le hp hq

theorem add (hf : Sublight f) (hg : Sublight g) : Sublight (fun p => f p + g p) := by
  apply ((const 2).mul (hf.abs_max hg)).mono'
  exact Eventually.of_forall fun p => le_trans (abs_add_le ..) (by
    rw [two_mul]; exact add_le_add (le_max_left ..) (le_max_right ..))

theorem pow (hf : Sublight f) (k : ℕ) : Sublight (fun p => f p ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using const (L := L) 1
  | succ _ ih => simpa only [pow_succ] using ih.mul hf

theorem prod {ι : Type*} {f : Pace L → ι → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, Sublight (fun p => f p i)) : Sublight (fun p => ∏ i ∈ s, f p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using const (L := L) 1
  | insert _ _ hi ih =>
    rw [Finset.forall_mem_insert] at h
    simpa only [Finset.prod_insert hi] using h.1.mul (ih h.2)

theorem const_pow {n : Pace L → ℕ} (h : (fun p => (n p : ℝ)) =o[fast L] light) (c : ℝ) :
    Sublight (fun p => c ^ n p) := by
  apply (exp (h.const_mul_left |c|)).mono'
  refine Eventually.of_forall fun p => ?_
  rw [abs_pow, mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_trans (le_add_of_nonneg_right zero_le_one)
    (Real.add_one_le_exp _)) _

theorem nat_mono {n : Pace L → ℕ} {g : Pace L → ℕ} (h : Sublight (fun p => (n p : ℝ)))
    (b : ∀ p, g p ≤ n p) : Sublight (fun p => (g p : ℝ)) :=
  h.mono (fun _ => Nat.cast_nonneg _) (fun p => Nat.cast_le.mpr (b p))

end Sublight

theorem N_sublight (L : ℕ) : Sublight (fun p : Pace L => (p.N : ℝ)) :=
  (Sublight.exp (log_N_little L)).congr fun p => Real.exp_log (by exact_mod_cast p.N_pos)

theorem D_sublight (i : Samples L) : Sublight (fun p => (p.D i : ℝ)) :=
  (N_sublight L).nat_mono (fun p => p.D_le_N i)

end Pace

/-! ## Rounding and growth -/

namespace Seed

open Pace
variable {L : ℕ} (p : Pace L)

theorem rounded (L : ℕ) : ∀ᶠ p in fast L, Rounded p := by
  have h : 0 < (2 : ℕ) ^ (L^2) := by positivity
  filter_upwards [eventually_dvd L h, eventually_dvd L (pow_pos h 2),
    eventually_dvd L (pow_pos h 5)] with p h1 h2 h5
  have he (i) : (extra p i : ℝ) = lam L * p.D i := by
    rw [extra, Nat.cast_div_charZero (h1 i), lam]
    push_cast
    ring
  constructor
  · exact he
  · intro s i
    rw [growth, Nat.cast_add, he, Nat.cast_mul, Nat.cast_div_charZero (h2 i), lam]
    push_cast
    rw [inv_pow]
    ring
  · intro i
    have dv : ((2 ^ (L^2))^5) ∣ slowLen p i := dvd_mul_of_dvd_right (h5 i) _
    rw [slowGrowth, Nat.cast_div_charZero dv, lam]
    push_cast
    rw [inv_pow]
    ring

theorem Rounded.Dplus_eq {p : Pace L} (h : Rounded p) (i) :
    (Dplus p i : ℝ) = (1 + lam L) * p.D i := by
  rw [Dplus, Nat.cast_add, h.extra_eq]
  ring

theorem slowLen_pos (i) : 0 < slowLen p i := mul_pos (pow_pos (m_pos _) _) (p.D_pos i)

theorem growth_mono {s t : ℕ} (h : s ≤ t) (i) : growth p s i ≤ growth p t i := by
  unfold growth; gcongr

theorem extra_le_growth (s i) : extra p i ≤ growth p s i := Nat.le_add_right ..

theorem growth_le (s i) : growth p s i ≤ (1+s) * p.D i := by
  rw [growth, add_mul, one_mul]
  exact Nat.add_le_add (extra_le ..) (Nat.mul_le_mul_left _ (Nat.div_le_self ..))

theorem eventually_growth :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, ∀ s ≤ depth L, ∀ i,
      growth p s i ≤ 2 * extra p i := by
  filter_upwards [(lam_poly 8).eventually (ge_mem_nhds zero_lt_one)] with L h
  filter_upwards [rounded L] with p hp s hs i
  apply le_trans (growth_mono p hs i)
  rw [← Nat.cast_le (α := ℝ), hp.growth_eq, Nat.cast_mul,
    hp.extra_eq, ← mul_assoc (↑(2:ℕ) : ℝ), depth]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right h (lam_pos L).le]

/-! ## Seed dimensions -/

theorem slowLen_little_light (i : Samples L) :
    (fun p => (slowLen p i : ℝ)) =o[fast L] light := by
  simpa only [slowLen, Nat.cast_mul] using (D_little_light i).const_mul_left (↑(m L ^ 100) : ℝ)

theorem slowLen_sublight (i : Samples L) : Sublight (fun p => (slowLen p i : ℝ)) := by
  simp only [slowLen, Nat.cast_mul]
  exact (Sublight.const _).mul (D_sublight i)

theorem slowGrowth_sublight (i : Samples L) : Sublight (fun p => (slowGrowth p i : ℝ)) :=
  (slowLen_sublight i).nat_mono (fun p => slowGrowth_le p i)

theorem extra_sublight (i : Samples L) : Sublight (fun p => (extra p i : ℝ)) :=
  (D_sublight i).nat_mono (fun p => extra_le p i)

theorem Dplus_sublight (i : Samples L) : Sublight (fun p => (Dplus p i : ℝ)) := by
  simp only [Dplus, Nat.cast_add]
  exact (D_sublight i).add (extra_sublight i)

theorem growth_sublight (s) (i : Samples L) : Sublight (fun p => (growth p s i : ℝ)) := by
  refine Sublight.nat_mono ?_ (fun p => growth_le p s i)
  simp only [Nat.cast_mul]
  exact (Sublight.const _).mul (D_sublight i)

theorem orders_sublight {g e : Pace L → ℕ}
    (hg : Sublight (fun p => (g p : ℝ))) (he : Sublight (fun p => (e p : ℝ))) :
    Sublight (fun p => (Fintype.card (Orders (g p) (e p)) : ℝ)) := by
  refine Sublight.nat_mono ?_ (fun p => Fintype.card_le_of_embedding Orders.bound)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact (hg.add (Sublight.const 1)).mul ((hg.add he).add (Sublight.const 1))

theorem cellOps_sublight (L s : ℕ) :
    Sublight (fun p : Pace L => (Fintype.card (CellOps p s) : ℝ)) := by
  simp only [CellOps, Fintype.card_prod, Fintype.card_pi, Nat.cast_mul, Nat.cast_prod]
  refine (Sublight.const _).mul ?_
  apply Sublight.prod
  exact fun i _ => orders_sublight (growth_sublight s i) (extra_sublight i)

theorem scalar_A_sublight (L s : ℕ) :
    Sublight (fun p : Pace L => (Fintype.card (scalarShape p s).A : ℝ)) := by
  simp only [scalarShape, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
  apply Sublight.prod
  exact fun _ _ => Sublight.prod (fun i _ => D_sublight i)

theorem scalar_B_sublight (L s : ℕ) :
    Sublight (fun p : Pace L => (Fintype.card (scalarShape p s).B : ℝ)) := by
  simp only [scalarShape, Fintype.card_pi, Nat.cast_prod]
  exact Sublight.prod (fun _ _ => cellOps_sublight L s)

theorem scalar_C_sublight (L s : ℕ) :
    Sublight (fun p : Pace L => (Fintype.card (scalarShape p s).C : ℝ)) := by
  simp only [scalarShape, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
  apply Sublight.prod
  exact fun _ _ => Sublight.prod (fun i _ => Dplus_sublight i)

theorem scalar_sublight (L s : ℕ) :
    Sublight (fun p : Pace L => (Fintype.card (scalarShape p s).Idx : ℝ)) := by
  simp only [Shape.Idx, Fintype.card_prod, Nat.cast_mul]
  exact (Sublight.const _).mul ((scalar_A_sublight L s).mul
    ((scalar_B_sublight L s).mul (scalar_C_sublight L s)))

variable (d : Type) [Fintype d]

theorem simplex_sublight {n : Pace L → ℕ} (hn : Sublight (fun p => (n p : ℝ))) :
    Sublight (fun p => (Fintype.card (Simplex d (n p)) : ℝ)) := by
  simp only [Simplex.card]
  refine Sublight.nat_mono ?_ (fun p => Nat.choose_le_pow _ _)
  simp only [Nat.cast_pow, Nat.cast_add]
  exact (hn.add (Sublight.const _)).pow _

theorem slowMono_sublight (L : ℕ) :
    Sublight (fun p : Pace L => (Fintype.card (SlowMono p d) : ℝ)) := by
  simp only [SlowMono, Fintype.card_pi, Nat.cast_prod]
  exact Sublight.prod (fun i _ => simplex_sublight d (slowLen_sublight i))

theorem slowOps_sublight (L : ℕ) :
    Sublight (fun p : Pace L => (Fintype.card (SlowOps p d) : ℝ)) := by
  simp only [SlowOps, Fintype.card_pi, Fintype.card_prod, Nat.cast_prod, Nat.cast_mul]
  apply Sublight.prod
  intro i _
  have h := simplex_sublight d (slowGrowth_sublight i)
  exact h.mul h

theorem eventually_bundle_card (L : ℕ) :
    ∀ᶠ p in fast L, ∀ b : Bundle, b.Small p →
      (Fintype.card (b.shape p d).Idx : ℝ) ≤ Real.exp (0.05 * p.light) := by
  have h := ((slowMono_sublight d L).pow 2).mul (slowOps_sublight d L)
  filter_upwards [h.bound (by norm_num : (0:ℝ) < 0.01)] with p hp b hb
  simp only [Bundle.shape, Shape.Idx, Fintype.card_prod, Nat.cast_mul]
  have hw : 1 ≤ (Fintype.card b.W : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := b.W)
  calc
    _ = ((Fintype.card (SlowMono p d) : ℝ)^2 * Fintype.card (SlowOps p d)) *
          ((Fintype.card b.A : ℝ)^4 * (Fintype.card b.W : ℝ)^2) := by ring
    _ ≤ Real.exp (0.01 * p.light) *
          ((Fintype.card b.A : ℝ)^4 * (Fintype.card b.W : ℝ)^4) := by gcongr; decide
    _ ≤ Real.exp (0.01 * p.light) * Real.exp (p.light / 100) ^ 4 := by
      rw [← mul_pow]
      gcongr
      exact hb
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast <;> ring

/-! ## Heights -/

variable {S : Type} [SeminormedCommRing S] [NormOneClass S]

theorem norm_pascal {x : S} {c : ℝ} (hc : 1 ≤ c) (hx : ‖x‖ ≤ c) (k i : ℕ) :
    ‖pascal x k i‖ ≤ (2*c)^i := by
  rw [pascal, ← nsmul_eq_mul, mul_pow]
  apply le_trans norm_nsmul_le
  apply mul_le_mul (by exact_mod_cast Nat.choose_le_two_pow i k) _ (norm_nonneg _) (by positivity)
  exact (norm_pow_le ..).trans ((pow_le_pow_left₀ (norm_nonneg x) hx _).trans
    (pow_le_pow_right₀ hc (Nat.sub_le ..)))

theorem norm_op {x : S} {c : ℝ} (hc : 1 ≤ c) (hx : ‖x‖ ≤ c) (a b k i : ℕ) :
    ‖op x a b k i‖ ≤ (4*c)^i := by
  rw [op]
  split
  · by_cases h : k-b+a ≤ i
    · rw [← nsmul_eq_mul, show 4*c = 2 * (2*c) by ring, mul_pow]
      apply le_trans norm_nsmul_le
      exact mul_le_mul
        (by exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) h))
        (norm_pascal hc hx _ _) (norm_nonneg _) (by positivity)
    rw [pascal, Nat.choose_eq_zero_of_lt (lt_of_not_ge h), Nat.cast_zero, zero_mul, mul_zero, norm_zero]
    positivity
  · rw [norm_zero]; positivity

omit [NormOneClass S] in
theorem norm_step {s : ℕ} {x : Vars L → S} {c : ℝ} (hx : ∀ v, ‖x v‖ ≤ c)
    (z : Offset L s) (i : Samples L) :
    ‖step x z i‖ ≤ r L * (K L s * c) := by
  unfold step
  calc
    _ ≤ ∑ _l : Lane L, (K L s * c : ℝ) := by
      apply norm_sum_le_of_le
      intro l _
      rw [← zsmul_eq_mul]
      have hz : ‖(z l).val‖ ≤ (K L s : ℝ) := by
        rw [Int.norm_eq_abs, abs_le]
        exact_mod_cast (show -(K L s : ℤ) ≤ (z l).val ∧ (z l).val ≤ (K L s : ℤ) from (z l).property)
      exact (norm_zsmul_le ..).trans (mul_le_mul hz (hx _) (norm_nonneg _) (by positivity))
    _ = _ := by simp [Lane]

theorem prod_norm_bound {ι : Type*} {f : ι → S} {b : ι → ℝ} {s : Finset ι}
    (h : ∀ i ∈ s, ‖f i‖ ≤ b i) :
    ‖∏ i ∈ s, f i‖ ≤ ∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (norm_mul_le ..).trans
      (mul_le_mul h.1 (ih h.2) (norm_nonneg _) ((norm_nonneg _).trans h.1))

theorem scalarHeight_sublight (L s : ℕ) (c : ℝ) :
    Sublight (fun p : Pace L => scalarHeight p s c) := by
  apply Sublight.prod
  intro _ _
  exact Sublight.prod (fun i _ => Sublight.const_pow (D_little_light i) _)

theorem norm_scalarAt {x : Vars L → S} {c : ℝ} (hx : ∀ v, ‖x v‖ ≤ c)
    (s : ℕ) (z : (scalarShape p s).Idx) :
    ‖scalarAt p s x z‖ ≤ scalarHeight p s c := by
  unfold scalarAt scalarHeight
  dsimp only
  apply prod_norm_bound
  intro j _
  apply prod_norm_bound
  intro i _
  exact le_trans
    (norm_op (le_max_left 1 _) ((norm_step hx ..).trans (le_max_right ..)) _ _ _ _)
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_left ..))
      (z.2.1 j i).isLt.le)

theorem slowHeight_sublight (L : ℕ) : Sublight (fun p : Pace L => slowHeight p d) := by
  apply Sublight.prod
  intro i _
  exact Sublight.prod (fun _ _ => Sublight.const_pow (slowLen_little_light i) _)

theorem norm_slow (b : SlowOps p d) (k i : SlowMono p d) :
    ‖(slow b k i : S)‖ ≤ slowHeight p d := by
  apply prod_norm_bound
  intro a _
  apply prod_norm_bound
  intro j _
  apply le_trans (norm_op (le_refl 1) (by simp) _ _ _ _)
  rw [mul_one]
  exact pow_le_pow_right₀ (by norm_num) ((i a).le j)

theorem norm_bundle (b : Bundle) (z) :
    ‖b.tensorOver p d S z‖ ≤ slowHeight p d := by
  unfold Bundle.tensorOver
  dsimp only
  split
  · apply norm_slow
  · rw [norm_zero]
    unfold slowHeight
    positivity

end Seed
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Core_PumpBound
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coefficient estimates for block pumps

Entries of the matrices may be large or small, with a budget consisting
of an input cost minus an output cost per variable. The resulting
bounds respect charges. The extra overhead for collecting coefficients
depends only on the number of selected lanes and selected total degree,
not the number of samples.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open MvPolynomial
open Real (exp)
open scoped NNReal

variable {ι ℓ σ : Type*} [Fintype ι]
  (e : ι ↪ ℓ)

section Mass

variable [Fintype σ]

lemma selectedDegree_le [Fintype ℓ] (d : ℓ × σ →₀ ℕ) :
    selectedDegree e d ≤ d.degree := by
  classical
  rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type_right]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sum_eq_block_add_off e]
  exact Nat.le_add_right ..

lemma SameGrade.selectedDegree_eq {e : ι ↪ ℓ} {a b : ℓ × σ →₀ ℕ}
    (h : SameGrade e a b) : selectedDegree e a = selectedDegree e b := by
  unfold selectedDegree
  rw [h.block]

lemma card_le_exp_of_sameGrade {s : Finset (ℓ × σ →₀ ℕ)} {d : ℓ × σ →₀ ℕ}
    (h : ∀ a ∈ s, SameGrade e a d) :
    (s.card : ℝ) ≤ exp (Fintype.card ι * (selectedDegree e d : ℝ)) := by
  classical
  let f (a : ↥s) (i : σ) (j : ι) : Fin (blockDeg e d i + 1) := ⟨a.val (e j, i), by
    rw [← (h _ a.property).block]
    exact Nat.lt_succ_of_le
      (Finset.single_le_sum (f := fun k => a.val (e k, i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))⟩
  have hi : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    ext ⟨l, i⟩
    by_cases hl : l ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hl
      exact congrArg Fin.val (congrFun (congrFun hab i) j)
    · rw [(h _ a.property).off l hl, (h _ b.property).off l hl]
  have hsize := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_coe, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsize
  refine (Nat.cast_le (α := ℝ)).mpr hsize |>.trans ?_
  unfold selectedDegree
  rw [Nat.cast_sum, Finset.mul_sum, Real.exp_sum, Nat.cast_prod]
  refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
  rw [Real.exp_nat_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _

variable (w : σ → ℕ)

lemma selectedDegree_mul_le_blockMass {b : ℝ} (hw : ∀ i, b ≤ w i)
    (d : ℓ × σ →₀ ℕ) :
    b * (selectedDegree e d : ℝ) ≤ blockMass e w d := by
  rw [blockMass_eq_sum, selectedDegree, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw i) (Nat.cast_nonneg _)

lemma charge_mono {μ ν : ι → ℝ} (h : ∀ j, μ j ≤ ν j) (d : ℓ × σ →₀ ℕ) :
    charge e w μ d ≤ charge e w ν d :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j) (laneMass_nonneg ..)

lemma charge_const (c : ℝ) (d : ℓ × σ →₀ ℕ) :
    charge e w (fun _ => c) d = c * blockMass e w d := by
  rw [charge, blockMass, Finset.mul_sum]

lemma charge_ite [DecidableEq ι] (j : ι) (c : ℝ) (d : ℓ × σ →₀ ℕ) :
    charge e w (fun k => if k = j then c else 0) d = c * laneMass w d (e j) := by
  simp [charge, ite_mul]

lemma charge_add (ν : ι → ℝ) (a b : ℓ × σ →₀ ℕ) :
    charge e w ν (a + b) = charge e w ν a + charge e w ν b := by
  simp [charge, laneMass_add, mul_add, Finset.sum_add_distrib]

lemma charge_single (ν : ι → ℝ) (i : σ) (j : ι) (n : ℕ) :
    charge e w ν (Finsupp.single (e j, i) n) = ν j * (w i * (n : ℝ)) := by
  classical
  rw [charge, Finset.sum_eq_single j]
  · simp [laneMass, Finsupp.single_apply]
  · intro k _ hkj
    simp [laneMass, hkj.symm]
  · simp

end Mass

section Algebra

variable {R : Type*} [CommRing R] (M : σ → Matrix ι ι R)

lemma pump_mem_coeffsSubring {s : Subring R}
    (hM : ∀ i j k, M i j k ∈ s)
    {f : MvPolynomial (ℓ × σ) R} (hf : f ∈ coeffsSubring _ s) :
    pump e M f ∈ coeffsSubring _ s := by
  have hp : pump e M = bind₁ (fun x => pump e M (X x)) :=
    algHom_ext fun x => by rw [bind₁_X_right]
  rw [hp]
  refine bind₁_mem_coeffsSubring hf ?_
  rintro ⟨l, i⟩
  by_cases hl : l ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hl
    rw [pump_X]
    exact sum_mem fun k _ =>
      mul_mem (C_mem_coeffsSubring.mpr (hM ..)) (X_mem_coeffsSubring _)
  · rw [pump_X_off _ _ hl]
    exact X_mem_coeffsSubring _

lemma charge_eq_of_pump_monomial [Fintype σ]
    (w : σ → ℕ) (ν : ι → ℝ) (hM : ∀ i j k, ν j ≠ ν k → M i j k = 0)
    {a d : ℓ × σ →₀ ℕ} {r : R} (h : coeff d (pump e M (monomial a r)) ≠ 0) :
    charge e w ν a = charge e w ν d := by
  obtain ⟨c, hc, he⟩ := mem_support_pump_rel e M
    (fun x y => charge e w ν x = charge e w ν y)
    (fun _ => rfl)
    (fun h1 h2 => by rw [charge_add, charge_add, h1, h2])
    (fun i j k h => by
      have hν : ν j = ν k := of_not_not fun hn => h (hM _ _ _ hn)
      rw [charge_single, charge_single, hν])
    (mem_support_iff.mpr h)
  exact eq_of_mem_support_monomial hc ▸ he

end Algebra

section Norm

variable {R : Type*} [CommRing R] (v : AbsoluteValue R ℝ)
  (M : σ → Matrix ι ι R)

lemma l1_pump_le {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
    {v : F} (hone : v 1 = 1) {r s : ℓ × σ → ℝ≥0}
    (hM : ∀ i j, ∑ k, v (M i j k) * (s (e k, i) : ℝ) ≤ r (e j, i))
    (hoff : ∀ l, l ∉ Set.range e → ∀ i, s (l, i) ≤ r (l, i))
    (f : MvPolynomial (ℓ × σ) R) :
    l1 v s (pump e M f) ≤ l1 v r f := by
  have hp : pump e M = bind₁ (fun x => pump e M (X x)) :=
    algHom_ext fun x => by rw [bind₁_X_right]
  rw [hp]
  refine l1_bind₁_le ?_ f
  rintro ⟨l, i⟩
  by_cases hl : l ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hl
    rw [pump_X]
    exact (map_sum_le_sum ..).trans (by
      simpa [C_mul_X_eq_monomial, l1_monomial, radiusWeight_single] using hM i j)
  · rw [pump_X_off _ _ hl, l1_X, hone, one_mul]
    exact hoff l hl i

local instance instRingSeminormClassAbsoluteValueReal_solutions : RingSeminormClass (AbsoluteValue R ℝ) R ℝ where
  map_zero := map_zero
  map_add_le_add := fun v => v.add_le
  map_neg_eq_map := fun v => v.map_neg
  map_mul_le_mul := fun v a b => (map_mul v a b).le

variable (w : σ → ℕ)

set_option backward.isDefEq.respectTransparency false in
omit [Fintype ι] in
private lemma chargeRadius_apply (C : ℝ) (ν : ι → ℝ) (j : ι) (i : σ) :
    (chargeRadius e w C ν (e j, i) : ℝ) = exp (C - ν j * w i) := by
  simp [chargeRadius, e.injective.extend_apply]
  rfl

omit [Fintype ι] in
private lemma chargeRadius_off (C : ℝ) (ν : ι → ℝ) {l : ℓ}
    (hl : l ∉ Set.range e) (i : σ) :
    chargeRadius e w C ν (l, i) = 1 :=
  Function.extend_apply' _ _ _ hl

variable [Fintype σ] [Fintype ℓ]

private lemma radiusWeight_chargeRadius (C : ℝ) (ν : ι → ℝ) (a : ℓ × σ →₀ ℕ) :
    radiusWeight (chargeRadius e w C ν) a =
      exp (C * selectedDegree e a - charge e w ν a) := by
  classical
  simp only [selectedDegree, blockDeg, charge, laneMass, Nat.cast_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib, Real.exp_sum,
    radiusWeight, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type]
  rw [← Finset.prod_mul_prod_compl (Finset.univ.map e), Finset.prod_map]
  rw [Finset.prod_eq_one (s := (Finset.univ.map e)ᶜ), mul_one]
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [chargeRadius_apply, ← Real.exp_nat_mul]
    congr 1
    ring
  · intro l hl
    have : l ∉ Set.range e := by simpa [Set.mem_range] using hl
    simp [chargeRadius_off _ _ _ _ this]

variable [Nontrivial R] {M} {R₀ : ℝ}

/--
Charge separation: ν denotes a cost subtracted at the source
and χ a cost added at the destination.
-/
lemma abv_coeff_pump_monomial (ν χ : ι → ℝ)
    (hM : ∀ i j k, v (M i j k) ≤ exp (R₀ + (χ k - ν j) * w i))
    (a d : ℓ × σ →₀ ℕ) :
    v (coeff d (pump e M (monomial a 1))) ≤
      exp ((R₀ + Fintype.card ι) * selectedDegree e a -
        charge e w ν a + charge e w χ d) := by
  let C : ℝ := R₀ + Fintype.card ι
  have hl := coeff_weight_le_l1 v (chargeRadius e w 0 χ) d (pump e M (monomial a 1))
  have hl' : l1 v (chargeRadius e w 0 χ) (pump e M (monomial a 1)) ≤
      l1 v (chargeRadius e w C ν) (monomial a 1) := by
    refine l1_pump_le e M (map_one v) ?_ ?_ _
    · intro i j
      simp only [chargeRadius_apply]
      calc
        _ ≤ ∑ _k : ι, exp (R₀ - ν j * w i) := by
          refine Finset.sum_le_sum fun k _ =>
            (mul_le_mul_of_nonneg_right (hM i j k) (Real.exp_pos _).le).trans ?_
          rw [← Real.exp_add]
          exact le_of_eq (congrArg exp (by ring))
        _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            show C = (Fintype.card ι : ℝ) + R₀ from add_comm .., add_sub_assoc,
            Real.exp_add]
          exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _ |>.trans' (le_add_of_nonneg_right zero_le_one))
            (Real.exp_pos _).le
    · intro l hl i
      simp [chargeRadius_off _ _ _ _ hl]
  rw [radiusWeight_chargeRadius, zero_mul, zero_sub, Real.exp_neg, ← div_eq_mul_inv] at hl
  rw [l1_monomial, map_one v, one_mul, radiusWeight_chargeRadius] at hl'
  rw [Real.exp_add]
  exact (div_le_iff₀ (Real.exp_pos _)).mp (hl.trans hl')

variable {d : ℓ × σ →₀ ℕ} {f : MvPolynomial (ℓ × σ) R} {B : ℝ}

omit [Nontrivial R] [Fintype ℓ] in
lemma abv_coeff_pump_of_term_le
    (hf : ∀ a ∈ f.support, SameGrade e a d →
      coeff d (pump e M (monomial a 1)) ≠ 0 →
      v (coeff a f * coeff d (pump e M (monomial a 1))) ≤ exp B) :
    v (coeff d (pump e M f)) ≤ exp (Fintype.card ι * (selectedDegree e d : ℝ) + B) := by
  classical
  let s := f.support.filter fun a => coeff d (pump e M (monomial a 1)) ≠ 0
  rw [coeff_pump, ← Finset.sum_subset (show s ⊆ f.support from Finset.filter_subset ..)]
  · have hgrade a (ha : a ∈ s) := sameGrade_of_pump_monomial (Finset.mem_filter.mp ha).2
    rw [Real.exp_add]
    refine (v.sum_le ..).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (card_le_exp_of_sameGrade e hgrade)
      (Real.exp_pos _).le)
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun a ha =>
      hf a (Finset.mem_filter.mp ha).1 (hgrade a ha) (Finset.mem_filter.mp ha).2
  · intro a ha h
    have : coeff d (pump e M (monomial a 1)) = 0 := by
      by_contra hn
      exact h (Finset.mem_filter.mpr ⟨ha, hn⟩)
    rw [this, mul_zero]

lemma abv_coeff_pump_charge (ν χ : ι → ℝ)
    (hM : ∀ i j k, v (M i j k) ≤ exp (R₀ + (χ k - ν j) * w i))
    (hf : ∀ a ∈ f.support, SameGrade e a d →
      coeff d (pump e M (monomial a 1)) ≠ 0 →
      v (coeff a f) ≤ exp (B + charge e w ν a)) :
    v (coeff d (pump e M f)) ≤
      exp (B + charge e w χ d + (R₀ + 2 * Fintype.card ι) * selectedDegree e d) := by
  have heq : B + charge e w χ d + (R₀ + 2 * Fintype.card ι) * selectedDegree e d =
      Fintype.card ι * (selectedDegree e d : ℝ) +
      (B + charge e w χ d + (R₀ + Fintype.card ι) * selectedDegree e d) := by ring
  rw [heq]
  refine abv_coeff_pump_of_term_le _ _ ?_
  intro a ha hgr hne
  rw [map_mul]
  refine (mul_le_mul (hf a ha hgr hne) (abv_coeff_pump_monomial e v w ν χ hM a d)
    (v.nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, hgr.selectedDegree_eq]
  exact le_of_eq (congrArg exp (by ring))

lemma abv_coeff_pump {A : ℝ}
    (hM : ∀ i j k, v (M i j k) ≤ exp (R₀ + A * w i))
    (hf : ∀ a ∈ f.support, SameGrade e a d →
      coeff d (pump e M (monomial a 1)) ≠ 0 → v (coeff a f) ≤ exp B) :
    v (coeff d (pump e M f)) ≤
      exp (B + A * blockMass e w d + (R₀ + 2 * Fintype.card ι) * selectedDegree e d) := by
  rw [← charge_const]
  refine abv_coeff_pump_charge e v w (fun _ => 0) _ ?_ ?_
  · simpa only [sub_zero] using hM
  · simpa only [charge_const, zero_mul, add_zero] using hf

lemma abv_coeff_pump_fixed
    (hM : ∀ i j k, v (M i j k) ≤ exp R₀)
    (hf : ∀ a ∈ f.support, SameGrade e a d →
      coeff d (pump e M (monomial a 1)) ≠ 0 → v (coeff a f) ≤ exp B) :
    v (coeff d (pump e M f)) ≤
      exp (B + (R₀ + 2 * Fintype.card ι) * selectedDegree e d) := by
  simpa using abv_coeff_pump (A := 0) (R₀ := R₀) e v (fun _ => 0) (by simpa using hM) hf

end Norm

section Damp

/-- Multivariate geometric series bound. -/
lemma _root_.Finsupp.sum_pow_degree_le [Fintype σ] {r : ℝ}
    (h0 : 0 ≤ r) (h1 : r < 1) (s : Finset (σ →₀ ℕ)) :
    ∑ d ∈ s, r ^ d.degree ≤ ((1 - r)⁻¹)^Fintype.card σ := by
  classical
  let t (i : σ) := Finset.range (s.sup (fun d => d i) + 1)
  let emb : (σ →₀ ℕ) ↪ (σ → ℕ) := ⟨_, DFunLike.coe_injective⟩
  calc
    _ = ∑ x ∈ s.map emb, ∏ i, r ^ x i := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finsupp.degree_eq_sum, Finset.prod_pow_eq_pow_sum]
      rfl
    _ ≤ ∑ x ∈ Fintype.piFinset t, ∏ i, r ^ x i := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hx
      exact Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun d => d i) hd))
    _ ≤ _ := by
      rw [← Finset.prod_univ_sum t (fun _ n => r ^ n), ← Finset.card_univ,
        ← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg h0 _) fun i _ => ?_
      rw [inv_eq_one_div, le_div_iff₀ (sub_pos.mpr h1)]
      unfold t
      rw [geom_sum_mul_neg]
      exact sub_le_self _ (pow_nonneg h0 _)

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {R : Type*} [SeminormedCommRing R] {b : ℝ}

lemma damp_C (b : ℝ) (r : R) :
    damp b (C r : MvPolynomial σ R) = ‖r‖ :=
  l1_C ..

lemma damp_le_norm (hb : 0 ≤ b) (f : MvPolynomial σ R) :
    damp b f ≤ ‖f‖ := by
  rw [damp, norm_eq_l1]
  refine (l1_le_of_radiusWeight_le (A := 1) _ ?_).trans (mul_one _).le
  intro d _
  erw [radiusWeight_const]
  exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb))

set_option backward.isDefEq.respectTransparency false in
lemma norm_coeff_le_of_damp {f : MvPolynomial σ R} {A : ℝ}
    (h : damp b f ≤ exp A) (d : σ →₀ ℕ) :
    ‖coeff d f‖ ≤ exp (A + b * d.degree) := by
  unfold damp at h
  have he := (coeff_weight_le_l1 _ _ d f).trans h
  rw [radiusWeight_const] at he
  change ‖coeff d f‖ * exp (-b) ^ d.degree ≤ exp A at he
  rw [Real.exp_neg, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at he
  rwa [Real.exp_add, mul_comm b, Real.exp_nat_mul]

set_option backward.isDefEq.respectTransparency false in
lemma damp_le_exp_card [Fintype σ] (hb : 1 ≤ b)
    {f : MvPolynomial σ R} (hf : ∀ d, ‖coeff d f‖ ≤ 1) :
    damp b f ≤ exp (Fintype.card σ) := by
  have htwo : (2 : ℝ) ≤ exp 1 := by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1
  have hr : exp (-b) ≤ 2⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr (htwo.trans (Real.exp_le_exp.mpr hb))
  erw [damp, l1_apply]
  simp only [radiusWeight_const]
  refine le_trans (b := ∑ d ∈ f.support, exp (-b) ^ d.degree) ?_ ?_
  · exact Finset.sum_le_sum fun d _ =>
      mul_le_of_le_one_left (pow_nonneg (Real.exp_pos _).le _) (hf d)
  · refine (Finsupp.sum_pow_degree_le (Real.exp_pos _).le (by linarith) _).trans ?_
    have hpos : 0 < 1 - exp (-b) := by linarith
    have h : (1 - exp (-b))⁻¹ ≤ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      linarith
    simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by positivity)
      (h.trans htwo) (Fintype.card σ)

lemma damp_pump_le [NormOneClass R] {M : σ → Matrix ι ι R} (hb : 0 ≤ b)
    (hM : ∀ i j, ∑ k, ‖M i j k‖ ≤ exp b)
    (f : MvPolynomial (ℓ × σ) R) :
    damp b (pump e M f) ≤ ‖f‖ := by
  rw [damp, norm_eq_l1]
  refine l1_pump_le e M (by exact norm_one) ?_ ?_ _
  · intro i j
    rw [← Finset.sum_mul]
    change (∑ k, ‖M i j k‖) * exp (-b) ≤ 1
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr (hM i j)
  · intro l _ i
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)

end Damp

lemma norm_coeff_pump_of_damp {K : Type*} [NormedField K] [Fintype ℓ] [Fintype σ]
    {M : σ → Matrix ι ι K} {R A b : ℝ} (w : σ → ℕ)
    (hM : ∀ i j k, ‖M i j k‖ ≤ exp (R + A * w i))
    {f : MvPolynomial (ℓ × σ) K} {B : ℝ} (hf : damp b f ≤ exp B)
    (d : ℓ × σ →₀ ℕ) :
    ‖coeff d (pump e M f)‖ ≤
      exp (B + b * d.degree + A * blockMass e w d +
        (R + 2 * Fintype.card ι) * selectedDegree e d) := by
  refine abv_coeff_pump e (NormedField.toAbsoluteValue K) w hM ?_
  intro a _ hgr _
  rw [← hgr.degree_eq]
  exact norm_coeff_le_of_damp hf a

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Boost_Stage
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.arch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inl _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inr _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.compound_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.mat_compound _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.mat_reindex _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qFinPlace_resPrime _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.supNormAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A stage of propagation by the product formula

The arithmetic heart of dual boosting. We pass from an integral
polynomial detected by a high jet to a conjugate with a not-too-small
low-view coefficient whose charge is favorable. See `Stage.propagate`. Also prepare
such stages and budgets asymptotically via the jet estimate.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Boost

open NumberField OAI.NumberTheory.Transcendence.Arith MvPolynomial Pace
open Real (exp)
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {K : Type} [Field K] [NumberField K] {i : RootI K}
  {n : Type} [Fintype n] [DecidableEq n]
  {cmp : Comparison K n} {S : Marks K}

section Bounds

open Filter

private lemma eventually_finAdj (D : KeyData i cmp S) (lo : ℕ) (p : S.finite) :
    ∀ᶠ R : ℝ in atTop, ∃ J c, FinAdj D lo R p J c := by
  let M := D.finiteTest p
  obtain ⟨b, hb, _, h⟩ := Place.exists_denominator
    (fun jk : n × n => M⁻¹ jk.1 jk.2) (Set.finite_range _)
  let J := (b : K) • M⁻¹
  let c := (b : K)⁻¹
  have hscale : ∀ᶠ R in atTop, p.val.abv c ≤ exp R :=
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  have hbound : ∀ᶠ R in atTop, ∀ v j k,
      ‖(D.Low lo (v, S.fin p) * J.map (i.embedding v)) j k‖ ≤ exp R := by
    simp only [eventually_all]; intros
    exact Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hscale, hbound] with R hs hd
  refine ⟨J, c, fun j k => h (j, k), ?_, hs, ?_, hd⟩
  · let := (D.unit_finiteTest p).invertible
    change ((b : K) • M⁻¹) * ((b : K)⁻¹ • M) = _
    rw [smul_mul_assoc, mul_smul_comm, smul_inv_smul₀ (by exact_mod_cast hb.ne'),
      Matrix.inv_mul_of_invertible]
  · intro v
    have : J.map (i.embedding v) = (b : ℂ) • (M.map (i.embedding v))⁻¹ := by
      rw [← map_matrix_inv]
      ext; simp [J]
    rw [this, mul_smul_comm]
    exact (D.Low_compat lo v p).smul _

lemma eventually_bounds (D : KeyData i cmp S) (hi : ℕ) {lo : ℕ} (hlo : 0 < lo) :
    ∀ᶠ R : ℝ in atTop, Bounds D hi lo R := by
  have hw : ∀ᶠ R : ℝ in atTop, ∀ u j, |D.wt u j| ≤ R / 2 := by
    simp only [eventually_all]
    intro u j
    filter_upwards [eventually_ge_atTop (2 * |D.wt u j|)] with R h
    linarith
  have hh : ∀ᶠ R in atTop, ∀ j, ∑ k, ‖D.High hi j k‖ ≤ exp R :=
    eventually_all.mpr fun j => Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  have hl : ∀ᶠ R in atTop, ∀ t j k, ‖(D.Low lo t)⁻¹ j k‖ ≤ exp R := by
    simp only [eventually_all]; intros
    exact Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  have hf : ∀ᶠ R in atTop, ∀ p, ∃ J c, FinAdj D lo R p J c :=
    eventually_all.mpr (eventually_finAdj D lo)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop D.κ,
      eventually_ge_atTop (Fintype.card n : ℝ), eventually_ge_atTop (2 * D.A),
      hw, hh, hl, hf]
    with R h1 hk hc hA hw hh hl hf
  exact ⟨hlo, h1, hk, hc, by linarith only [hA], hw, hh, hl, hf⟩

end Bounds

/-- Vanishing by the product formula; orientation at infinity suffices. -/
private lemma vanish {x : qbar} {a : ℝ} (ha : a < 0)
    (ha' : ∀ σ : qbar →+* ℂ, RootI.Good σ → ‖σ x‖ ≤ exp a)
    (hf : ∀ v : Emb qbar, v.base ≠ none → v.abv x ≤ 1) :
    x = 0 := by
  by_contra hx
  apply not_le.mpr ha
  rw [← Emb.product_formula x, ← Emb.mean_arch (K := ↥qbar) a]
  refine Emb.mean_mono (Emb.light_log x) (Emb.light_arch a) fun v => ?_
  rw [Real.log_le_iff_le_exp (v.abv.pos hx), Emb.arch]
  split
  · rename_i hv
    obtain ⟨base, σ⟩ := v
    change base = none at hv
    subst base
    by_cases hσ : RootI.Good σ
    · exact ha' σ hσ
    · have h := ha' _ (RootI.good_conj hσ)
      rw [RingHom.comp_apply, Complex.norm_conj] at h
      exact h
  · rw [Real.exp_zero]
    exact hf v ‹_›

variable {D : KeyData i cmp S} {hi lo : ℕ} {R : ℝ} {L : ℕ}

variable {p : Pace L} {X : Samples L → Matrix n n K} {e : n ↪ Lane L}
  {d : Vars L →₀ ℕ} {G : ℝ}

namespace Stage

variable (st : Stage D hi lo R p X e d G)
include st

lemma Rpos : 0 < R := zero_lt_one.trans_le st.one_le

lemma kGpos : 0 < D.κ * G := mul_pos D.κ_pos st.pos

lemma kG_le : D.κ * G ≤ R * G := mul_le_mul_of_nonneg_right st.kappa st.pos.le

lemma cost :
    (R + 2 * Fintype.card n) * selectedDegree e d ≤ (3 / 64) * D.κ * G := by
  have h := mul_le_mul
    (show R + 2 * Fintype.card n ≤ 3 * R by linarith only [st.card])
    (Nat.cast_le.mpr (selectedDegree_le e d)) (Nat.cast_nonneg _) (by linarith only [st.Rpos])
  linarith only [h, st.deg]

/-- Cost bound for taking an individual coefficient after a change of chart,
or the high jet after moving from the base variables. -/
lemma operator_bound {M : Samples L → Matrix n n ℂ}
    (hM : ∀ j a b, ‖M j a b‖ ≤ exp (R + R * p.w j))
    {b : Vars L →₀ ℕ} (hb : SameGrade e d b)
    {f : MvPolynomial (Vars L) ℂ} {C : ℝ} (hf : damp R f ≤ exp C) :
    ‖coeff b (pump e M f)‖ ≤ exp (C + 2 * R * G) := by
  refine (norm_coeff_pump_of_damp e p.w hM hf b).trans (Real.exp_le_exp.mpr ?_)
  rw [← hb.blockMass_eq, st.mass, ← hb.degree_eq, ← hb.selectedDegree_eq]
  linarith only [st.deg, st.cost, st.kG_le, st.kGpos]

lemma high_entries (j : Samples L) (a b : n) :
    ‖((X j).map (i.embedding D.star)) a b‖ ≤ exp (R + R * p.w j) := by
  rw [Matrix.map_apply, i.norm_embedding]
  refine ((st.sample j).bound (S.inf D.star) a b).trans (Real.exp_le_exp.mpr ?_)
  have hAR : D.A ≤ R := by linarith only [st.big, st.Rpos]
  exact (mul_le_mul_of_nonneg_right hAR (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_left st.Rpos.le)

lemma low_entries (t : InfinitePlace K × S) (j : Samples L) (a b : n) :
    ‖(D.Low lo t)⁻¹ a b‖ ≤ exp (R + R * p.w j) :=
  (st.low t a b).trans (Real.exp_le_exp.mpr
    (le_add_of_nonneg_right (mul_nonneg st.Rpos.le (Nat.cast_nonneg _))))

/-- Local decay at a marked place, given small coefficients through
half the target slope. -/
private lemma decay {F : Type} [Field F] (v : AbsoluteValue F ℝ)
    (u : S) {M : Samples L → Matrix n n F}
    (hM : ∀ j a b, v (M j a b) ≤ exp R * ‖D.eval i u (X j) a b‖)
    {f : MvPolynomial (Vars L) F}
    (hf : ∀ a, SameGrade e d a → v (coeff a f) ≤ exp (D.κ / 4 * G))
    (htiny : ∀ a, SameGrade e d a → charge e p.w (D.wt u) a ≤ D.κ / 2 * G →
      v (coeff a f) ≤ exp (-2 * R * G)) :
    v (coeff d (pump e M f)) ≤ exp (-D.κ / 8 * G) := by
  let χ (b : n) := if b = D.k then R else 0
  have hentry j a b : v (M j a b) ≤ exp (R + (χ b - D.wt u a) * p.w j) := by
    rw [Real.exp_add]
    refine (hM ..).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    by_cases h : b = D.k
    · have : D.A ≤ χ b - D.wt u a := by
        simp only [χ, h, ↓reduceIte]
        linarith only [st.big, (abs_le.mp (st.abswt u a)).2]
      exact ((st.sample j).eval_le u a b).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)))
    · simpa [χ, h] using (st.sample j).small u a b h
  have hcoeff a (ha : SameGrade e d a) :
      v (coeff a f) ≤ exp (-D.κ / 4 * G + charge e p.w (D.wt u) a) := by
    by_cases h : charge e p.w (D.wt u) a ≤ D.κ / 2 * G
    · have hwt (j : n) : -R ≤ D.wt u j := by
        linarith only [(abs_le.mp (st.abswt u j)).1, st.Rpos]
      have hl := charge_mono e p.w hwt a
      rw [charge_const, ← ha.blockMass_eq, st.mass] at hl
      exact (htiny a ha h).trans
        (Real.exp_le_exp.mpr (by linarith only [hl, st.kG_le, st.kGpos]))
    · exact (hf a ha).trans (Real.exp_le_exp.mpr (by linarith only [h]))
  refine (abv_coeff_pump_charge e v p.w (D.wt u) χ hentry
    (fun a _ ha _ => hcoeff a ha.symm)).trans (Real.exp_le_exp.mpr ?_)
  unfold χ
  rw [charge_ite]
  linarith only [st.cost, st.last, st.kGpos]

/-- Factor an arbitrary change from base coordinates via low coordinates. -/
lemma via_low (t : InfinitePlace K × S) (M : Samples L → Matrix n n ℂ)
    (f : MvPolynomial (Vars L) ℂ) :
    pump e M f =
      pump e (fun j => D.Low lo t * M j)
        (pump e (fun _ => (D.Low lo t)⁻¹) f) := by
  let := (D.unit_Low st.lo_pos t).invertible
  rw [pump_pump]
  congr 2
  funext j
  rw [Pi.mul_apply, ← mul_assoc, Matrix.inv_mul_of_invertible, one_mul]

variable {P : MvPolynomial (Vars L) qbar}
  (hint : ∀ a, IsIntegral ℤ (coeff a P))
  (hhouse : ∀ σ : qbar →+* ℂ, damp R (map σ P) ≤ exp (D.κ / 8 * G))
  (htiny : ∀ σ t, D.views σ t → ∀ a,
    SameGrade e d a → charge e p.w (D.wt t.2) a ≤ D.κ / 2 * G →
      ‖coeff a (pump e (fun _ => (D.Low lo t)⁻¹) (map σ P))‖ ≤ exp (-2 * R * G))

include hhouse htiny in
private lemma decay_arch (σ : qbar →+* ℂ) (hσ : RootI.Good σ) :
    ‖σ (coeff d (pump e (fun j => (X j).map (i.embedQ D.star)) P))‖ ≤
      exp (-D.κ / 8 * G) := by
  let v := i.move D.star σ
  let t := (v, S.inf v)
  rw [← coeff_map, map_pump, st.via_low t]
  refine st.decay (NormedField.toAbsoluteValue ℂ) (S.inf v) ?_ ?_
    (htiny σ t ⟨hσ, rfl⟩)
  · intro j a b
    have hmap : ((X j).map (i.embedQ D.star)).map σ = (X j).map (i.embedding v) := by
      rw [i.embedding_move _ hσ]; rfl
    rw [hmap, D.norm_eval_inf, KeyData.Low, smul_mul_assoc, Matrix.smul_apply]
    change ‖(lo : ℂ)⁻¹ • (D.chart t.1 t.2 * (X j).map ⇑(i.embedding v)) a b‖ ≤ _
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have h1 : (1 : ℝ) ≤ lo := by exact_mod_cast st.lo_pos
    exact mul_le_mul_of_nonneg_right
      ((inv_le_one_of_one_le₀ h1).trans (Real.one_le_exp st.Rpos.le)) (norm_nonneg _)
  · intro a ha
    have hM (j : Samples L) z b : ‖(D.Low lo t)⁻¹ z b‖ ≤ exp (R + 0 * p.w j) := by
      simpa using st.low t z b
    refine (norm_coeff_pump_of_damp e p.w hM (hhouse σ) a).trans (Real.exp_le_exp.mpr ?_)
    rw [← ha.degree_eq, ← ha.selectedDegree_eq]
    linarith only [st.deg, st.cost, st.kGpos]

include htiny

/-- At a finite marked place, switch to the integral matrix J.
All the relevant low-charge coefficients vanish exactly: they are
integral, and at every infinite place they can be built from low-view
coefficients that are assumed tiny. -/
private lemma vanish_finite {u : S.finite} {J : Matrix n n K} {c : K}
    (hj : FinAdj D lo R u J c)
    (a : Vars L →₀ ℕ) (ha : SameGrade e d a)
    (hw : charge e p.w (D.wt (S.fin u)) a ≤ D.κ / 2 * G)
    (haint : IsIntegral ℤ (coeff a (pump e (fun _ => J.map (i.embedQ D.star)) P))) :
    coeff a (pump e (fun _ => J.map (i.embedQ D.star)) P) = 0 := by
  apply vanish (a := -(D.κ * G)) (neg_neg_of_pos st.kGpos) _
    (fun v hv => abv_le_one_of_isIntegral (v.isNonarchimedean hv) haint)
  intro σ hσ
  let v := i.move D.star σ
  let t := (v, S.fin u)
  have hmap : (J.map (i.embedQ D.star)).map σ = J.map (i.embedding v) := by
    rw [i.embedding_move _ hσ]; rfl
  rw [← coeff_map, map_pump]
  simp only [hmap]
  rw [st.via_low t]
  refine (abv_coeff_pump_fixed e (NormedField.toAbsoluteValue ℂ)
    (B := -2 * R * G) (fun _ => hj.bound v) ?_).trans (Real.exp_le_exp.mpr ?_)
  · intro b _ hb hne
    have hq := charge_eq_of_pump_monomial e _ p.w (D.wt (S.fin u))
      (fun _ _ _ h => hj.compat v h) hne
    exact htiny σ t ⟨hσ, rfl⟩ b (ha.trans hb.symm) (hq.le.trans hw)
  · rw [← ha.selectedDegree_eq]
    linarith only [st.cost, st.kG_le, st.kGpos]

include hint

private lemma decay_finite (v : Emb qbar) (hv : v.base ≠ none)
    (u : S.finite)
    (habv : ∀ x, v.abv (i.embedQ D.star x) = u.val.abv x) :
    v.abv (coeff d (pump e (fun j => (X j).map (i.embedQ D.star)) P)) ≤
      exp (-D.κ / 8 * G) := by
  obtain ⟨J, c, hj⟩ := st.finite u
  let τ := i.embedQ D.star
  let M (j : Samples L) := ((c • D.finiteTest u) * X j).map τ
  have hM (j : Samples L) (a b : n) :
      v.abv (M j a b) ≤ exp R * ‖D.eval i (S.fin u) (X j) a b‖ := by
    unfold M
    rw [smul_mul_assoc, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      habv, map_mul, D.norm_eval_fin]
    exact mul_le_mul_of_nonneg_right hj.scale (u.val.abv.nonneg _)
  have hprod : (fun _ => J.map τ) * M = (fun j => (X j).map τ) := by
    funext j
    unfold M
    rw [Pi.mul_apply, ← Matrix.map_mul, ← mul_assoc, hj.cancels, one_mul]
  have hJint : ∀ a, IsIntegral ℤ (coeff a (pump e (fun _ => J.map τ) P)) :=
    pump_mem_coeffsSubring e (fun _ => J.map τ)
      (s := (integralClosure ℤ (↥qbar)).toSubring)
      (fun _ a b => (hj.integral a b).map τ.toIntAlgHom) hint
  rw [← hprod, ← pump_pump]
  refine st.decay v.abv (S.fin u) hM ?_ ?_
  · intro a _
    exact (abv_le_one_of_isIntegral (v.isNonarchimedean hv) (hJint a)).trans
      (Real.one_le_exp (by linarith only [st.kGpos]))
  · intro a ha hw
    rw [st.vanish_finite htiny hj a ha hw (hJint a), map_zero]
    exact (Real.exp_pos _).le

private lemma decay_nonarch (v : Emb qbar) (hv : v.base ≠ none) :
    v.abv (coeff d (pump e (fun j => (X j).map (i.embedQ D.star)) P)) ≤ 1 := by
  let τ := i.embedQ D.star
  let w := (v.comap τ).place
  have habv x : v.abv (τ x) = w.abv x := by simp [w]
  by_cases hw : w ∈ S
  · have hbase : w.base ≠ none := by simpa [w] using hv
    cases he : w with
    | inf _ =>
      rw [he] at hbase
      exact (hbase rfl).elim
    | fin u =>
      rw [he] at hw habv
      exact (st.decay_finite hint htiny v hv ⟨u, hw⟩ habv).trans
        (Real.exp_le_one_iff.mpr (by linarith only [st.kGpos]))
  · let A : Subring (↥qbar) :=
      { carrier := {x | v.abv x ≤ 1}
        zero_mem' := show v.abv 0 ≤ 1 by simp
        one_mem' := show v.abv 1 ≤ 1 by simp
        add_mem' := fun {_ _} h g => (v.isNonarchimedean hv ..).trans (max_le h g)
        neg_mem' := fun {x} h => (v.abv.map_neg x).le.trans h
        mul_mem' := fun {x y} h g =>
          (map_mul v.abv x y).le.trans ((mul_le_of_le_one_left (v.abv.nonneg _) h).trans g) }
    exact pump_mem_coeffsSubring e (fun j => (X j).map τ) (s := A)
      (fun j a b => (habv _).le.trans ((st.sample j).integral hw a b))
      (fun a => abv_le_one_of_isIntegral (v.isNonarchimedean hv) (hint a)) d

omit htiny
include hhouse

/--
Propagation. An integral base polynomial obeying a small height budget
(in a fixed damped norm) which does not vanish on the high jet has
a favorable low-view coefficient at least exponentially large
(in the sense of not **smaller** than a fixed negative exponential
in the block mass).

If not, the coefficient at the jet itself would be forced to vanish:
it is integral outside the marked places, and exponentially small
at the marked places by `decay`, using additionally `vanish_finite`
at the finite ones.
-/
theorem propagate
    (hne : coeff d (pump e (fun j => (X j).map (i.embedding D.star))
      (map (algebraMap qbar ℂ) P)) ≠ 0) :
    ∃ σ t, D.views σ t ∧ ∃ a, SameGrade e d a ∧
      charge e p.w (D.wt t.2) a ≤ D.κ / 2 * G ∧
      exp (-2 * R * G) ≤
        ‖coeff a (pump e (fun _ => (D.Low lo t)⁻¹) (map σ P))‖ := by
  by_contra! h
  apply hne
  have hneg : -D.κ / 8 * G < 0 := by linarith only [st.kGpos]
  have he := vanish hneg (st.decay_arch hhouse
      (fun σ t hv a ha hw => (h σ t hv a ha hw).le))
    (st.decay_nonarch hint (fun σ t hv a ha hw => (h σ t hv a ha hw).le))
  have hh := congrArg (algebraMap qbar ℂ) he
  rw [map_zero, ← coeff_map, map_pump] at hh
  exact hh

end Stage

/-! ## Preparing stages -/

open Filter

private lemma eventually_light (L : ℕ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ p in fast L, b * p.light ≤ a * p.N := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ).comp (tendsto_T L)
  filter_upwards [ht.eventually (eventually_ge_atTop (b / a))] with p hp
  change b / a ≤ p.T at hp
  calc
    _ ≤ (a * p.T) * p.light :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀' ha).mp hp) p.light_pos.le
    _ = _ := by rw [mul_assoc, mul_comm (p.T : ℝ), p.light_mul]

private lemma w_le_light (p : Pace L) (j : Samples L) :
    (p.w j : ℝ) ≤ p.light := by
  rw [Pace.light, le_div_iff₀ (by exact_mod_cast p.T_pos), ← p.wD j]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (p.T_le_D j)) (Nat.cast_nonneg _)

private lemma ordinary_degree (p : Pace L) {β : Vars L →₀ ℕ} {k : ℕ}
    (hmax : ∑ l, laneMass p.w β l ≤ (m L : ℝ)^2 * k * p.N) :
    (β.degree : ℝ) ≤ (m L : ℝ)^2 * k * p.light := by
  rw [Pace.light, ← mul_div_assoc, le_div_iff₀ (by exact_mod_cast p.T_pos)]
  refine le_trans ?_ hmax
  rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type, mul_comm]
  simp only [Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (p.T_le_w j)) (Nat.cast_nonneg _)

omit [DecidableEq n] in
private lemma block_le_total (e : n ↪ Lane L) (p : Pace L) (β : Vars L →₀ ℕ) :
    blockMass e p.w β ≤ ∑ l, laneMass p.w β l := by
  rw [sum_eq_block_add_off e]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => laneMass_nonneg ..)

private lemma saving {k : ℕ} (hk : 0 < k) (hR : 0 ≤ R) (hm : 200 * R < (m L : ℝ)^7)
    (hG : G ≤ (m L : ℝ)^2 * k * p.N) :
    100 * R * G < precision p * (k / (2 * (m L : ℝ))) := by
  have hm0 : 0 < (m L : ℝ) := by exact_mod_cast m_pos L
  have hN : 0 < (p.N : ℝ) := by exact_mod_cast p.N_pos
  rw [precision, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
  calc
    _ ≤ 100 * R * ((m L : ℝ)^2 * k * p.N) * (2 * m L) := by gcongr
    _ = 200 * R * ((m L : ℝ)^3 * k * p.N) := by ring
    _ < (m L : ℝ)^7 * ((m L : ℝ)^3 * k * p.N) :=
      mul_lt_mul_of_pos_right hm (by positivity)
    _ = _ := by ring

/-- Asymptotically, one can locate high jets in valid stages for any
probe power and block in the allowed budget. -/
theorem eventually_ready [JetEstimate] (D : KeyData i cmp S)
    {hi lo : ℕ} (hhi : 0 < hi) (hlo : 0 < lo) :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, ∀ X,
      (∀ j, D.Sample (p.w j) (X j)) → Ready D hi lo p X := by
  obtain ⟨C, _, hjet⟩ := JetEstimate.detect D hi hhi
  obtain ⟨R, bounds, hC⟩ := ((eventually_bounds D hi hlo).and (eventually_ge_atTop C)).exists
  have hR : 0 < R := zero_lt_one.trans_le bounds.one_le
  have hκ := D.κ_pos
  have hm : ∀ᶠ L in atTop, 200 * R < (m L : ℝ)^7 :=
    ((tendsto_pow_atTop (n := 7) (by decide)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_m)).eventually (eventually_gt_atTop _)
  filter_upwards [eventually_ge_atTop 1, hm,
    tendsto_lam.eventually (ge_mem_nhds (show 0 < D.κ / 64 by positivity))]
    with L hL hm hsmall
  change lam L ≤ D.κ / 64 at hsmall
  let δ := (D.κ / 16) / R
  obtain ⟨c, hc, _, B, hB, test⟩ := hjet (m L) δ (by unfold δ; positivity)
  have hlam := lam_pos L
  have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (tendsto_T L)
  filter_upwards [ht.eventually (eventually_ge_atTop B),
    eventually_light L (pow_pos hlam 3) (L^100),
    eventually_light L (pow_pos hlam 3) (Fintype.card (Vars L)),
    eventually_light L (pow_pos hlam 2) B,
    eventually_light L (mul_pos hc (pow_pos hlam 2)) (4 * L^100),
    eventually_light L (mul_pos (show 0 < D.κ / 64 by positivity) (pow_pos hlam 2))
      (R * (m L : ℝ)^2)]
    with p hT hbudget hvars hlight hc' hdeg X hX
  change B ≤ p.T at hT
  have hb : 1 ≤ budget p :=
    one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by exact_mod_cast hL)) p.light_ge_one
  refine ⟨hb, ?_⟩
  intro e k hk β hmin hmax f hne hint hf
  let G := blockMass e p.w β
  change _ ≤ G at hmin
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hN : 0 < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hG : 0 < G := lt_of_lt_of_le (by positivity) hmin
  have hlight' : B * p.light ≤ G := by
    refine hlight.trans (le_trans ?_ hmin)
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hk') hN.le
  have hsmallprobe : 4 * budget p * k ≤ c * G := by
    calc
      _ = 4 * (L : ℝ)^100 * p.light * k := by rw [budget, ← mul_assoc]
      _ ≤ c * lam L ^ 2 * p.N * k :=
        mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg _)
      _ = c * (lam L ^ 2 * k * p.N) := by ring
      _ ≤ _ := by gcongr
  have sep (j k : Samples L) (hjk : j < k) : B * p.w j ≤ (p.w k : ℝ) :=
    (mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg _)).trans (by exact_mod_cast p.sep hjk)
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨d, hd, hlast, hcoef⟩ := test p.w X hX
    (fun j => hT.trans (Nat.cast_le.mpr (p.T_le_w j))) sep e β G rfl
    ((le_mul_of_one_le_right hB0 p.light_ge_one).trans hlight')
    (fun j => (mul_le_mul_of_nonneg_left (w_le_light p j) hB0).trans hlight')
    f hne
    (fun a => by simpa [eq_comm] using Subring.mem_bot.mp (mem_coeffsSubring.mp hint a))
    (fun a => (norm_coeff_le a f).trans (hf.trans (Real.exp_le_exp.mpr hsmallprobe)))
  refine ⟨R, d, G, ?_, hd, (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hC) hG.le)).trans hcoef⟩
  refine
    { toBounds := bounds
      sample := hX
      mass := (hd.blockMass_eq p.w).symm
      pos := hG
      deg := ?_
      last := ?_
      budget_one := hb
      budget_le := hbudget
      vars := (le_mul_of_one_le_right (Nat.cast_nonneg _) p.light_ge_one).trans hvars
      small := ?_
      saving := saving hk hR.le hm ((block_le_total ..).trans hmax) }
  · rw [← hd.degree_eq]
    calc
      _ ≤ R * ((m L : ℝ)^2 * k * p.light) :=
        mul_le_mul_of_nonneg_left (ordinary_degree p hmax) hR.le
      _ = R * (m L : ℝ)^2 * p.light * k := by ring
      _ ≤ D.κ / 64 * lam L ^ 2 * p.N * k :=
        mul_le_mul_of_nonneg_right hdeg (Nat.cast_nonneg _)
      _ = D.κ / 64 * (lam L ^ 2 * k * p.N) := by ring
      _ ≤ _ := by gcongr
  · refine (mul_le_mul_of_nonneg_left hlast hR.le).trans ?_
    rw [← mul_assoc]
    rw [show R * δ = D.κ / 16 from mul_div_cancel₀ _ hR.ne']
  · calc
      _ = lam L * (lam L ^ 2 * k * p.N) := by unfold height; ring
      _ ≤ _ := by gcongr

end OAI.NumberTheory.Transcendence.CurvePeriods.Boost
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_MvPolynomial_RootGrid
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coefficient extraction over a roots-of-unity grid

The exact sum formula and the bound: apply any linear functional to the coefficient
and to point values; the norm of the former cannot exceed all the latter norms.
Thus no loss in the degree or number of variables. Both results are stated for
univariate and multivariate polynomials over an arbitrary commutative `ℂ`-algebra.

This is the Fourier filter principle (compare e.g. `normalized_sum_zpow_primitive_root`
in `OAI/LinearAlgebra/MatrixMultiplication/AuxiliarySeparation/Separation/Fourier.lean`).
Here we use orthogonality of characters to treat the whole grid uniformly.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.RootGrid

section Characters

variable {G : Type*} [Group G] [Fintype G]

lemma orthog {χ ψ : G →* ℂ} (hne : χ ≠ ψ) :
    ∑ g, (χ g)⁻¹ * ψ g = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, χ t ≠ ψ t := by
    by_contra! h
    exact hne (DFunLike.ext _ _ h)
  have hs : ((χ t)⁻¹ * ψ t) * (∑ g, (χ g)⁻¹ * ψ g) = ∑ g, (χ g)⁻¹ * ψ g := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun g => ?_
    rw [Equiv.coe_mulLeft, map_mul, map_mul, mul_inv]
    exact mul_mul_mul_comm ..
  by_contra h
  have ht' := mul_right_cancel₀ h (hs.trans (one_mul _).symm)
  exact ht ((inv_mul_eq_one₀ ((Group.isUnit t).map χ).ne_zero).mp ht')

variable {A : Type*} [AddCommGroup A] [Module ℂ A]

lemma sum_extract {ι : Type*} {s : Finset ι} {a : ι → A} {f : G → A}
    {χ : ι → G →* ℂ} {i : ι}
    (hf : ∀ g, f g = ∑ j ∈ s, χ j g • a j)
    (hsep : ∀ j ∈ s, χ i = χ j → i = j)
    (hs : i ∉ s → a i = 0) :
    ∑ g, (χ i g)⁻¹ • f g = (Fintype.card G : ℂ) • a i := by
  simp_rw [hf, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [Finset.sum_eq_single i]
  · have hi (g : G) : (χ i g)⁻¹ * χ i g = 1 :=
      inv_mul_cancel₀ ((Group.isUnit g).map (χ i)).ne_zero
    simp_rw [hi]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · intro j hj hne
    rw [orthog (fun he => hne (hsep j hj he).symm), zero_smul]
  · intro hi
    rw [hs hi, smul_zero]

lemma exists_norm_eval {χ : G →* ℂ} {f : G → A} {a : A}
    (h : ∑ g, (χ g)⁻¹ • f g = (Fintype.card G : ℂ) • a)
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E] (L : A →ₗ[ℂ] E) :
    ∃ g, ‖L a‖ ≤ ‖L (f g)‖ := by
  have hu (g : G) : ‖χ g‖ = 1 :=
    (χ.isOfFinOrder (isOfFinOrder_of_finite g)).norm_eq_one
  obtain ⟨g, -, hg⟩ := Finset.univ.exists_max_image (fun g => ‖L (f g)‖) Finset.univ_nonempty
  have hpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨g, le_of_mul_le_mul_left ?_ hpos⟩
  calc
    _ = ‖L ((Fintype.card G : ℂ) • a)‖ := by simp only [map_smul, norm_smul, Complex.norm_natCast]
    _ ≤ ∑ _ : G, ‖L (f g)‖ := by
      rw [← h, map_sum]
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun t ht => ?_)
      rw [map_smul, norm_smul, norm_inv, hu, inv_one, one_mul]
      exact hg t ht
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Characters

section Roots

variable {n : ℕ} [NeZero n]

lemma of_fin_order (z : rootsOfUnity n ℂ) : IsOfFinOrder (z.val : ℂ) :=
  isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n, NeZero.pos n, by rw [← Units.val_pow_eq_pow_val, show z.val ^ n = 1 from z.property]; rfl⟩

lemma eq_of_pow_eq {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : ∀ z : rootsOfUnity n ℂ, (z.val : ℂ) ^ i = (z.val : ℂ) ^ j) :
    i = j := by
  let hp := Complex.isPrimitiveRoot_exp n NeZero.out
  exact hp.pow_inj hi hj (h hp.toRootsOfUnity)

end Roots

end OAI.NumberTheory.Transcendence.RootGrid

open OAI.NumberTheory.Transcendence.RootGrid

variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

namespace Polynomial

lemma sum_roots_extract {n : ℕ} [NeZero n] [Fintype (rootsOfUnity n ℂ)]
    {p : Polynomial A} (hp : p.natDegree < n) {i : ℕ} (hi : i < n) :
    ∑ z : rootsOfUnity n ℂ, ((z.val : ℂ) ^ i)⁻¹ • p.eval (algebraMap ℂ A z.val) =
      (Fintype.card (rootsOfUnity n ℂ) : ℂ) • p.coeff i := by
  refine sum_extract (a := p.coeff) (χ := rootChar n) (s := p.support) ?_ ?_ ?_
  · intro z
    rw [eval_eq_sum, sum_def]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_comm (p.coeff j), ← map_pow]
    rfl
  · intro j hj heq
    exact eq_of_pow_eq hi ((le_natDegree_of_mem_supp _ hj).trans_lt hp) (DFunLike.congr_fun heq)
  · simp

/-- A coefficient (also through any linear observation) is bounded by a value on
the circle; one may choose a root of unity. -/
lemma exists_root_norm_ge_coeff (p : Polynomial A) (i : ℕ) (L : A →ₗ[ℂ] E) :
    ∃ z : ℂ, IsOfFinOrder z ∧ ‖L (p.coeff i)‖ ≤ ‖L (p.eval (algebraMap ℂ A z))‖ := by
  let n := max p.natDegree i + 1
  have hp : p.natDegree < n := Nat.lt_succ_of_le (le_max_left ..)
  have hi : i < n := Nat.lt_succ_of_le (le_max_right ..)
  have : NeZero n := ⟨by omega⟩
  let := Fintype.ofFinite (rootsOfUnity n ℂ)
  obtain ⟨z, hz⟩ := exists_norm_eval (χ := rootChar n i) (sum_roots_extract hp hi) L
  exact ⟨_, of_fin_order z, hz⟩

end Polynomial

namespace MvPolynomial

variable {σ : Type*}

private lemma rootChar_single [Fintype σ] [DecidableEq σ] {n : ℕ} (d : σ →₀ ℕ)
    (i : σ) (z : rootsOfUnity n ℂ) :
    rootChar n d (fun j => if j = i then z else 1) = (z.val : ℂ) ^ d i := by
  change d.prod _ = _
  rw [Finsupp.prod_pow, Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · simp

lemma sum_roots_extract [Finite σ] {n : ℕ} [NeZero n] [Fintype (σ → rootsOfUnity n ℂ)]
    {p : MvPolynomial σ A} (hp : ∀ i, p.degreeOf i < n) {d : σ →₀ ℕ} (hd : ∀ i, d i < n) :
    ∑ z : σ → rootsOfUnity n ℂ, (d.prod fun i k => ((z i).val : ℂ) ^ k)⁻¹ •
      eval (fun i => algebraMap ℂ A (z i).val) p =
    (Fintype.card (σ → rootsOfUnity n ℂ) : ℂ) • coeff d p := by
  classical
  refine sum_extract (a := fun e => coeff e p) (χ := rootChar n) (s := p.support) ?_ ?_ ?_
  · intro z
    conv_lhs => rw [p.as_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [eval_monomial, Algebra.smul_def, mul_comm (coeff e p)]
    simp [rootChar, Finsupp.prod]
  · intro e he heq
    let := Fintype.ofFinite σ
    ext i
    refine eq_of_pow_eq (hd i) ((le_degreeOf_of_mem_support i he).trans_lt (hp i)) ?_
    intro z
    rw [← rootChar_single, ← rootChar_single, heq]
  · exact notMem_support_iff.mp

lemma exists_root_norm_ge_coeff_of_degreeOf_lt [Finite σ] {n : ℕ} [NeZero n]
    {p : MvPolynomial σ A} (hp : ∀ i, p.degreeOf i < n) {d : σ →₀ ℕ} (hd : ∀ i, d i < n)
    (L : A →ₗ[ℂ] E) :
    ∃ z : σ → rootsOfUnity n ℂ, ‖L (coeff d p)‖ ≤
      ‖L (eval (fun i => algebraMap ℂ A (z i).val) p)‖ := by
  let := Fintype.ofFinite (σ → rootsOfUnity n ℂ)
  exact exists_norm_eval (χ := rootChar n d) (sum_roots_extract hp hd) L

/-- A coefficient (also through any linear observation) is bounded by a value at
a tuple of roots of unity. -/
lemma exists_root_norm_ge_coeff (p : MvPolynomial σ A) (d : σ →₀ ℕ) (L : A →ₗ[ℂ] E) :
    ∃ z : σ → ℂ, (∀ i, IsOfFinOrder (z i)) ∧
      ‖L (coeff d p)‖ ≤ ‖L (eval (fun i => algebraMap ℂ A (z i)) p)‖ := by
  classical
  by_cases hd : d ∈ p.support
  swap
  · refine ⟨fun _ => 1, fun _ => by simp, ?_⟩
    simp [notMem_support_iff.mp hd]
  obtain ⟨s, q, rfl⟩ := exists_finset_rename p
  rw [support_rename_of_injective Subtype.val_injective] at hd
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
  have hq : ∀ i, q.degreeOf i < q.totalDegree + 1 :=
    fun i => Nat.lt_succ_of_le (q.degreeOf_le_totalDegree i)
  obtain ⟨z, hz⟩ := exists_root_norm_ge_coeff_of_degreeOf_lt hq
    (fun i => (le_degreeOf_of_mem_support i he).trans_lt (hq i)) L
  let z' (i : σ) := if h : i ∈ s then z ⟨i, h⟩ else 1
  refine ⟨fun i => (z' i).val, fun _ => of_fin_order _, ?_⟩
  have heq : coeff (Finsupp.mapDomain Subtype.val e) (rename Subtype.val q) = coeff e q :=
    coeff_rename_mapDomain _ Subtype.val_injective q e
  rwa [eval_rename, heq,
    show (fun i => algebraMap ℂ A (z' i).val) ∘ (Subtype.val : s → σ) =
      (fun i => algebraMap ℂ A (z i).val) by funext i; simp [z']]

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_ZariskiCurve
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine Zariski closure and polynomial specialization

Includes a modified port of `OAI/LinearAlgebra/SpectralBooks/ZariskiCurve.lean` from
OpenAI's November release under Apache License 2.0 (see LICENSE). Changes include module mode,
namespace and naming conventions. We also record the definitional equality with Mathlib's
zero locus of the vanishing ideal, and add lemmas to show membership using interpolation.

For affine algebraic sets with complex coordinates and fields of definition inside ℂ, there
is also the separate Groups Preaffine API. Here we need general fields (including p-adics)
but only a few elementary lemmas.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

/-! ## Port from ZariskiCurve -/

variable {K ι : Type*} [Field K]

theorem subset_zcl (S : Set (ι → K)) : S ⊆ zcl S :=
  fun x hx _ hp ↦ hp x hx

@[simp] theorem zcl_idem (S : Set (ι → K)) :
    zcl (zcl S) = zcl S :=
  Set.Subset.antisymm (fun _ hx p hp ↦ hx p fun _ hy ↦ hy p hp)
    (subset_zcl _)

/-- Substitution into a polynomial equation transports vanishing along any
polynomial map of affine coordinate spaces. -/
theorem mapsTo_zcl_of_polynomial {κ : Type*}
    (f : κ → MvPolynomial ι K) {S : Set (ι → K)} {T : Set (κ → K)}
    (hf : Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) S T) :
    Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) (zcl S)
      (zcl T) := by
  intro x hx p hp
  change MvPolynomial.eval (MvPolynomial.eval x ∘ f) p = 0
  rw [MvPolynomial.eval_assoc]
  apply hx
  intro y hy
  rw [← MvPolynomial.eval_assoc]
  exact hp _ (hf hy)

/-- A polynomial curve contained in `S` away from zero specializes to a point
of its Zariski closure. This also applies to curves arising from local Laurent
weights when their total exponents on the support are nonnegative. -/
theorem polynomialCurve_zero_mem_zcl [Infinite K]
    (c : ι → Polynomial K) {S : Set (ι → K)}
    (hc : ∀ t : K, t ≠ 0 → (fun i ↦ (c i).eval t) ∈ S) :
    (fun i ↦ (c i).eval 0) ∈ zcl S := by
  intro p hp
  let f : Polynomial K := p.eval₂ Polynomial.C c
  have heval (t : K) : f.eval t = MvPolynomial.eval (fun i ↦ (c i).eval t) p := by
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext; simp
    rw [show f = p.eval₂ Polynomial.C c from rfl, MvPolynomial.polynomial_eval_eval₂, hC,
      MvPolynomial.eval₂_id]
  have hf : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (0 : K)).infinite_compl.mono
    intro t ht
    exact (heval t).trans (hp _ (hc t ht))
  rw [← heval, hf, Polynomial.eval_zero]

/-! ## Additional lemmas -/
open MvPolynomial

@[simp] theorem zcl_univ : zcl (Set.univ : Set (ι → K)) = Set.univ :=
  Set.univ_subset_iff.mp (subset_zcl _)

theorem zcl_pi (s : ι → Set K) (hs : ∀ i, (s i).Infinite) :
    zcl (Set.univ.pi s) = Set.univ := by
  refine Set.eq_univ_of_forall fun x p hp ↦ ?_
  rw [show p = 0 from funext_set s hs (by simpa using hp), map_zero]

theorem mem_zcl_of_grid {σ : Type*} {S : Set (ι → K)} (P : ι → MvPolynomial σ K)
    (s : σ → Set K) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → K, (∀ i, x i ∈ s i) → (eval x ∘ P) ∈ S) (y : σ → K) :
    (eval y ∘ P) ∈ zcl S := by
  apply mapsTo_zcl_of_polynomial P (S := Set.univ.pi s)
  · exact fun x hx ↦ h x (fun i ↦ hx i (Set.mem_univ i))
  · simp [zcl_pi s hs]

variable (K) in
theorem infinite_roots [CharZero K] [IsAlgClosed K] :
    Set.Infinite {x : K | IsOfFinOrder x} := by
  intro hc
  let := hc.fintype
  let S := {x : K | IsOfFinOrder x}
  let f (x : S) : S := ⟨x.val ^ 2, IsOfFinOrder.pow x.property⟩
  have hf : Function.Injective f := by
    apply Finite.injective_iff_surjective.mpr
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (show 0 < 2 by decide)
    exact ⟨⟨x, IsOfFinOrder.of_pow hy (by decide)⟩, rfl⟩
  have hneg : IsOfFinOrder (-1 : K) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp⟩
  have h : f ⟨-1, hneg⟩ = f ⟨1, IsOfFinOrder.one⟩ := by simp [f]
  have hn : (-1 : K) = 1 := congrArg Subtype.val (hf h)
  exact (by norm_num : (-1 : K) ≠ 1) hn

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Dual_SplitPowerEval
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Specialization and elementary size bounds for split powers

In particular for families of pairs polynomial in parameters, vanishing can be checked
on an infinite grid (e.g., roots of unity), and propagated by Zariski closure.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual

variable {I : Type*} {n : ℕ}

namespace PairVanishes

variable [Finite I] {f : (Fin n → I) → ℤ} {θ : ℝ} {σ K : Type*} [Field K]
open MvPolynomial

lemma of_zcl (a b : I → MvPolynomial σ K) {S : Set (σ → K)}
    (h : ∀ y ∈ S, PairVanishes f θ (eval y ∘ a) (eval y ∘ b))
    {x : σ → K} (hx : x ∈ zcl S) :
    PairVanishes f θ (eval x ∘ a) (eval x ∘ b) := by
  intro j hj
  rw [← map_splitDot]
  apply hx
  intro y hy
  rw [map_splitDot]
  exact h y hy j hj

lemma of_zcl_left {a b : I → K} {S : Set (I → K)}
    (ha : a ∈ zcl S) (h : ∀ x ∈ S, PairVanishes f θ x b) :
    PairVanishes f θ a b := by
  simpa [Function.comp_def] using of_zcl (f := f) (θ := θ) X (C ∘ b)
    (by simpa [Function.comp_def] using h) ha

lemma of_zcl_right {a b : I → K} {S : Set (I → K)}
    (hb : b ∈ zcl S) (h : ∀ y ∈ S, PairVanishes f θ a y) :
    PairVanishes f θ a b := by
  simpa [Function.comp_def] using of_zcl (f := f) (θ := θ) (C ∘ a) X
    (by simpa [Function.comp_def] using h) hb

lemma of_grid {a b : I → MvPolynomial σ K} (s : σ → Set K) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → K, (∀ i, x i ∈ s i) → PairVanishes f θ (eval x ∘ a) (eval x ∘ b)) :
    PairVanishes f θ a b := by
  intro j hj
  apply funext_set s hs
  intro y hy
  rw [map_splitDot, map_zero]
  exact h y (fun i ↦ hy i (Set.mem_univ _)) j hj

end PairVanishes

open Finset

lemma isIntegral_splitPower {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {a b : I → A} (ha : ∀ x, IsIntegral R (a x)) (hb : ∀ x, IsIntegral R (b x))
    (j : ℕ) (i : Fin n → I) :
    IsIntegral R (splitPower n j a b i) := by
  rw [splitPower_sum]
  exact IsIntegral.sum _ fun _ _ ↦ (IsIntegral.prod _ fun _ _ ↦ hb _).mul
    (IsIntegral.prod _ fun _ _ ↦ ha _)

lemma norm_splitPower_le_bits {K : Type*} [NormedField K] {a b : I → K} {B : ℝ}
    (ha : ∀ x, ‖a x‖ ≤ (2 : ℝ)^B) (hb : ∀ x, ‖b x‖ ≤ (2 : ℝ)^B)
    (j : ℕ) (i : Fin n → I) :
    ‖splitPower n j a b i‖ ≤ (2 : ℝ)^((B+1)*n) := by
  rw [splitPower_sum_ite, Real.rpow_mul_natCast (by norm_num),
    Real.rpow_add (by norm_num), Real.rpow_one, mul_pow, mul_comm]
  apply (norm_sum_le_of_le _ (n := fun _ ↦ ((2 : ℝ)^B)^n) ?_).trans
  · simpa using mul_le_mul_of_nonneg_right
      (show (n.choose j : ℝ) ≤ 2^n by exact_mod_cast Nat.choose_le_two_pow n j)
      (show 0 ≤ ((2 : ℝ)^B)^n by positivity)
  · intro s _
    rw [norm_prod]
    have h : (∏ _k : Fin n, (2 : ℝ)^B) = ((2 : ℝ)^B)^n := by simp
    rw [← h]
    apply Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _)
    intro k _
    split
    · exact hb _
    · exact ha _

/-! ## Polynomial identities -/

open Polynomial

variable [Finite I]

section
variable {R : Type*} [CommRing R]

lemma splitDot_eq_coeff (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    splitDot f j a b =
      (splitDot f 0 (C ∘ a + (X : R[X]) • (C ∘ b)) 0).coeff j := by
  let := Fintype.ofFinite I
  rw [splitDot_zero, finsetSum_coeff, splitDot_sum]
  simp [splitPower]

lemma splitDot_add (f : (Fin n → I) → ℤ) (a b : I → R) :
    splitDot f 0 (a + b) 0 = ∑ k ∈ range (n+1), splitDot f k a b := by
  let P := splitDot f 0 (C ∘ a + (X : R[X]) • (C ∘ b)) 0
  have hcoeff (j) : P.coeff j = splitDot f j a b := (splitDot_eq_coeff ..).symm
  have hd : P.natDegree < n + 1 := by
    rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hcoeff, splitDot_of_lt f hj]
  have heval : (evalRingHom 1) P = splitDot f 0 (a + b) 0 := by
    dsimp only [P]
    rw [map_splitDot]
    congr 1 <;> ext <;> simp
  rw [← heval, coe_evalRingHom, eval_eq_sum_range' hd]
  simp [hcoeff]

lemma splitDot_translate (f : (Fin n → I) → ℤ) (j : ℕ) (a e b : I → R) :
    splitDot f j (a + e) b = ∑ k ∈ range (n+1),
      (splitDot f k (C ∘ a) (C ∘ e + (X : R[X]) • (C ∘ b))).coeff j := by
  have h : C ∘ (a + e) = C ∘ a + C ∘ e := by funext; simp
  rw [splitDot_eq_coeff, h, add_assoc, splitDot_add, finsetSum_coeff]

/-- Expansion also in the direction argument. -/
lemma coeff_splitDot (f : (Fin n → I) → ℤ) (k j : ℕ) (a e b : I → R)
    [Fintype (Fin n → I)] :
    (splitDot f k (C ∘ a) (C ∘ e + (X : R[X]) • (C ∘ b))).coeff j =
      ∑ i, (f i : R) * ∑ s ∈ univ.powersetCard k,
        (∑ t ∈ s.powersetCard j, (∏ l ∈ t, b (i l)) * ∏ l ∈ s \ t, e (i l)) *
          ∏ l ∈ univ \ s, a (i l) := by
  simp only [splitDot_sum, splitPower_sum, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
    smul_eq_mul, finsetSum_coeff, coeff_intCast_mul, ← _root_.map_prod C, coeff_mul_C]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((f i : R) * ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [coeff_prod_affine s (fun l ↦ e (i l)) (fun l ↦ b (i l))]

end

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Boost_Transfer
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inl _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inr _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.compound_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.mat_compound _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.mat_reindex _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.supNormAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One-step dual boosting

Taylor coefficients against the probe function can be transferred
through small displacements at a small cost to the order of nonvanishing,
as in the local split-power argument. Here we have nonvanishing **at a
specified jet**, to be maintained through the displacement. The key
arithmetic step `Stage.propagate` then moves to a conjugate, low-price
coefficient in a low chart; one final displacement cuts a descendant.

This completes the boost step of paper 6 in a dual form, assuming the
jet estimate.

Guide to the proof (see `Spec` for the statement).
Keep the integral probe fixed. A "split" below is a Taylor coefficient
`splitDot` of the probe at a polynomial tuple along a direction.
`Goal` asks for nonvanishing in a descendant, i.e., after returning to
chart coordinates at some low model and taking an admissible coefficient,
with order increase at most `k / m`.

* `Ready.works`: find a stage by `JetEstimate` applied to a split with
  integral inputs (more precisely a coefficient in the parameters).
  This gives quantitative nonvanishing after the high substitution and
  application of the stage's jet functional.
* `of_family`: specialize the parameters to roots of unity retaining
  this lower bound. Work now in base coordinates.
* `of_deform`: move to an approximable tuple on the deformation,
  retaining the jet bound (again by Fourier filtering). Move to the
  arithmetic approximant by `displace`, retaining at least nonvanishing
  and allowing order increase at most `k / (2m)`.
* `of_arith`: replace the direction also with an arithmetic direction.
  Now the split is an arithmetic polynomial of controlled height,
  detected by the jet. Propagate (`via_den`, using the product formula)
  to quantitatively detect a conjugate of the split by an admissible
  coefficient functional in a low chart.
* `of_low`: second displacement to a low model; conclude `Goal`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Boost

open NumberField OAI.NumberTheory.Transcendence.Tensor.Dual
open Real (exp)

variable {L : ℕ} {p : Pace L}
  {I : Type} [Fintype I] {k : ℕ} {f : (Fin k → I) → ℤ}

section Estimates

variable {R : Type} [CommRing R]

open Finset

private lemma mem_splitDot {A E : I → R} {S : Subring R}
    (ha : ∀ z, A z ∈ S) (he : ∀ z, E z ∈ S) (j : ℕ) :
    splitDot f j A E ∈ S := by
  rw [splitDot_sum]
  refine S.sum_mem fun i _ => S.mul_mem (intCast_mem S _) ?_
  rw [splitPower_sum]
  exact S.sum_mem fun _ _ => S.mul_mem (S.prod_mem fun _ _ => he _) (S.prod_mem fun _ _ => ha _)

variable {v : RingSeminorm R}

private lemma bound_mul {x y : R} {a b : ℝ}
    (hx : v x ≤ exp a) (hy : v y ≤ exp b) :
    v (x * y) ≤ exp (a + b) := by
  rw [Real.exp_add]
  exact (map_mul_le_mul ..).trans (mul_le_mul hx hy (apply_nonneg ..) (Real.exp_pos _).le)

private lemma bound_sum {J : Type} {s : Finset J} {g : J → R} {a b : ℝ}
    (hs : (s.card : ℝ) ≤ exp a) (h : ∀ j ∈ s, v (g j) ≤ exp b) :
    v (∑ j ∈ s, g j) ≤ exp (a + b) := by
  refine ((MvPolynomial.map_sum_le_sum ..).trans (sum_le_sum h)).trans ?_
  rw [sum_const, nsmul_eq_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le

private lemma bound_prod {J : Type} (hv : v 1 = 1) {g : J → R} {a : ℝ}
    (h : ∀ j, v (g j) ≤ exp a) (s : Finset J) :
    v (∏ j ∈ s, g j) ≤ exp (a * s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hv]
  | @insert j s hj ih =>
    rw [prod_insert hj, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one,
      add_comm _ (1 : ℝ), mul_add, mul_one]
    exact bound_mul (h j) ih

private lemma bound_cast (hv : v 1 = 1) (z : ℤ) :
    v z ≤ |(z : ℝ)| := by
  let := v.toSeminormedRing
  have : ‖(1 : R)‖ = 1 := hv
  change ‖(z : R)‖ ≤ _
  simpa [this, Int.norm_eq_abs] using norm_zsmul_le z (1 : R)

private lemma two_le_exp {a : ℝ} (ha : 1 ≤ a) : 2 ≤ exp a := by
  linarith only [Real.add_one_le_exp a, ha]

private lemma SmallProbe.estimate (hf : SmallProbe p f)
    (hv : v 1 = 1) {a : ℝ} (ha : 1 ≤ a) (hb : budget p ≤ a)
    {A E : I → R} (hA : ∀ z, v (A z) ≤ exp a) (hE : ∀ z, v (E z) ≤ exp a)
    (j : ℕ) :
    v (splitDot f j A E) ≤ exp (4 * a * k) := by
  have hc : ((univ : Finset (Fin k → I)).card : ℝ) ≤ exp (a * k) := by
    simpa [Fintype.card_fun, mul_comm a, Real.exp_nat_mul] using
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hf.card.trans (Real.exp_le_exp.mpr hb)) k
  have hs : (((univ : Finset (Fin k)).powersetCard j).card : ℝ) ≤ exp (a * k) := by
    rw [card_powersetCard, card_univ, Fintype.card_fin, mul_comm, Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast Nat.choose_le_two_pow k j)
      (pow_le_pow_left₀ (by norm_num) (two_le_exp ha) k)
  rw [splitDot_sum, show 4 * a * k = a*k + (a*k + (a*k + a*k)) by ring]
  refine bound_sum hc fun i _ => bound_mul ?_ ?_
  · exact ((bound_cast hv _).trans (hf.bound i)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)))
  · rw [splitPower_sum_ite]
    refine bound_sum hs fun s _ => ?_
    have h (l : Fin k) : v (if l ∈ s then E (i l) else A (i l)) ≤ exp a := by
      split
      · exact hE _
      · exact hA _
    simpa using bound_prod hv h univ

end Estimates

section Shift

open Polynomial
variable {R : Type} [CommRing R] [Algebra ℂ R]

private lemma shift (J : R →ₗ[ℂ] ℂ) (j : ℕ) (A U E : I → R) :
    ∃ (h : ℕ) (t : ℂ), ‖t‖ = 1 ∧
      ‖J (splitDot f j (A + U) E)‖ ≤
        exp k * ‖J (splitDot f h A (U + algebraMap ℂ R t • E))‖ := by
  let P (h : ℕ) := splitDot f h (C ∘ A) (C ∘ U + (X : R[X]) • (C ∘ E))
  obtain ⟨h, -, hmax⟩ := Finset.exists_max_image (Finset.range (k+1))
    (fun h => ‖J ((P h).coeff j)‖) (by simp)
  obtain ⟨t, ht, hroot⟩ := (P h).exists_root_norm_ge_coeff j J
  have he : evalRingHom (algebraMap ℂ R t) (P h) =
      splitDot f h A (U + algebraMap ℂ R t • E) := by
    unfold P
    rw [map_splitDot]
    congr 1 <;> funext <;> simp
    rw [Algebra.smul_def, mul_comm]
  refine ⟨h, t, ht.norm_eq_one, ?_⟩
  rw [splitDot_translate, _root_.map_sum, ← he]
  refine (norm_sum_le_of_le _ hmax).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul (Real.add_one_le_exp k) hroot (norm_nonneg _) (Real.exp_pos _).le

private lemma shift_scaled (J : R →ₗ[ℂ] ℂ) (j : ℕ) (A U E : I → R) (z : ℂ) :
    ∃ (h : ℕ) (t : ℂ), ‖t‖ = 1 ∧
      ‖z‖ ^ j * ‖J (splitDot f j (A + algebraMap ℂ R z • U) E)‖ ≤
        exp k * (‖z‖ ^ h * ‖J (splitDot f h A (U + algebraMap ℂ R t • E))‖) := by
  obtain ⟨h, t, ht, hle⟩ := shift (f := f) J j A (algebraMap ℂ R z • U) (algebraMap ℂ R z • E)
  rw [smul_comm _ _ E, ← smul_add] at hle
  simp only [splitDot_smul_right, ← _root_.map_pow, ← Algebra.smul_def,
    _root_.map_smul, norm_smul, norm_pow] at hle
  exact ⟨h, t, ht, hle⟩

end Shift

open MvPolynomial Pace
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

section Specialize

variable {A T : Type} [CommRing A] [Algebra ℂ A]

private lemma root_grid (P : MvPolynomial T A) (a : T →₀ ℕ) (J : A →ₗ[ℂ] ℂ) :
    ∃ q : T → qbar, (∀ t, IsOfFinOrder (q t)) ∧ ‖J (coeff a P)‖ ≤
      ‖J (eval (fun t => algebraMap ℂ A (q t : ℂ)) P)‖ := by
  obtain ⟨z, hz, h⟩ := P.exists_root_norm_ge_coeff a J
  have hq t : z t ∈ qbar := mem_algebraicClosure_iff.mpr
    ((isIntegral_root (hz t)).tower_top.isAlgebraic)
  refine ⟨fun t => ⟨z t, hq t⟩, fun t => ?_, h⟩
  obtain ⟨n, hn, he⟩ := (hz t).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext he⟩

private lemma root_grid_ne (P : MvPolynomial T A) (J : A →ₗ[ℂ] ℂ)
    (y : T → ℂ) (hy : J (eval (fun t => algebraMap ℂ A (y t)) P) ≠ 0) :
    ∃ q : T → qbar, (∀ t, IsOfFinOrder (q t)) ∧
      J (eval (fun t => algebraMap ℂ A (q t : ℂ)) P) ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, J (coeff a P) ≠ 0 := by
    by_contra! h
    apply hy
    rw [P.as_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [eval_monomial, Finsupp.prod]
    simp only [← map_pow, ← map_prod]
    rw [mul_comm, ← Algebra.smul_def, map_smul, h, smul_zero]
  obtain ⟨q, hq, h⟩ := root_grid P a J
  exact ⟨q, hq, norm_pos_iff.mp ((norm_pos_iff.mpr ha).trans_le h)⟩

/-- If a split probe is detected by the linear observation for an
arbitrary polynomial direction, one can specialize the coefficients
of that direction to roots of unity. -/
private lemma arith_direction {V : Type} (J : MvPolynomial V ℂ →ₗ[ℂ] ℂ)
    {H E : I → MvPolynomial V ℂ} {j : ℕ} (h : J (splitDot f j H E) ≠ 0) :
    ∃ W : I → MvPolynomial V qbar,
      (∀ z a, IsIntegral ℤ (coeff a (W z))) ∧
      (∀ (σ : qbar →+* ℂ) z a, ‖σ (coeff a (W z))‖ ≤ 1) ∧
      J (splitDot f j H (map (algebraMap qbar ℂ) ∘ W)) ≠ 0 := by
  classical
  let D (z : I) : MvPolynomial (I × (V →₀ ℕ)) (MvPolynomial V ℂ) :=
    ∑ a ∈ (E z).support, X (z, a) * C (monomial a 1)
  let P := splitDot f j (C ∘ H) D
  have evalP (u : I × (V →₀ ℕ) → ℂ) :
      eval (fun t => C (u t)) P =
        splitDot f j H (fun z => ∑ a ∈ (E z).support, monomial a (u (z, a))) := by
    unfold P
    rw [map_splitDot]
    congr 1 <;> funext <;> simp [D, C_mul_monomial]
  let y (t : I × (V →₀ ℕ)) := coeff t.2 (E t.1)
  have hy : J (eval (fun t => C (y t)) P) ≠ 0 := by
    rw [evalP]
    simpa only [y, ← as_sum] using h
  obtain ⟨q, hq, hne⟩ := root_grid_ne P J y hy
  let W (z : I) := ∑ a ∈ (E z).support, monomial a (q (z, a))
  have hc z a : coeff a (W z) = if a ∈ (E z).support then q (z, a) else 0 := by
    simp only [W, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  refine ⟨W, fun z a => ?_, fun σ z a => ?_, ?_⟩
  · rw [hc]
    split
    · exact isIntegral_root (hq _)
    · exact isIntegral_zero
  · rw [hc]
    split
    · exact (σ.toMonoidHom.isOfFinOrder (hq _)).norm_eq_one.le
    · simp
  · change J (eval (fun t => C (q t : ℂ)) P) ≠ 0 at hne
    rw [evalP (fun t => (q t : ℂ))] at hne
    simpa [Function.comp_def, W, map_monomial] using hne

end Specialize

variable {K : Type} [Field K] [NumberField K] {i : Arith.RootI K}
  {n : Type} [Fintype n] [DecidableEq n]
  {cmp : Comparison K n} {S : Marks K}
  {D : KeyData i cmp S} {hi lo : ℕ} {R : ℝ}
  {X : Samples L → Matrix n n K} {e : n ↪ Lane L}
  {d : Vars L →₀ ℕ} {G : ℝ}

private lemma damp_one : damp R (1 : Poly L) = 1 := by
  simpa using damp_C (σ := Vars L) R (1 : ℂ)

private lemma precision_nonneg (p : Pace L) : 0 ≤ precision p := by
  unfold precision
  positivity

namespace Active

variable (s : Active D hi lo R p X e d G k)
include s

private lemma hone : 1 ≤ height p := s.budget_one.trans s.budget_le

private lemma double : exp (height p) ≤ exp (2 * height p) :=
  Real.exp_le_exp.mpr (by linarith only [s.hone])

private lemma double_plus : 1 + exp (height p) ≤ exp (2 * height p) := by
  rw [two_mul, Real.exp_add]
  have h := two_le_exp s.hone
  linarith only [h, mul_le_mul_of_nonneg_right h (Real.exp_pos (height p)).le]

/-- Perturb the direction at the normalized scale. -/
private lemma direction_bound (t : ℂ) (ht : ‖t‖ = 1)
    (z : ℂ) (hz : ‖z‖ = exp (-precision p))
    {u w : Poly L} (hu : ‖u‖ ≤ exp (-precision p))
    (hw : damp R w ≤ exp (height p)) :
    damp R (C z⁻¹ * u + C t * w) ≤ exp (2 * height p) := by
  refine le_trans ?_ s.double_plus
  refine (map_add_le_add ..).trans (add_le_add ((map_mul_le_mul ..).trans ?_)
    ((map_mul_le_mul ..).trans ?_))
  · rw [damp_C, norm_inv, hz, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    exact (damp_le_norm s.Rpos.le _).trans hu
  · rw [damp_C, ht, one_mul]
    exact hw

/-- Cost comparison forces small order increase. -/
private lemma order_le (j h : ℕ) {M : ℝ}
    (hle : exp (-precision p) ^ j * exp (-3 * R * G) ≤
      exp k * (exp (-precision p) ^ h * M))
    (hb : M ≤ exp (4 * (2 * height p) * k + 2 * R * G)) :
    (h : ℝ) ≤ j + k / (2 * (m L : ℝ)) := by
  have hle' := hle.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (by positivity)) (Real.exp_pos _).le)
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp] at hle'
  have hk := le_mul_of_one_le_left (Nat.cast_nonneg k) s.hone
  by_contra! h
  linarith only [mul_le_mul_of_nonneg_left h.le (precision_nonneg p), hle', hk,
    s.small, s.saving, s.kG_le, s.kGpos]

/-- Retain detection under displacement. Scale the auxiliary variable
as well as the displacement to get gain from any large order jump. -/
private lemma displace (hf : SmallProbe p f)
    {M : Samples L → Matrix n n ℂ}
    (hM : ∀ l a b, ‖M l a b‖ ≤ exp (R + R * p.w l))
    {b : Vars L →₀ ℕ} (hb : SameGrade e d b)
    {j : ℕ} {A B E : I → Poly L}
    (hlarge : exp (-3 * R * G) ≤ ‖observe e M b (splitDot f j A E)‖)
    (hclose : ∀ i, ‖A i - B i‖ ≤ exp (-precision p))
    (hB : ∀ i, ‖B i‖ ≤ exp (2 * height p))
    (hE : ∀ i, damp R (E i) ≤ exp (height p)) :
    ∃ h E', observe e M b (splitDot f h B E') ≠ 0 ∧
      (h : ℝ) ≤ j + k / (2 * (m L : ℝ)) := by
  let z : ℂ := exp (-precision p)
  have hz : ‖z‖ = exp (-precision p) := Complex.norm_of_nonneg (Real.exp_pos _).le
  have hz0 : z ≠ 0 := by unfold z; exact_mod_cast (Real.exp_pos _).ne'
  let U := algebraMap ℂ (Poly L) z⁻¹ • (A - B)
  have hA : B + algebraMap ℂ (Poly L) z • U = A := by
    unfold U
    rw [smul_smul, ← map_mul, mul_inv_cancel₀ hz0, map_one, one_smul, add_sub_cancel]
  obtain ⟨h, t, ht, hle⟩ := shift_scaled (f := f) (observe e M b) j B U E z
  rw [hA, hz] at hle
  have hle' := (mul_le_mul_of_nonneg_left hlarge
    (pow_nonneg (Real.exp_pos _).le _)).trans hle
  refine ⟨h, U + algebraMap ℂ (Poly L) t • E, ?_, s.order_le _ _ hle' ?_⟩
  · intro h0
    rw [h0, norm_zero, mul_zero, mul_zero] at hle'
    exact not_lt_of_ge hle' (by positivity)
  · exact s.operator_bound hM hb (hf.estimate damp_one (by linarith only [s.hone])
      (by linarith only [s.hone, s.budget_le])
      (fun i => (damp_le_norm s.Rpos.le _).trans (hB i))
      (fun i => s.direction_bound t ht z hz (hclose i) (hE i)) h)

private lemma via_den {P : MvPolynomial (Vars L) qbar} (den : qbar) (hd : den ≠ 0)
    (hd' : ∀ σ : qbar →+* ℂ, ‖σ den‖ ≤ exp (height p * k))
    (hint : ∀ a, IsIntegral ℤ (coeff a (C den * P)))
    (hb : ∀ σ : qbar →+* ℂ, damp R (map σ P) ≤ exp (4 * height p * k))
    (hne : s.jet (map (algebraMap qbar ℂ) P) ≠ 0) :
    ∃ σ t, D.views σ t ∧ ∃ b, SameGrade e d b ∧
      charge e p.w (D.wt t.2) b ≤ D.κ / 2 * G ∧
      exp (-3 * R * G) ≤ ‖s.lowObs t b (map σ P)‖ := by
  have he (σ : qbar →+* ℂ) : map σ (C den * P) = σ den • map σ P := by
    rw [map_mul, map_C, Algebra.smul_def]
    rfl
  have hne' : s.jet (map (algebraMap qbar ℂ) (C den * P)) ≠ 0 := by
    rw [he, map_smul, smul_eq_mul]
    exact mul_ne_zero ((map_ne_zero _).mpr hd) hne
  have hb' (σ : qbar →+* ℂ) : damp R (map σ (C den * P)) ≤ exp (D.κ / 8 * G) := by
    rw [map_mul, map_C]
    have : damp R (C (σ den) : Poly L) ≤ exp (height p * k) :=
      (damp_C ..).le.trans (hd' σ)
    exact (bound_mul this (hb σ)).trans (Real.exp_le_exp.mpr
      (by linarith only [s.small, s.kGpos]))
  obtain ⟨σ, t, hv, b, hb, hc, h⟩ := s.propagate hint hb' hne'
  refine ⟨σ, t, hv, b, hb, hc, ?_⟩
  change _ ≤ ‖s.lowObs t b _‖ at h
  rw [he, map_smul, norm_smul] at h
  apply le_of_mul_le_mul_left _ (Real.exp_pos (height p * k))
  rw [← Real.exp_add]
  refine le_trans (Real.exp_le_exp.mpr ?_)
    (h.trans (mul_le_mul_of_nonneg_right (hd' σ) (norm_nonneg _)))
  linarith only [s.small, s.kGpos, s.kG_le]

variable {model : InfinitePlace K × S → (I → Poly L) → Prop}
  {T : I → Poly L} {den : qbar} {H : I → MvPolynomial (Vars L) qbar} {j h : ℕ}

private lemma of_low (hf : SmallProbe p f)
    (ha : ArithApprox D.views model (height p) (precision p) T den H)
    (hh : (h : ℝ) ≤ j + k / (2 * (m L : ℝ)))
    {σ t} (hv : D.views σ t) {b} (hb : SameGrade e d b)
    (hc : charge e p.w (D.wt t.2) b ≤ D.κ / 2 * G)
    {E : I → Poly L}
    (hlarge : exp (-3 * R * G) ≤
      ‖s.lowObs t b (splitDot f h (map σ ∘ H) E)‖)
    (hE : ∀ i, damp R (E i) ≤ exp (height p)) :
    s.Goal model f j := by
  obtain ⟨B, hm, he⟩ := ha.low σ t hv
  have hbnd z : ‖B z‖ ≤ exp (2 * height p) := by
    rw [← sub_add_cancel (B z) (map σ (H z))]
    refine ((norm_add_le ..).trans (add_le_add ?_ (ha.house σ z))).trans s.double_plus
    rw [norm_sub_rev]
    exact (he z).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (precision_nonneg p)))
  obtain ⟨h', E', hne, hle⟩ := s.displace hf (s.low_entries t) hb hlarge he hbnd hE
  let φ : Poly L →+* Poly L := (pump e (fun _ => (D.Low lo t)⁻¹)).toRingHom
  refine ⟨t, φ ∘ B, φ ∘ E', h', b, ?_, ?_, ?_, hb, hc⟩
  · have hcancel : (fun z => pump e (fun _ => D.Low lo t) ((φ ∘ B) z)) = B := by
      funext z
      change pump _ _ (pump _ _ _) = _
      rw [pump_pump]
      refine Eq.trans ?_ (pump_one e (B z))
      congr 2
      let := (D.unit_Low s.lo_pos t).invertible
      funext l
      exact Matrix.inv_mul_of_invertible _
    rwa [hcancel]
  · rw [← map_splitDot]
    exact hne
  · rw [mul_comm 2, div_mul_eq_div_div] at hh hle
    linarith only [hh, hle]

private lemma of_arith (hf : SmallProbe p f)
    (ha : ArithApprox D.views model (height p) (precision p) T den H)
    (hh : (h : ℝ) ≤ j + k / (2 * (m L : ℝ))) {E : I → Poly L}
    (hne : s.jet (splitDot f h (map (algebraMap qbar ℂ) ∘ H) E) ≠ 0) :
    s.Goal model f j := by
  obtain ⟨W, hint, hc, hne⟩ := arith_direction s.jet hne
  have hw (σ : qbar →+* ℂ) (z : I) : damp R (map σ (W z)) ≤ exp (height p) := by
    refine (damp_le_exp_card s.one_le ?_).trans (Real.exp_le_exp.mpr s.vars)
    simpa only [coeff_map] using hc σ z
  have hb (σ : qbar →+* ℂ) :
      damp R (map σ (splitDot f h H W)) ≤ exp (4 * height p * k) := by
    rw [map_splitDot]
    exact hf.estimate damp_one s.hone s.budget_le
      (fun z => (damp_le_norm s.Rpos.le _).trans (ha.house σ z)) (hw σ) h
  have hi : ∀ a, IsIntegral ℤ (coeff a (C (den ^ (k-h)) * splitDot f h H W)) := by
    rw [map_pow, ← splitDot_smul_left]
    change splitDot _ _ _ _ ∈ coeffsSubring _ (integralClosure ℤ (↥qbar)).toSubring
    apply mem_splitDot _ hint
    intro z a
    rw [Pi.smul_apply, smul_eq_mul, coeff_C_mul_apply]
    exact ha.integral z a
  have hd (σ : qbar →+* ℂ) : ‖σ (den ^ (k-h))‖ ≤ exp (height p * k) := by
    rw [map_pow, norm_pow, mul_comm, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) (ha.house_den σ) (k-h)).trans
      (pow_le_pow_right₀ (Real.one_le_exp (zero_le_one.trans s.hone)) (Nat.sub_le _ _))
  rw [← map_splitDot] at hne
  obtain ⟨σ, t, hv, b, hb, hc, hn⟩ := s.via_den _ (pow_ne_zero _ ha.ne) hd hi hb hne
  rw [map_splitDot] at hn
  exact s.of_low hf ha hh hv hb hc hn (hw σ)

private lemma of_deform (hf : SmallProbe p f)
    (hd : Deform D.views model (height p) (precision p) T)
    {E : I → Poly L} (hE : ∀ i, damp R (E i) ≤ exp (height p))
    (hlarge : exp (-R * G) ≤ ‖s.jet (splitDot f j T E)‖) :
    s.Goal model f j := by
  obtain ⟨curve, h0, ha⟩ := hd
  let val (x : Poly L) (z : I) := (curve z).eval x
  let P := splitDot f j curve (Polynomial.C ∘ E)
  have evalP x : P.eval x = splitDot f j (val x) E := by
    change Polynomial.evalRingHom x (splitDot _ _ _ _) = _
    rw [map_splitDot]
    congr 1
    funext; simp
  obtain ⟨z, hz, h⟩ := P.exists_root_norm_ge_coeff 0 s.jet
  rw [Polynomial.coeff_zero_eq_eval_zero, evalP, evalP, show val 0 = T from funext h0] at h
  obtain ⟨den, H, ha⟩ := ha z hz.norm_eq_one
  have hlarge' : exp (-3 * R * G) ≤ ‖s.jet (splitDot f j (val (C z)) E)‖ :=
    (Real.exp_le_exp.mpr (by linarith only [s.kGpos, s.kG_le])).trans (hlarge.trans h)
  let incl := algebraMap qbar ℂ
  have hc i : ‖val (C z) i - (map incl ∘ H) i‖ ≤ exp (-precision p) :=
    (norm_sub_rev ..).le.trans (ha.high i)
  obtain ⟨h, E', hne, hh⟩ := s.displace hf s.high_entries (.refl _ _) hlarge' hc
    (fun i => (ha.house _ i).trans s.double) hE
  exact s.of_arith hf ha hh hne

private lemma of_family (hf : SmallProbe p f) {Param : Type}
    {A E : I → MvPolynomial Param (Poly L)} (hE : SmallFamily p E)
    (hd : ∀ q : Param → qbar, (∀ a, IsOfFinOrder (q a)) →
      Deform D.views model (height p) (precision p)
        (fun z => pump e (fun _ => D.High hi) (eval (fun a => C (q a : ℂ)) (A z))))
    (a : Param →₀ ℕ)
    (hlarge : exp (-R * G) ≤ ‖coeff d (pump e (fun l => D.HighX hi (X l))
      (coeff a (splitDot f j A E)))‖) :
    s.Goal model f j := by
  obtain ⟨q, hq, h⟩ := root_grid (splitDot f j A E) a
    (observe e (fun l => D.HighX hi (X l)) d)
  let φ : MvPolynomial Param (Poly L) →+* Poly L :=
    (pump e (fun _ => D.High hi)).toRingHom.comp (eval (fun a => C (q a : ℂ)))
  have hd' : Deform D.views model (height p) (precision p) (φ ∘ A) := hd q hq
  apply s.of_deform hf hd' (E := φ ∘ E)
  · intro z
    refine (damp_pump_le e s.Rpos.le (fun _ => s.high) _).trans ?_
    refine (norm_eval_le ?_ _).trans ((hE.norm z).trans (Real.exp_le_exp.mpr s.budget_le))
    intro a
    exact (norm_C _).le.trans (hq a).norm_eq_one.le
  · rw [← map_splitDot]
    change _ ≤ ‖coeff d (pump e (fun l => (X l).map (i.embedding D.star))
      (pump e (fun _ => D.High hi) (eval (fun a => C (q a : ℂ)) (splitDot f j A E))))‖
    rw [pump_pump]
    exact hlarge.trans h

end Active

private theorem Ready.works (r : Ready D hi lo p X) : Works D hi lo p := by
  constructor
  intro e I _ k f hf Param A E hA hE model hd j β hmin hmax hne
  obtain ⟨a, ha⟩ := hne
  have hint : coeff a (splitDot f j A E) ∈ coeffsSubring _ ⊥ :=
    mem_coeffsSubring.mp (mem_splitDot hA.integer hE.integer j) a
  have hb : ‖splitDot f j A E‖ ≤ exp (4 * budget p * k) :=
    hf.estimate (v := SeminormedRing.toRingSeminorm (MvPolynomial Param (Poly L)))
      (by simp) r.budget_one le_rfl hA.norm hE.norm j
  obtain ⟨R, d, G, s, hs, h⟩ := r.start e hf.pos hmin hmax _ ha hint
    ((norm_coeff_le ..).trans hb)
  obtain ⟨t, Y, E', j', β', hm, hne, hj, hs', hc⟩ := s.of_family hf hE hd a h
  rw [hs.blockMass_eq, s.mass]
  exact ⟨t, Y, E', j', β', hm, hne, hj, hs.trans hs', hc⟩

theorem Results.assemblyStep [JetEstimate] : Results := by
  constructor
  intro K _ _ i n _ _ cmp S D hi lo hhi hlo
  filter_upwards [eventually_ready D hhi hlo] with L h
  filter_upwards [h] with p h sample
  choose X hX using sample
  exact (h X hX).works

end OAI.NumberTheory.Transcendence.CurvePeriods.Boost
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_JetMat
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrices on jets

`jetMat` is multiplication by a power series matrix on finite jets. `translateMat` records
Taylor coefficients of a polynomial at a new center. Matrices act from the left throughout.
These will be the building blocks for continuation gates on curves.
-/

section

noncomputable section
namespace OAI.NumberTheory.Transcendence

open scoped Kronecker
variable {α β γ R S : Type*}

section translateMat
variable [CommSemiring R]
open Polynomial

variable (m n : ℕ) (a : R)

theorem translateMat_apply (i j) :
    translateMat m n a i j = j.val.choose i.val * a ^ (j.val - i.val) := by
  rw [translateMat, Matrix.of_apply, taylor_coeff, ← monomial_one_right_eq_X_pow,
    hasseDeriv_monomial, eval_monomial, mul_one]

theorem coeff_taylor_eq_sum_translateMat (p : R[X]) (hp : p.natDegree < n) (i : Fin m) :
    (taylor a p).coeff i = ∑ j, translateMat m n a i j * p.coeff j.val := by
  have H := p.as_sum_range_C_mul_X_pow' hp
  rw [← Fin.sum_univ_eq_sum_range] at H
  conv_lhs => rw [H, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [taylor_mul, taylor_C, coeff_C_mul, mul_comm]
  rfl

theorem translateMat_mul {ℓ m n : ℕ} (h : n ≤ m) (a b : R) :
    translateMat ℓ m a * translateMat m n b = translateMat ℓ n (a + b) := by
  ext i j
  symm
  rw [Matrix.mul_apply]
  rw [translateMat, Matrix.of_apply, ← taylor_taylor]
  rw [coeff_taylor_eq_sum_translateMat ℓ m]
  · rfl
  · rw [natDegree_taylor]
    exact (natDegree_X_pow_le j.val).trans_lt (j.isLt.trans_le h)

end translateMat

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Seed_Pascal
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# One clock

Basic calculations for the single-variable translation and differential
operators used at B. No truncation ambiguity: operators on polynomials,
read out in a finite range of coefficients.

A key calculation (`packet`) is a communication trick. To recover an
output jet at a center, it suffices to apply the *same* operator on a
shorter input polynomial determined locally at another center.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Seed

open Polynomial

variable {R : Type}

section
variable [CommSemiring R] {n : ℕ}

theorem map_pascal {S : Type} [CommSemiring S] (f : R →+* S)
    (x : R) (k i : ℕ) : f (pascal x k i) = pascal (f x) k i := by
  simp [pascal]

theorem pascal_high (x : R) {k i : ℕ} (h : i < k) :
    pascal x k i = 0 := by
  simp [pascal, Nat.choose_eq_zero_of_lt h]

theorem translateMat_eq_pascal (x : R) {m n : ℕ} (k : Fin m) (i : Fin n) :
    translateMat m n x k i = pascal x k.val i.val :=
  translateMat_apply ..

theorem coeff_taylor_pow (x : R) (k i : ℕ) :
    (taylor x (X ^ i)).coeff k = pascal x k i :=
  translateMat_eq_pascal x (Fin.last k) (Fin.last i)

theorem pascal_zero (k i : ℕ) :
    pascal (0 : R) k i = if k = i then 1 else 0 := by
  rw [← coeff_taylor_pow, taylor_zero, coeff_X_pow]

theorem pascal_apply (x : R) (k : ℕ) (f : R[X]) (hf : f.natDegree < n) :
    (taylor x f).coeff k =
      ∑ i : Fin n, pascal x k i.val * f.coeff i.val := by
  simpa only [translateMat_eq_pascal, Fin.val_last] using
    coeff_taylor_eq_sum_translateMat (k+1) n x f hf (Fin.last k)

theorem pascal_add (x y : R) (k : ℕ) (i : Fin n) :
    pascal (x+y) k i.val = ∑ j : Fin n, pascal x k j.val * pascal y j.val i.val := by
  have h := congrArg (fun A : Matrix (Fin (k+1)) (Fin n) R => A (Fin.last k) i)
    (translateMat_mul le_rfl x y)
  simp only [Matrix.mul_apply, translateMat_eq_pascal] at h
  exact h.symm

theorem pascal_scale (c x : R) (k i : ℕ) :
    pascal x k i * c ^ i = c ^ k * pascal (c*x) k i := by
  rcases lt_or_ge i k with h | h
  · simp [pascal_high _ h]
  have hc : c ^ i = c ^ k * c ^ (i-k) := by rw [← pow_add, Nat.add_sub_cancel' h]
  simp only [pascal, mul_pow, hc]
  ring

theorem taylor_hasse (x : R) (a : ℕ) (f : R[X]) :
    taylor x (hasseDeriv a f) = hasseDeriv a (taylor x f) := by
  ext k
  rw [taylor_coeff, ← LinearMap.comp_apply, hasseDeriv_comp, LinearMap.smul_apply,
    hasseDeriv_coeff, taylor_coeff]
  rw [Nat.choose_symm_add]
  simp [nsmul_eq_mul]

theorem applyOp_eq (x : R) (a b : ℕ) (f : R[X]) :
    applyOp x a b f = X^b * hasseDeriv a (taylor x f) :=
  rfl

theorem coeff_applyOp_pow (x : R) (a b k i : ℕ) :
    (applyOp x a b (X^i)).coeff k = op x a b k i := by
  rw [applyOp_eq, coeff_X_pow_mul', hasseDeriv_coeff, coeff_taylor_pow]
  rfl

theorem op_high (x : R) {a b k i : ℕ} (h : i + b < k + a) :
    op x a b k i = 0 := by
  rw [op]; split
  · rw [pascal_high _ (by omega), mul_zero]
  · rfl

theorem op_zero (a b k i : ℕ) :
    op (0 : R) a b k i = if i+b = k+a then (i.choose a : R) else 0 := by
  rw [op, pascal_zero]
  by_cases h : b ≤ k
  · rw [ite_eq_left h]
    by_cases e : k - b + a = i
    · rw [ite_eq_left e, ite_eq_left (by omega), mul_one, e]
    · rw [ite_eq_right e, ite_eq_right (by omega), mul_zero]
  · rw [ite_eq_right h]
    split
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    · rfl

theorem coeff_applyOp (x : R) (a b k : ℕ) (f : R[X]) (hf : f.natDegree < n) :
    (applyOp x a b f).coeff k =
      ∑ i : Fin n, op x a b k i.val * f.coeff i.val := by
  rw [applyOp_eq, coeff_X_pow_mul', hasseDeriv_coeff, pascal_apply x _ f hf]
  by_cases h : b ≤ k
  · simp [op, h, Finset.mul_sum, mul_assoc]
  · simp [op, h]

theorem natDegree_applyOp (x : R) {a b extra : ℕ}
    (hb : b ≤ a + extra) (f : R[X]) :
    (applyOp x a b f).natDegree ≤ f.natDegree + extra := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_applyOp _ _ _ _ _ (Nat.lt_succ_self _)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [op_high _ (by omega), zero_mul]

/-- The constant-coefficient differential operator preceding the multiplication
by `X^b` is determined by its projection to output constant term. -/
theorem op_flat (x : R) (a b k i : ℕ) :
    op x a b k i =
      (if b ≤ k then (i.choose (k-b) : R) else 0) * pascal x a (i-(k-b)) := by
  rw [op]
  split
  · let d := k-b
    change ((d+a).choose a : R) * pascal x (d+a) i =
      (i.choose d : R) * pascal x a (i-d)
    rw [pascal, pascal, Nat.sub_sub, ← mul_assoc, ← mul_assoc,
      mul_comm ((d+a).choose a : R), ← Nat.cast_mul, ← Nat.cast_mul]
    rw [← Nat.choose_symm_add, Nat.choose_mul (Nat.le_add_right d a), Nat.add_sub_cancel_left]
  · rw [zero_mul]

theorem pascal_add_high (x y : R) (a i : ℕ) (hi : i < n) :
    pascal (x+y) a i = ∑ e ∈ Finset.range n,
      ((a+e).choose a : R) * y^e * pascal x (a+e) i := by
  let g j := pascal y a j * pascal x j i
  calc
    pascal (x+y) a i = ∑ j ∈ Finset.range (a+n), g j := by
      rw [add_comm x y, ← Fin.sum_univ_eq_sum_range]
      exact pascal_add _ _ _ ⟨i, by omega⟩
    _ = ∑ e ∈ Finset.range n, g (a+e) := by
      have h : ∑ j ∈ Finset.range a, g j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        dsimp [g]
        rw [pascal_high _ (Finset.mem_range.mp hj), zero_mul]
      rw [Finset.sum_range_add, h, zero_add]
    _ = _ := by simp [g, pascal]

theorem op_add (x y : R) (a b k i : ℕ) (hi : i < n) :
    op (x+y) a b k i = ∑ e ∈ Finset.range n,
      ((a+e).choose a : R) * y^e * op x (a+e) b k i := by
  rw [op_flat, pascal_add_high _ _ _ _ (lt_of_le_of_lt (Nat.sub_le ..) hi),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [op_flat, mul_left_comm]

theorem polyOfCoeffs_degree (f : Fin n → R) : (polyOfCoeffs f).degree < n :=
  mem_degreeLT.mp ((degreeLTEquiv R n).symm f).property

theorem polyOfCoeffs_coeff (f : Fin n → R) (i : Fin n) :
    (polyOfCoeffs f).coeff i = f i :=
  congrFun ((degreeLTEquiv R n).apply_symm_apply f) i

theorem polyOfCoeffs_natDegree (f : Fin n → R) (hn : 0 < n) :
    (polyOfCoeffs f).natDegree < n := by
  by_cases h : polyOfCoeffs f = 0
  · rwa [h, natDegree_zero]
  · exact (natDegree_lt_iff_degree_lt h).mpr (polyOfCoeffs_degree f)

end

/-! ## Short packets -/

section

variable [CommRing R]

variable {K : ℕ}

theorem natDegree_shorten (hK : 0 < K) (w : R) (i : ℕ) :
    (shorten K w i).natDegree < K := by
  rw [shorten, natDegree_taylor]
  exact polyOfCoeffs_natDegree _ hK

theorem taylor_shorten (w : R) (i : ℕ) {k : ℕ} (hk : k < K) :
    (taylor w (X^i)).coeff k = (taylor w (shorten K w i)).coeff k := by
  rw [coeff_taylor_pow, shorten, taylor_taylor, add_neg_cancel, taylor_zero]
  exact (polyOfCoeffs_coeff (fun j => pascal w j.val i) ⟨k, hk⟩).symm

theorem output_shorten (v y : R) {a j : ℕ} (b i : ℕ) (hj : j + a < K) :
    (taylor v (applyOp y a b (X^i))).coeff j =
    (taylor v (applyOp y a b (shorten K (v+y) i))).coeff j := by
  simp only [applyOp_eq, taylor_mul, taylor_hasse, taylor_taylor, coeff_mul,
    hasseDeriv_coeff]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [taylor_shorten (v+y) i (K := K)]
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hd
  omega

/-- Read jet of output computed on a long input, by shortening the input
at v+y, applying the same operator on short registers (without needing v
for this middle step), and reading at v. D/K are input lengths; output
may grow by extra. -/
theorem packet (v y : R) {D extra a b j : ℕ} (hb : b ≤ a + extra)
    (hj : j+a < K) (i : Fin D) :
    ∑ k : Fin (D+extra), pascal v j k.val * op y a b k.val i.val =
      ∑ k : Fin (K+extra), pascal v j k.val *
        ∑ u : Fin K, op y a b k.val u.val * packetCode K (v+y) i.val u.val := by
  have hs := natDegree_shorten (K := K) (by omega) (v+y) i.val
  have long : (applyOp y a b (X^i.val)).natDegree < D+extra :=
    lt_of_le_of_lt (natDegree_applyOp _ hb _)
      (Nat.add_lt_add_right ((natDegree_X_pow_le _).trans_lt i.isLt) _)
  have short : (applyOp y a b (shorten K (v+y) i.val)).natDegree < K+extra :=
    lt_of_le_of_lt (natDegree_applyOp _ hb _) (Nat.add_lt_add_right hs _)
  simp_rw [packetCode, ← coeff_applyOp _ _ _ _ _ hs, ← coeff_applyOp_pow]
  rw [← pascal_apply _ _ _ long, ← pascal_apply _ _ _ short]
  exact output_shorten v y b _ hj

end

/-! ## Rectangular jets -/

section
variable {I : Type} [Fintype I] {D : I → ℕ} [CommSemiring R]

theorem map_jetRow {S : Type} [CommSemiring S] (f : R →+* S)
    (x : I → R) (j : I → ℕ) (b : Monos D) :
    f (jetRow x j b) = jetRow (f ∘ x) j b := by
  simp [jetRow, map_pascal]

theorem jetRow_zero (a b : Monos D) :
    jetRow (R := R) 0 (inds a) b = if a = b then 1 else 0 := by
  simp [jetRow, inds, pascal_zero, Finset.prod_ite_zero, Fin.ext_iff, funext_iff]

variable [DecidableEq I]

theorem jetRow_add (x y : I → R) (j : I → ℕ) (b : Monos D) :
    jetRow (x+y) j b = ∑ a : Monos D, jetRow x j a * jetRow y (inds a) b := by
  simp only [jetRow, Pi.add_apply, pascal_add, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum ..

theorem boxJet_zero (a : Monos D) (f : Monos D → R) : boxJet 0 (inds a) f = f a := by
  simp [boxJet, jetRow_zero]

theorem boxJet_add (x y : I → R) (j : I → ℕ) (f : Monos D → R) :
    boxJet (x+y) j f = boxJet x j (fun a : Monos D => boxJet y (inds a) f) := by
  simp only [boxJet, jetRow_add, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem boxJet_scale (c : R) (x : I → R) (j : I → ℕ) (f : Monos D → R) :
    boxJet x j (fun b => c ^ (∑ i, inds b i) * f b) =
      c ^ (∑ i, j i) * boxJet (fun i => c * x i) j f := by
  rw [boxJet, boxJet, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← mul_assoc]
  simp only [jetRow, inds, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, pascal_scale]

end

end OAI.NumberTheory.Transcendence.CurvePeriods.Seed
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_Grid_Vandermonde
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vandermonde transforms on finite grids

`vander n z`: rows indexed by samples `i : ι`, columns powers `0,...,n-1`. Entry
`z i ^ j` at `(i,j)`. The Lagrange matrix is inverse when there are exactly
`n` distinct samples. We bundle this change of basis in `vanderCoord`, and
estimate its norm. Logs in the estimates are natural.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open Finset Matrix Polynomial
open MatrixApprox

variable {ι R K : Type*} {n : ℕ}

section Vander
variable [CommSemiring R] (z : ι → R)

theorem vander_apply (i : ι) (j : Fin n) : vander n z i j = z i ^ (j : ℕ) := rfl

end Vander

section Interp
variable [Field K] [Fintype ι] {z : ι → K}

theorem lagrange_apply [DecidableEq ι] (j : Fin n) (i : ι) :
    lagrange n z j i = (Lagrange.basis univ z i).coeff j := by
  unfold lagrange
  rw [of_apply]
  congr!

theorem lagrange_mulVec [DecidableEq ι] (r : ι → K) :
    lagrange n z *ᵥ r = fun j : Fin n => (Lagrange.interpolate univ z r).coeff j := by
  ext j
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul,
    mulVec, dotProduct, lagrange_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem lagrange_mulVec_eval (hz : Function.Injective z)
    {p : K[X]} (hp : p.degree < Fintype.card ι) :
    lagrange n z *ᵥ (fun i => p.eval (z i)) = fun j : Fin n => p.coeff j := by
  classical
  simp only [lagrange_mulVec, ← Lagrange.eq_interpolate hz.injOn (by rwa [card_univ])]

theorem lagrange_mul_vander_of_le [DecidableEq (Fin n)] (hc : n ≤ Fintype.card ι)
    (hz : Function.Injective z) :
    lagrange n z * vander n z = 1 := by
  ext i j
  have hd : (X ^ (j : ℕ) : K[X]).degree < Fintype.card ι := by
    rw [degree_X_pow]
    exact_mod_cast j.isLt.trans_le hc
  simpa only [mulVec, dotProduct, eval_X_pow, coeff_X_pow, Matrix.mul_apply, vander_apply,
    Matrix.one_apply, Fin.val_inj] using congrFun (lagrange_mulVec_eval (n := n) hz hd) i

end Interp

/-! ## Bounds

We first bound the Lagrange coefficients for an absolute value. The parameter
`c` in `v(x-y) ≤ c * max(v x, v y)` can be set to 2 in general or 1 if nonarchimedean.
-/

open Real (exp)

end OAI.NumberTheory.Transcendence.Grid
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Moment
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A moment-code degeneration

Move labels can act as pure translations on a suitable score assigned to
the positions. The positions used for input are chosen so the score is
injective there. Decode at destination by the first `n` moments of the
score, scaled by parameter `ξ`; encode by the inverse transform at
the input positions. Then each move induces precisely a triangular
Pascal matrix, degenerating simultaneously to identity at `ξ = 0`.
Encoder may be singular at zero, but not on the unit circle.

Here we give the linear algebra.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Moment

open scoped Matrix Matrix.Norms.Operator
open Seed Grid

variable {U V S : Type*}

/-! ## Function incidence matrices -/

section

variable {R T : Type*}

section
variable (R) [Zero R] [One R] [DecidableEq V]

theorem send_eq (f : U → V) : send R f = (1 : Matrix V V R).submatrix id f := by
  unfold send; congr!

theorem send_apply (f : U → V) (y x) : send R f y x = if y = f x then 1 else 0 := by
  rw [send_eq]; exact Matrix.one_apply

end

section
variable [Semiring R]

variable [Fintype V]

theorem mul_send (A : Matrix S V R) (f : U → V) :
    A * send R f = A.submatrix id f := by
  classical
  exact Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply, send_apply]

end

end

/-! ## Encoder and decoder -/

variable (n : ℕ)

theorem decoder_apply (h : U → ℂ) (ξ : ℂ) (i : Fin n) (x) :
    decoder n h ξ i x = (ξ * h x) ^ i.val := by
  rw [decoder, dil, Matrix.diagonal_mul, Matrix.transpose_apply, vander_apply, mul_pow]

theorem dil_mul_inv {ξ : ℂ} (hξ : ξ ≠ 0) : dil n ξ * dil n ξ⁻¹ = 1 := by
  simp only [dil, Matrix.diagonal_mul_diagonal, ← mul_pow, mul_inv_cancel₀ hξ, one_pow]
  exact Matrix.diagonal_one

theorem decoder_send [Fintype V] (h : V → ℂ) (ξ : ℂ) (f : S → V) :
    decoder n h ξ * send ℂ f = decoder n (h ∘ f) ξ := by
  rw [mul_send]
  exact Matrix.ext fun _ _ ↦ by simp [decoder_apply]

theorem decoder_shift {h h' : S → ℂ} {g : ℂ} (hg : ∀ x, h' x = h x + g) (ξ : ℂ) :
    decoder n h' ξ = (translateMat n n (ξ * g))ᵀ * decoder n h ξ := by
  have h0 (z : ℂ) (i) : z ^ i = pascal z 0 i := by simp [pascal]
  apply Matrix.ext
  intro i x
  rw [decoder_apply, hg, mul_add, h0, pascal_add, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.transpose_apply, translateMat_eq_pascal, decoder_apply, h0, mul_comm]

variable [Fintype S]

variable {n} {ξ : ℂ}

theorem inverse (hn : n ≤ Fintype.card S) {h : S → ℂ} (hh : Function.Injective h)
    (hξ : ξ ≠ 0) : decoder n h ξ * encoder n h ξ = 1 := by
  rw [decoder, encoder, Matrix.mul_assoc, ← Matrix.mul_assoc (vander n h)ᵀ,
    ← Matrix.transpose_mul, lagrange_mul_vander_of_le hn hh, Matrix.transpose_one,
    Matrix.one_mul, dil_mul_inv n hξ]

theorem via_send [Fintype V] (hn : n ≤ Fintype.card S)
    {h : S → ℂ} (hh : Function.Injective h)
    {h' : V → ℂ} {dest : S → V} {g : ℂ} (hg : ∀ x, h' (dest x) = h x + g)
    (hξ : ξ ≠ 0) :
    decoder n h' ξ * send ℂ dest * encoder n h ξ = (translateMat n n (ξ * g))ᵀ := by
  rw [decoder_send, decoder_shift n (h' := h' ∘ dest) hg, Matrix.mul_assoc, inverse hn hh hξ,
    Matrix.mul_one]

end OAI.NumberTheory.Transcendence.CurvePeriods.Moment
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Descent_Walk
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inl _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inr _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Concentration of loads

This is the potential descent of §i11 of paper 6. We state the impossibility
of any walk game with the following properties:

* Initial state (a monomial of bounded total mass).
* From each state, one can name a divisor (the result of stripping
  parameter dependence). It still has many heavy lanes.
* For any selection of n of those heavy lanes, there is a successor
  state, obtained from the divisor by rearranging the monomial within
  the selected lanes. It must satisfy a bias condition.
* We require these moves only within a bounded depth; with the scales
  used, that is already enough for a contradiction.

The `Walk` below uses predicates on monomials, so a state may
implicitly record additional information.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Descent

open Pace Filter Topology
open Real (log)

variable {L : ℕ}

section
variable {p : Pace L} {k : ℕ} {α β : Mono L}

theorem threshold_pos (p : Pace L) (hk : 0 < k) : 0 < threshold p k := by
  have := p.N_pos
  have := lam_pos L
  unfold threshold
  positivity

theorem Light.mono (h : Light p k α) (hle : β ≤ α) : Light p k β :=
  (Finset.sum_le_sum fun l _ => laneMass_mono p.w hle l).trans h

theorem Light.grade {n : Type} [Fintype n] {e : n ↪ Lane L}
    (h : Light p k α) (hg : SameGrade e α β) : Light p k β := by
  refine le_of_eq_of_le ?_ h
  apply Eq.symm
  rw [sum_eq_block_add_off e, sum_eq_block_add_off e (laneMass p.w β)]
  exact congrArg₂ (· + ·) (hg.blockMass_eq p.w) (Finset.sum_congr rfl fun _ hl =>
    hg.laneMass_off p.w (by simpa [Set.mem_range] using hl))
end

namespace Walk

/-! ### Strict loss under biased redistribution

A weighted log tangent inequality. Suppose before redistribution
all the numbers c+x are between exp(−δ) M and M, with x ≥ c.
The redistributed y satisfies ⟨w, y⟩ ≤ 0 for a fixed slope vector w
of strictly positive sum. We sum the inequality
`log((c+y)/M) ≤ (1+tw)(c+y)/M − 1 − log(1+tw)`.
In aggregate the linear y term costs ≤ its value for w=0;
the linear c term costs at most t/2 times the sum of w; and
the last logarithmic discount saves more than that.
-/

variable {n S : Type} [Fintype n]

private theorem tangential (y : n → ℝ) (hy : ∀ i, 0 ≤ y i)
    {c M : ℝ} (hc : 0 < c) (hM : 2 * c ≤ M)
    (hs : ∑ i, (c + y i) ≤ (Fintype.card n : ℝ) * M)
    (w : n → ℝ) (hw : 0 ≤ ∑ i, w i)
    (hbias : ∑ i, w i * y i ≤ 0) (hpos : ∀ i, 0 < 1 + w i) :
    (∑ i, log (c + y i)) + ∑ i, log (1 + w i) ≤
      (Fintype.card n : ℝ) * log M + (∑ i, w i) / 2 := by
  have hm : 0 < M := by linarith
  rw [← Finset.sum_add_distrib]
  apply le_trans (Finset.sum_le_sum (g := fun i =>
    log M - 1 + ((c + y i) + w i * c + w i * y i) / M) ?_)
  · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← le_sub_iff_add_le', div_le_iff₀ hm]
    linarith only [hs, hbias, mul_le_mul_of_nonneg_left hM hw]
  · intro i _
    have h : 0 < c + y i := add_pos_of_pos_of_nonneg hc (hy i)
    have hz := Real.log_le_sub_one_of_pos (div_pos (mul_pos h (hpos i)) hm)
    rw [Real.log_div (mul_pos h (hpos i)).ne' hm.ne', Real.log_mul h.ne' (hpos i).ne'] at hz
    linear_combination hz

private theorem discount {ε : ℝ} (hε : 0 < ε) (v : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < 1 + t * v ∧ t*v - t*ε ≤ log (1 + t*v) := by
  have hs : ContinuousAt (fun t => 1 + t * v) (0 : ℝ) := by fun_prop
  have ha := (continuousAt_const (y := (0:ℝ))).eventually_lt hs (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hb := (continuousAt_const (y := v - ε)).eventually_lt
    ((continuousAt_const (y := v)).div hs (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) (by simpa using hε)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ha, mem_nhdsWithin_of_mem_nhds hb,
    self_mem_nhdsWithin] with t hpos hlt ht
  refine ⟨hpos, le_trans ?_ (Real.one_sub_inv_le_log_of_pos hpos)⟩
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left hlt.le (le_of_lt ht)).trans_eq ?_
  rw [Pi.div_apply]
  field_simp
  ring

private theorem exists_drop [Nonempty n] [Finite S]
    {ν : S → n → ℝ} {κ : ℝ} (hκ : 0 < κ) (hν : ∀ u, κ * Fintype.card n ≤ ∑ i, ν u i) :
    ∃ δ > 0, Drop ν κ δ := by
  have he : 0 < κ / 16 := by positivity
  have disc := eventually_all.mpr fun u => eventually_all.mpr fun i =>
    discount he (ν u i - κ/2)
  obtain ⟨t, ha, ht⟩ := (disc.and self_mem_nhdsWithin).exists
  change 0 < t at ht
  let δ := t * (κ / 16)
  have hd : 0 < δ := mul_pos ht he
  refine ⟨δ, hd, ?_⟩
  intro x y c hc hx hy hxy hs u hbias
  let w (i) := t * (ν u i - κ / 2)
  have hw : (Fintype.card n : ℝ) * (8 * δ) ≤ ∑ i, w i := by
    simp only [w, δ, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ]
    linear_combination t * (hν u)
  have disc : ∑ i, (w i - δ) ≤ ∑ i, log (1 + w i) :=
    Finset.sum_le_sum fun i _ => (ha u i).2
  have bias : ∑ i, w i * y i ≤ 0 := by
    simp only [w, mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr hbias)
  obtain ⟨j, hj⟩ := Finite.exists_max x
  have hMax : (∑ i, (c + y i)) ≤ (Fintype.card n : ℝ) * (c + x j) := by
    rw [Finset.sum_add_distrib, ← hs, ← Finset.sum_add_distrib]
    simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => add_le_add_right (hj i) c)
  have h := tangential y hy hc (by linarith only [hx j]) hMax w
    ((by positivity : (0:ℝ) ≤ Fintype.card n * (8 * δ)).trans hw) bias (fun i => (ha u i).1)
  have hLow := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hxy j i)
  have hcδ : δ ≤ Fintype.card n * δ :=
    le_mul_of_one_le_left hd.le (by exact_mod_cast Fintype.card_pos)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at disc
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hLow
  linarith only [hd, hw, disc, h, hLow, hcδ]

/-! ### Bucket selection -/

private theorem pigeon {ι : Type} (f : ι → ℝ) {s : Finset ι} {b : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (h : b * Fintype.card n < s.card)
    (h0 : ∀ i, 0 ≤ f i) (hb : ∀ i, f i < b * δ) :
    ∃ e : n ↪ ι, (∀ i, e i ∈ s) ∧ ∀ i j, f (e i) ≤ f (e j) + δ := by
  let bin (i) := ⌊f i / δ⌋₊
  have hn i := div_nonneg (h0 i) hδ.le
  have hr (i) (_ : i ∈ s) : bin i ∈ Finset.range b :=
    Finset.mem_range.mpr ((Nat.floor_lt (hn i)).mpr ((div_lt_iff₀ hδ).mpr (hb i)))
  rw [← Finset.card_range b] at h
  obtain ⟨k, _, hmany⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hr h
  rw [← Fintype.card_coe] at hmany
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hmany.le
  have he i := Finset.mem_filter.mp (e i).property
  refine ⟨e.trans (.subtype _), (fun i => (he i).1), fun i j => ?_⟩
  change f (e i) ≤ f (e j) + δ
  have lo : bin (e j) * δ ≤ f (e j) := (le_div_iff₀ hδ).mp (Nat.floor_le (hn _))
  have hi : f (e i) < (bin (e i) + 1) * δ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
  rw [(he i).2.trans (he j).2.symm] at hi
  linarith only [hi, lo]

/-! ### Potential and its bounds -/

variable {p : Pace L} {k : ℕ} {α : Mono L}

private theorem part_nonneg (hk : 0 < k) (l : Lane L) :
    0 ≤ part p k α l :=
  sub_nonneg.mpr <| Real.log_le_log (threshold_pos p hk)
    (le_add_of_nonneg_right (laneMass_nonneg ..))

private theorem max_range (hL : 1 ≤ L) :
    log (2 * (m L : ℝ)^2) - log (lam L ^ 2) ≤ 5 * (L : ℝ)^2 := by
  simp only [m, Nat.cast_pow, Nat.cast_ofNat, lam, Real.log_mul (by positivity : (2:ℝ) ≠ 0)
    (show ((2:ℝ)^L)^2 ≠ 0 by positivity), Real.log_pow, Real.log_inv]
  have h2 : log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hL' : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (L : ℝ))]

private theorem part_le (hL : 1 ≤ L) (hk : 0 < k) (hα : Light p k α) (l : Lane L) :
    part p k α l ≤ 5 * (L : ℝ)^2 := by
  have := lam_pos L
  have hm : 1 ≤ (m L : ℝ) := by exact_mod_cast m_pos L
  have := p.N_pos
  have h : threshold p k ≤ (m L : ℝ)^2 * k * p.N := by
    unfold threshold
    gcongr
    exact (lam_le_one L).trans hm
  have hi : laneMass p.w α l ≤ (m L : ℝ)^2 * k * p.N :=
    le_trans (Finset.single_le_sum (f := laneMass p.w α)
      (fun _ _ => laneMass_nonneg ..) (Finset.mem_univ l)) hα
  have hi' : threshold p k + laneMass p.w α l ≤ 2 * (m L : ℝ)^2 * (k * (p.N : ℝ)) := by
    linarith only [h, hi]
  unfold part
  refine (sub_le_sub_right (Real.log_le_log
    (add_pos_of_pos_of_nonneg (threshold_pos p hk) (laneMass_nonneg ..)) hi') _).trans ?_
  rw [threshold, mul_assoc ((lam L)^2), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity : (lam L)^2 ≠ 0) (by positivity), add_sub_add_right_eq_sub]
  exact max_range hL

private theorem score_nonneg (hk : 0 < k) : 0 ≤ score p k α :=
  Finset.sum_nonneg fun _ _ => part_nonneg hk _

private theorem score_max (hL : 1 ≤ L) (hk : 0 < k) (hα : Light p k α) :
    score p k α ≤ 5 * (L : ℝ)^7 := by
  refine (Finset.sum_le_sum fun _ _ => part_le hL hk hα _).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, r, Nat.cast_pow]
  exact le_of_eq (by ring)

private theorem score_mono (hk : 0 < k) {β : Mono L} (hle : β ≤ α) :
    score p k β ≤ score p k α :=
  Finset.sum_le_sum fun _ _ => sub_le_sub_right (Real.log_le_log
    (add_pos_of_pos_of_nonneg (threshold_pos p hk) (laneMass_nonneg ..))
    (add_le_add le_rfl (laneMass_mono _ hle _))) _

variable {W : ℕ → Mono L → Prop} {ν : S → n → ℝ} {κ δ : ℝ}

private theorem score_drop (hk : 0 < k) (hdrop : Drop ν κ δ)
    {e : n ↪ Lane L} {β γ : Mono L} (hgrade : SameGrade e β γ)
    (hmem : ∀ i, threshold p k ≤ laneMass p.w β (e i))
    (hbin : ∀ i j, part p k β (e i) ≤ part p k β (e j) + δ)
    (u : S) (hbias : charge e p.w (ν u) γ ≤ κ/2 * blockMass e p.w β) :
    score p k γ + δ ≤ score p k β := by
  unfold score part
  rw [sum_eq_block_add_off e]
  conv_rhs => rw [sum_eq_block_add_off e]
  rw [add_right_comm]
  refine add_le_add ?_ (Finset.sum_le_sum fun l hl => ?_)
  · rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sub_add_eq_add_sub]
    have hm := hgrade.blockMass_eq p.w
    rw [hm] at hbias
    refine sub_le_sub_right (hdrop (fun i => laneMass p.w β (e i))
      (fun i => laneMass p.w γ (e i)) _ (threshold_pos p hk) hmem
      (fun _ => laneMass_nonneg ..) (fun i j => ?_) hm u hbias) _
    unfold part at hbin
    linarith only [hbin i j]
  · rw [hgrade.laneMass_off p.w (by simpa [Set.mem_range] using hl)]

variable [Nonempty n]

private theorem range_obstruction (hW : Walk p k ν κ W)
    (hL : 1 ≤ L) (hk : 0 < k)
    (hδ : 0 < δ) (hdrop : Drop ν κ δ)
    (b : ℕ) (hb : b * Fintype.card n ≤ L^3) (hb' : 5 * (L:ℝ)^2 < b * δ) :
    depth L * δ ≤ 5 * (L : ℝ)^7 := by
  have claim (s : ℕ) (hs : s ≤ depth L) :
      ∃ α, W s α ∧ Light p k α ∧ score p k α + s * δ ≤ 5 * (L : ℝ)^7 := by
    induction s with
    | zero =>
      obtain ⟨α, hw, ha⟩ := hW.start
      exact ⟨_, hw, ha, by simpa using score_max hL hk ha⟩
    | succ s ih =>
      obtain ⟨α, hw, ha, hsc⟩ := ih (Nat.le_of_succ_le hs)
      obtain ⟨β, hle, hm, hstep⟩ := hW.step s hs α hw ha
      have hb0 := ha.mono hle
      obtain ⟨e, he, hbin⟩ := pigeon (part p k β) hδ (lt_of_le_of_lt hb hm)
        (part_nonneg hk) (fun _ => (part_le hL hk hb0 _).trans_lt hb')
      have hmem i := (Finset.mem_filter.mp (he i)).2
      obtain ⟨i⟩ := ‹Nonempty n›
      obtain ⟨γ, u, hγ, hg, hbias⟩ :=
        hstep e ((hmem i).trans (laneMass_le_blockMass ..))
      refine ⟨_, hγ, hb0.grade hg, ?_⟩
      have h := (score_drop hk hdrop hg hmem hbin u hbias).trans (score_mono hk hle)
      push_cast
      linarith only [h, hsc]
  obtain ⟨_, _, _, h⟩ := claim _ le_rfl
  exact le_trans (le_add_of_nonneg_left (score_nonneg hk)) h

/-- Impossibility of a walk game for large L. -/
theorem obstruction [Finite S] (hκ : 0 < κ) (hν : ∀ u, κ * Fintype.card n ≤ ∑ i, ν u i) :
    ∀ᶠ L in atTop, ∀ (p : Pace L) (k : ℕ), 0 < k → ∀ W, ¬Walk p k ν κ W := by
  obtain ⟨δ, hδ, hdrop⟩ := exists_drop hκ hν
  obtain ⟨d, hd⟩ := exists_nat_gt (5 / δ)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (d * Fintype.card n)] with
    L hL hL' p k hk W hW
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have hd' := (div_lt_iff₀ hδ).mp hd
  have hl' : 5 < L * δ :=
    hd'.trans_le (mul_le_mul_of_nonneg_right (by
      exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ Fintype.card_pos) hL') hδ.le)
  have range : depth L * δ ≤ 5 * (L : ℝ)^7 := by
    refine range_obstruction hW hL hk hδ hdrop (d * L^2) ?_ ?_
    · rw [mul_right_comm, pow_succ' L 2]
      exact Nat.mul_le_mul_right _ hL'
    · push_cast
      rw [mul_right_comm (d:ℝ)]
      exact mul_lt_mul_of_pos_right hd' (by positivity)
  rw [depth, Nat.cast_pow, pow_succ' _ 7, mul_right_comm] at range
  exact (mul_lt_mul_of_pos_right hl' (by positivity : 0 < (L : ℝ)^7)).not_ge range

end Walk

end OAI.NumberTheory.Transcendence.CurvePeriods.Descent
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Descent_Signal
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inl _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inr _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signals

Detection by a nonzero monomial of a probe, or one of its
derivatives. Here are the support properties we use for this
notion (paper 6 §§i10–11, in dual form):

* Lightness of an initial signal;
* Stripping off parameter dependence (the monomial gets divided);
* If the probe vanishes to high multiplicity on a trimmed family,
  it cannot detect a monomial with concentrated loads. After translation
  from the trimmed tensor to the original, terms above that multiplicity
  involve too many copies of the expensive difference for their combined
  monomial to fit.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Descent

open Pace MvPolynomial Tensor.Dual

variable {L : ℕ}

namespace High
variable {w : Mono L →+ ℝ} {a b : ℝ} {f g : Pol L}
variable {I : Type} {s : Finset I} {F : I → Pol L}

theorem lower (h : High w f a) (hb : b ≤ a) : High w f b :=
  fun α hα => hb.trans (h α hα)

theorem bound {α : Mono L} (hα : α ∈ f.support) (h : High w f a) :
    a ≤ w α := h _ hα

theorem const (c : ℂ) : High w (C c) 0 := by
  intro α hα
  rw [eq_zero_of_mem_support_C hα, map_zero]

theorem sum (h : ∀ i ∈ s, High w (F i) a) : High w (∑ i ∈ s, F i) a := by
  intro α hα
  obtain ⟨i, hi, hm⟩ := mem_support_sum hα
  exact h i hi α hm

theorem mul (h : High w f a) (k : High w g b) :
    High w (f * g) (a + b) := by
  rintro α hα
  obtain ⟨_, h₁, _, h₂, rfl⟩ := mem_support_mul hα
  rw [map_add]
  exact add_le_add (h _ h₁) (k _ h₂)

theorem prod (h : ∀ i ∈ s, High w (F i) a) :
    High w (∏ i ∈ s, F i) (s.card * a) := by
  intro α hα
  obtain ⟨_, hm, rfl⟩ := mem_support_prod hα
  rw [map_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i hi => h i hi _ (hm i hi)

theorem mul_C (h : High w f a) (c : ℂ) : High w (f * C c) a :=
  (h.mul (const c)).lower (by simp)

variable {p : Pace L} {t : Finset (Lane L)}

theorem all (f : Pol L) : High (load p t) f 0 :=
  fun _ _ => Finset.sum_nonneg fun _ _ => laneMass_nonneg ..

theorem mul_any (h : High (load p t) f a) (g : Pol L) :
    High (load p t) (f * g) a :=
  (h.mul (all g)).lower (by simp)

theorem any_mul (g : Pol L) (h : High (load p t) f a) :
    High (load p t) (g * f) a :=
  ((all g).mul h).lower (by simp)

end High

variable {p : Pace L} {k : ℕ}

theorem light_side (p : Pace L) (k : ℕ) (α : Mono L) :
    load p (heavy p k α)ᶜ α ≤ r L * threshold p k := by
  unfold load
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine le_trans (Finset.sum_le_sum (g := fun _ => threshold p k) (fun l hl => ?_)) ?_
  · exact le_of_lt (by simpa [heavy] using hl)
  · rw [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold threshold; positivity)
    exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))

variable {I P : Type} [Fintype I] {f : (Fin k → I) → ℤ} {j : ℕ} {α : Mono L}

theorem Signal.light {T E : I → Pol L} (h : Signal f 0 T E α)
    (hlim : ∀ i, Limited p (T i)) : Light p k α := by
  suffices hi : High (-load p Finset.univ) (splitDot f 0 T E) (-((m L : ℝ)^2 * k * p.N)) from
    neg_le_neg_iff.mp (hi _ (mem_support_iff.mpr h))
  classical
  rw [splitDot_zero]
  refine High.sum fun i _ => ?_
  rw [mul_comm, ← map_intCast (C : ℂ →+* Pol L)]
  have hr := High.prod (s := Finset.univ) (fun l _ => hlim (i l))
  refine (hr.mul_C _).lower ?_
  rw [Finset.card_univ, Fintype.card_fin]
  exact le_of_eq (by ring)

variable {A E : I → Parametric L P}

theorem Signal.detach {q : P → Pol L}
    (h : Signal f j (eval q ∘ A) (eval q ∘ E) α) :
    ∃ β, β ≤ α ∧ Detect f j A E β := by
  unfold Signal at h
  rw [← map_splitDot] at h
  rw [eval_eq] at h
  obtain ⟨d, _, hd⟩ := mem_support_sum (mem_support_iff.mpr h)
  obtain ⟨β, hb, _, _, rfl⟩ := mem_support_mul hd
  exact ⟨β, le_self_add, d, mem_support_iff.mp hb⟩

theorem Detect.specialize (h : Detect f j A E α) :
    ∃ q : P → ℂ, Signal f j (eval (C ∘ q) ∘ A) (eval (C ∘ q) ∘ E) α := by
  obtain ⟨d, h⟩ := h
  obtain ⟨q, _, hq⟩ := exists_root_norm_ge_coeff (splitDot f j A E) d (lcoeff ℂ α)
  use q
  unfold Signal
  rw [← map_splitDot]
  exact norm_pos_iff.mp ((norm_pos_iff.mpr h).trans_le hq)

variable {θ : ℝ} {B T G : I → Pol L}

private theorem vanish_poly (h : ∀ x : Vars L → ℂ, ∀ y, PairVanishes f θ (eval x ∘ B) y)
    (Y : I → Polynomial (Pol L)) :
    PairVanishes f θ (Polynomial.C ∘ B) Y := by
  intro s hs
  apply Polynomial.funext
  intro z
  change Polynomial.evalRingHom z _ = Polynomial.evalRingHom z _
  rw [map_zero, map_splitDot, show Polynomial.evalRingHom z ∘ (Polynomial.C ∘ B) = B
    by funext; simp]
  exact PairVanishes.of_grid (fun _ => Set.univ) (fun _ => Set.infinite_univ) (fun x _ => h x _) s hs

/-- Translation from B (of high multiplicity) to T (may detect the signal).
The mass of the signal must cover more than θk-j discarded copies. -/
theorem Signal.cost {t : Finset (Lane L)} (hsig : Signal f j T G α)
    (h : ∀ x : Vars L → ℂ, ∀ y, PairVanishes f θ (eval x ∘ B) y)
    (hd : ∀ i, Discard p t (T i - B i)) :
    (θ * k - j) * (lam L * p.N) < load p tᶜ α := by
  classical
  let D := T - B
  unfold Signal at hsig
  rw [show T = B + D by dsimp [D]; abel, splitDot_translate] at hsig
  obtain ⟨s, _, hs⟩ := mem_support_sum (mem_support_iff.mpr hsig)
  have hrate : θ * k < s := by
    by_contra! hle
    rw [vanish_poly h _ s hle] at hs
    simp at hs
  have := lam_pos L
  have := p.N_pos
  rw [coeff_splitDot] at hs
  refine (mul_lt_mul_of_pos_right (sub_lt_sub_right hrate (j:ℝ))
    (by positivity : 0 < lam L * p.N)).trans_le ?_
  refine High.bound hs ?_
  refine High.sum fun i _ => High.any_mul _ (High.sum fun u hu =>
    High.mul_any (High.sum fun v hv => High.any_mul _ ?_) _)
  obtain ⟨_, hcu⟩ := Finset.mem_powersetCard.mp hu
  obtain ⟨hvu, hcv⟩ := Finset.mem_powersetCard.mp hv
  have hprod := High.prod (F := fun l => D (i l)) (s := u \ v)
    (fun l _ => hd (i l))
  rwa [Finset.card_sdiff_of_subset hvu, Nat.cast_sub (Finset.card_le_card hvu),
    hcu, hcv] at hprod

theorem Within.start : Within L k 0 0 := by simp [Within]

theorem Within.succ {s j' : ℕ} (h : Within L k s j)
    (h' : (j' : ℝ) ≤ j + k / (m L : ℝ)) : Within L k (s+1) j' := by
  rw [Within, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact h'.trans (add_le_add h le_rfl)

open Filter Topology in
theorem slack (hθ : 0 < θ) : ∀ᶠ L in atTop, Slack L θ := by
  unfold Slack depth r
  push_cast
  exact ((pow_little_m 8).tendsto_div_nhds_zero.add (lam_poly 5)).eventually
    (ge_mem_nhds (by simpa using hθ))

theorem Signal.no_trim (hsig : Signal f j T G α)
    (hslack : Slack L θ) {s : ℕ} (hs : s ≤ depth L) (hj : Within L k s j)
    (h : ∀ x : Vars L → ℂ, ∀ y, PairVanishes f θ (eval x ∘ B) y)
    (hd : ∀ i, Discard p (heavy p k α) (T i - B i)) : False := by
  apply (hsig.cost h hd).not_ge
  refine (light_side p k α).trans ?_
  have hrate : lam L * r L * k ≤ θ * k - j := by
    rw [le_sub_iff_add_le, add_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hslack (Nat.cast_nonneg k))
    rw [add_mul]
    refine add_le_add (le_trans hj ?_) le_rfl
    rw [mul_div_left_comm, mul_comm (k:ℝ)]
    gcongr
  have := lam_pos L
  exact le_of_eq_of_le (by unfold threshold; ring) (mul_le_mul_of_nonneg_right hrate (by positivity))

end OAI.NumberTheory.Transcendence.CurvePeriods.Descent
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Layout
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Layouts for finite tensors

Our tensors are arrays `X → K` where `X` is typically built from products,
dependent function types, etc. The layout describes how to interpret `X` as
a product over sites, while retaining convenient indices.

For example the same matrix `T : A × B → K` can live at sites `s,t` with
layout `(Layout.atom s A).prod (Layout.atom t B)`, including when the
sites coincide. `L.rel s x y` says `x,y` agree at site `s`; these tests are
usually easy by simp. Thus we can move, regroup, tensor, etc., without
depending on heterogeneous equalities.

For nonempty `X` the conditions mean `X` is exactly a product over sites:
the map into the product of the site quotients is bijective. We permit empty
tensor formats even on the empty site set (where this description need not
hold). We permit infinite site sets; a finite tensor format then has finite
layout support.

This file gives the definitions including restrictions and some basic API.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z I K : Type}

/-! ## Tensor products -/

theorem tpow_apply [CommMonoid K] (T : X → K) (n : ℕ) (x : Fin n → X) :
    tpow T n x = ∏ i, T (x i) := rfl

/-! ## Shared labels -/

open Classical

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Robust_Spec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.At.lift_coord _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.coord_eq_iff _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.legEquivOn_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.legEquiv_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_atom _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_id _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_pi _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_prod _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Robust label-price obstruction

Shared tensor input for arithmetic transfer in the six papers.
This interface is a qualitative (asymptotic) version of the
modular-approximation bound for shared labels (Theorem 6.4 of
the robust Euclidean paper), for the labels we need (wires and
triples), with an ℓ¹ hypothesis.

`TP` is our upper-bound predicate. We prove directly that
asymptotic discounts as below are impossible, without having to
choose one universal price function.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor

namespace IsTarget

variable {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}

theorem finite (h : IsTarget L Y w) : Finite X := by
  induction h with
  | wire => infer_instance
  | triple => infer_instance
  | prod => infer_instance
  | pi => infer_instance
  | reindex _ e => exact Finite.of_equiv _ e.symm

theorem zero_or_one (h : IsTarget L Y w) (x : X) : Y x = 0 ∨ Y x = 1 := by
  induction h with
  | wire => unfold Tensor.wire; split <;> simp
  | triple => unfold Tensor.triple; split <;> simp
  | prod _ _ iT iU =>
    rw [tmul_apply]
    rcases iT x.1 with e | e
    · exact .inl (by rw [e, zero_mul])
    rw [e, one_mul]
    exact iU _
  | @pi I _ A _ T _ _ ih =>
    rw [tpi_apply]
    by_cases he : ∃ i, T i (x i) = 0
    · obtain ⟨i, hi⟩ := he
      exact .inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    · exact .inr (Finset.prod_eq_one fun i _ =>
        (ih i (x i)).resolve_left fun hi => he ⟨i, hi⟩)
  | reindex _ e _ hU ih => rw [hU]; exact ih (e _)

theorem exists_one (h : IsTarget L Y w) : ∃ x, Y x = 1 := by
  induction h with
  | wire _ _ A =>
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨(a, a), by simp [Tensor.wire]⟩
  | triple _ _ _ A =>
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact ⟨(a, a, a), by simp [Tensor.triple]⟩
  | prod _ _ iT iU =>
    obtain ⟨x, hx⟩ := iT
    obtain ⟨y, hy⟩ := iU
    exact ⟨(x, y), by simp [hx, hy]⟩
  | pi _ ih =>
    obtain ⟨x, hx⟩ := Classical.axiomOfChoice ih
    exact ⟨x, by simp [hx]⟩
  | reindex _ e _ hU ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨e.symm x, by rw [hU, e.apply_symm_apply, hx]⟩

theorem nonempty (h : IsTarget L Y w) : Nonempty X := by
  obtain ⟨x, _⟩ := h.exists_one
  exact ⟨x⟩

theorem ne_zero (h : IsTarget L Y w) : Y ≠ 0 := by
  rintro rfl
  obtain ⟨_, h⟩ := h.exists_one
  exact zero_ne_one h

end IsTarget

end OAI.NumberTheory.Transcendence.Tensor
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Seed_ShapePrice
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.At.lift_coord _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.coord_eq_iff _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.legEquivOn_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.legEquiv_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_atom _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_id _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_pi _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_prod _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_map
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The four sites and pricing language in P6

We use a bent triangle as in §i7. Here we take BC and WB a little
longer; this helps an optional move involving a catalyst, to get a
particularly simple equality-label target whose price is the full
gathering cost.

Also in this file: degeneration (ordinary closure of restrictions),
and size & price conditions used in the seed proofs.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Shape

open OAI.NumberTheory.Transcendence.Tensor (bits Plane Layout TP IsTarget)

/-! ## The four sites -/

theorem angleBudget_nonneg (L : ℕ) : 0 ≤ angleBudget L := by
  unfold angleBudget Pace.bend
  positivity

theorem angleBudget_le (L : ℕ) : angleBudget L ≤ 1 :=
  min_le_right ..

private theorem dist_sq_point (x y x' y' : ℝ) :
    dist (point x y) (point x' y') ^ 2 = (x - x') ^ 2 + (y - y') ^ 2 := by
  rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_two]
  simp [point, Real.dist_eq]

theorem dist_WB : dist siteW siteB = 20 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num)).mp
  rw [siteW, siteB, dist_sq_point]
  norm_num

theorem dist_BC : dist siteB siteC = 20 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num)).mp
  rw [siteB, siteC, dist_sq_point]
  norm_num

theorem dist_WC : dist siteW siteC = 40 := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num)).mp
  rw [siteW, siteC, dist_sq_point]
  norm_num

section
variable (L : ℕ)

private theorem aX_sq : 0 ≤ 1 - aX L ^ 2 := by
  have lo : -1 ≤ aX L := by
    unfold aX
    nlinarith [angleBudget_nonneg L, angleBudget_le L]
  have hi : aX L ≤ 1 := by
    unfold aX
    nlinarith [angleBudget_nonneg L, angleBudget_le L]
  nlinarith

private theorem dist_sq_A (x : ℝ) :
    dist (siteA L) (point x 0) ^ 2 = x^2 - 2*x*aX L + 1 := by
  rw [siteA, dist_sq_point, sub_zero, Real.sq_sqrt (aX_sq L)]
  ring

theorem dist_AB : dist (siteA L) siteB = 1 := by
  apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
  rw [siteB, dist_sq_A]
  ring

theorem dist_AC : dist (siteA L) siteC = 21 - angleBudget L := by
  apply (sq_eq_sq₀ dist_nonneg (by linarith [angleBudget_le L])).mp
  rw [siteC, dist_sq_A, aX]
  ring

theorem dist_WA_le : dist siteW (siteA L) ≤ 19 + 1.11 * Pace.bend L := by
  have hg := angleBudget_nonneg L
  calc dist siteW (siteA L)
    _ ≤ 19 + 1.11 * angleBudget L := by
      apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
      rw [dist_comm, siteW, dist_sq_A, aX]
      linarith [sq_nonneg (angleBudget L)]
    _ ≤ _ := by
      have gle : angleBudget L ≤ Pace.bend L := min_le_left ..
      linarith
end

/-! ## Degeneration -/

variable {X Y Z X' Y' : Shape} {I : Type}

variable {T : X.Idx → ℂ} {U : Y.Idx → ℂ} {V : Z.Idx → ℂ}

theorem Res.deg (h : Res T U) : Deg T U :=
  subset_closure h

theorem deg_refl (T : X.Idx → ℂ) : Deg T T :=
  (res_refl T).deg

theorem continuous_act (p : X.Local Y ℂ) : Continuous (act p) := by
  unfold act
  fun_prop

theorem Deg.trans (h : Deg T U) (k : Deg U V) : Deg T V := by
  refine closure_minimal ?_ isClosed_closure k
  rintro _ ⟨q, rfl⟩
  exact map_mem_closure (continuous_act q) h (fun _ h' => Res.trans h' ⟨q, rfl⟩)

theorem Deg.prod {T' : X'.Idx → ℂ} {U' : Y'.Idx → ℂ}
    (h : Deg T T') (k : Deg U U') : Deg (tmul T U) (tmul T' U') := by
  have mem : (T', U') ∈ closure ({A | Res T A} ×ˢ {B | Res U B}) := by
    rw [closure_prod_eq]
    exact ⟨h, k⟩
  refine map_mem_closure (f := fun x => tmul x.1 x.2) ?_ mem ?_
  · unfold tmul
    fun_prop
  · intro p hp
    exact Res.prod (T' := p.1) (U' := p.2) hp.1 hp.2

variable [Fintype I] [DecidableEq I] {D D' : I → Shape}

/-! ## Price and resource conditions -/

/-! ## Layout basics -/

theorem layout_rel (L : ℕ) (X : Shape) (s : Plane) (x y : X.Idx) :
    (layout L X).rel s x y ↔
      (s = siteW → x.1 = y.1) ∧
      (s = siteA L → x.2.1 = y.2.1) ∧
      (s = siteB → x.2.2.1 = y.2.2.1) ∧
      (s = siteC → x.2.2.2 = y.2.2.2) :=
  Iff.rfl

theorem supp_layout (L : ℕ) (X : Shape) :
    (layout L X).supp ⊆ {siteW, siteA L, siteB, siteC} := by
  rintro s ⟨x, y, h⟩
  by_contra hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
  exact h (by simp [layout_rel, hn.1, hn.2.1, hn.2.2.1, hn.2.2.2])

theorem layout_split (L : ℕ) (X Y : Shape) (s : Plane) (x y : (X.prod Y).Idx) :
    (layout L (X.prod Y)).rel s x y ↔
      ((layout L X).prod (layout L Y)).rel s (split X Y x) (split X Y y) := by
  simp only [Layout.rel_prod, layout_rel, split, Equiv.coe_fn_mk]
  simp only [Prod.ext_iff, forall_and]
  apply iff_of_eq
  ac_rfl

theorem layout_splitPi (L : ℕ) (D : I → Shape) (s : Plane) (x y : (pi D).Idx) :
    (layout L (pi D)).rel s x y ↔
      (Layout.pi fun i => layout L (D i)).rel s (splitPi D x) (splitPi D y) := by
  simp only [Layout.rel_pi, layout_rel, splitPi, Equiv.coe_fn_mk, forall_and]
  simp only [funext_iff]
  exact and_congr forall_comm (and_congr forall_comm (and_congr forall_comm forall_comm))

/-! ## Four-wire mesh -/

end OAI.NumberTheory.Transcendence.CurvePeriods.Shape
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Layout_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Layout operations, locality and product decomposition -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' S'' X Y Z I K : Type}
variable {A : I → Type}
variable (L : Layout S X) (M : Layout S Y) (N : Layout S Z) (D : ∀ i, Layout S (A i))

/-! ## Supports -/

theorem supp_prod : (L.prod M).supp ⊆ L.supp ∪ M.supp := by
  rintro s ⟨x,y,h⟩
  by_cases h1 : L.rel s x.1 y.1
  · exact Or.inr ⟨x.2, y.2, fun h2 => h ⟨h1,h2⟩⟩
  · exact Or.inl ⟨x.1, y.1, h1⟩

theorem supp_pi : (pi D).supp ⊆ ⋃ i, (D i).supp := by
  rintro s ⟨x,y,h⟩
  rw [rel_pi] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  exact Set.mem_iUnion.mpr ⟨i, x i, y i, hi⟩

theorem supp_pow (n : ℕ) : (L.pow n).supp ⊆ L.supp :=
  (supp_pi _).trans (Set.iUnion_subset fun _ => Set.Subset.rfl)

/-! ## Map identities -/

/-! ## Local maps -/

theorem local_eval (i : I) : (pi D).Local (D i) (fun x => x i) := fun _ _ _ h => h i

theorem local_atom_iff (s : S) (f : X → Y) : L.Local (atom s Y) f ↔ L.At s f := by
  constructor
  · exact fun h x y e => h s e rfl
  · rintro h _ _ _ e rfl
    exact h _ _ e

section
variable {L M N D}

theorem At.local_atom {s : S} {f : X → Y} (h : L.At s f) : L.Local (atom s Y) f :=
  (L.local_atom_iff s f).mpr h

end

/-! ## Decomposition into site indices -/

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Layout_Restrictions
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restrictions

Pure tensors are closed under local pullback, pointwise multiplication, and
contraction (summing out variables of a product layout). These give a
calculus of restrictions on finite formats.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' X Y Z X' Y' I K K' : Type}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
variable {T T' : X → K} {U : Y → K} {V : Z → K}

variable [CommSemiring K]

/-! ## Restriction calculus -/

theorem res_refl [Finite X] (L : Layout S X) (T : X → K) :
    L.Res T L T := res_pull T L.local_id

theorem res_contract [Finite X] [Fintype Y] (L : Layout S X) (M : Layout S Y)
    (T : X × Y → K) :
    (L.prod M).Res T L (fun x => ∑ y, T (x,y)) := by
  simpa using res_pull_contract T (L.prod M).local_id ((L.prod M).pure_const (1 : K))

theorem Res.tmul [Finite X] [Finite X']
    {L' : Layout S X'} {M' : Layout S Y'} {T' : X' → K} {U' : Y' → K}
    (h : L.Res T M U) (h' : L'.Res T' M' U') :
    (L.prod L').Res (tmul T T') (M.prod M') (tmul U U') := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite X'
  rw [res_iff] at h h' ⊢
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,e'⟩ := h'
  let D := (L.prod L').prod (M.prod M')
  let a (p : (X × X') × (Y × Y')) := (p.1.1, p.2.1)
  let b (p : (X × X') × (Y × Y')) := (p.1.2, p.2.2)
  have ha : D.Local (L.prod M) a := fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  have hb : D.Local (L'.prod M') b := fun _ _ _ h => ⟨h.1.2,h.2.2⟩
  refine ⟨_, (hf.pull ha).mul (hg.pull hb), ?_⟩
  intro y
  rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, tmul_apply, a, b]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..

/-! ## Multiplexing restrictions -/

/-- Eliminating a shared label. -/
theorem sum_shared_mul [Nonempty I] [Fintype X] [Fintype (I → X)]
    (g : (I → X) → K) :
    ∑ x, Tensor.shared I X K x * g x = ∑ a, g (fun _ => a) := by
  classical
  let i := Classical.arbitrary I
  let f (a : X) (_ : I) := a
  have h (x : I → X) :
      Tensor.shared I X K x * g x = ∑ a, if x = f a then g x else 0 := by
    rw [Finset.sum_eq_single (x i)]
    · have hx : (∀ i j, x i = x j) ↔ x = f (x i) :=
        ⟨fun e => funext (fun _ => e _ _),
          fun e i j => (congrFun e i).trans (congrFun e j).symm⟩
      simp [Tensor.shared, hx]
    · intro b _ hb
      exact ite_eq_right (fun e => hb (congrFun e i).symm)
    · simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [f]

/--
If every `U i` is a restriction of the same resource `T`, we can restrict
`T` tensored with a shared control index to the sum.
The control is only needed on the supports of the two layouts.
-/
theorem res_sum_shared [Finite X] [Fintype I] {U : I → Y → K} (s : Finset S)
    (hL : L.supp ⊆ s) (hM : M.supp ⊆ s) (h : ∀ i, L.Res T M (U i)) :
    (L.prod (shared (fun a : s => (a:S)) I)).Res (tmul T (Tensor.shared s I K)) M
      (fun y => ∑ i, U i y) := by
  classical
  let := Fintype.ofFinite X
  simp only [res_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  have hs : (L.prod M).supp ⊆ s :=
    (L.supp_prod M).trans (Set.union_subset hL hM)
  rcases s.eq_empty_or_nonempty with rfl | hne
  · -- The kernels are scalar.
    have hc (i : I) : ∃ c : K, ∀ p, f i p = c := by
      obtain ⟨c,g,_,e⟩ := (hf i).1.factor ∅ hs
      exact ⟨c, by simpa using e⟩
    obtain ⟨c,hc⟩ := Classical.axiomOfChoice hc
    refine ⟨_, pure_const _ (∑ i, c i), ?_⟩
    intro y
    simp [Fintype.sum_prod_type, fun i => (hf i).2, hc, Tensor.shared, Finset.mul_sum]
    rw [Finset.sum_comm]
  · have : Nonempty (↥s) := hne.to_subtype
    obtain ⟨g,hg⟩ := Classical.axiomOfChoice fun i => (hf i).1.factor_nonempty s hne hs
    let k (a : s) (p : (X × (s → I)) × Y) := g (p.1.2 a) a (p.1.1,p.2)
    refine ⟨fun p => ∏ a, k a p, pure_prod (fun a _ => At.pure (s := a.val) ?_), ?_⟩
    · intro p q e
      dsimp only [k]
      rw [e.1.2 a rfl]
      exact (hg _).1 _ _ _ ⟨e.1.1,e.2⟩
    · intro y
      simp only [Fintype.sum_prod_type, tmul_apply, fun i => (hf i).2,
        mul_assoc, ← Finset.mul_sum, sum_shared_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hg i).2, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Price_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic tensor price calculus

No obstruction assumptions are required. Even the distances can be
arbitrary for many of the upper bounds (we then use just `[Dist S]`).

For network upper bounds one useful pattern is:

* enlarge the layout with pairs of wire indices as needed
  (`.prod (Layout.wire a b X)`, etc.);
* establish TP there using local factors (`Layout.At.tp`), local reindexing
  (`TP.pull`) and multiplication (`TP.mul`);
* contract, paying for the wires (`TP.trace`, `TP.send`);
* or sum out variables for free (`TP.contract`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z : Type}

/-! ## Size -/

theorem bits_congr (e : X ≃ Y) : bits X = bits Y := by
  rw [bits,bits,Nat.card_congr e]

theorem card_le_rpow_bits (X : Type) [Fintype X] :
    (Fintype.card X : ℝ) ≤ (2 : ℝ)^(bits X) := by
  rcases isEmpty_or_nonempty X with h|h
  · rw [Fintype.card_eq_zero, Nat.cast_zero]
    positivity
  rw [rpow_bits]

theorem bits_subsingleton (X : Type) [Subsingleton X] : bits X = 0 := by
  rcases isEmpty_or_nonempty X with h|h
  · simp [bits,Nat.card_of_isEmpty]
  simp [bits,Nat.card_unique]

theorem bits_prod (X Y : Type) [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] :
    bits (X × Y) = bits X + bits Y := by
  rw [bits,Nat.card_prod,Nat.cast_mul,Real.logb_mul
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl

theorem bits_pi {I : Type} [Fintype I] (X : I → Type)
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :
    bits (∀ i, X i) = ∑ i, bits (X i) := by
  rw [bits,Nat.card_pi,Nat.cast_prod,Real.logb_prod _ _
    (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  rfl

/-! ## Wires -/

namespace Wires

theorem cost_append [Dist S] (V W : Wires S) :
    (V.append W).cost = V.cost + W.cost := by
  exact Fintype.sum_sum_type (fun i : V.E ⊕ W.E =>
    dist ((V.append W).src i) ((V.append W).dst i) * bits ((V.append W).alphabet i))

theorem tensor_join (V W : Wires S) (p : V.Index × W.Index) (K : Type) [CommSemiring K] :
    (V.append W).tensor K (V.join W p) = tmul (V.tensor K) (W.tensor K) p := by
  exact Fintype.prod_sum_type (fun i : V.E ⊕ W.E =>
    wire ((V.append W).alphabet i) K (V.join W p i))

theorem local_join (V W : Wires S) :
    (V.layout.prod W.layout).Local (V.append W).layout (V.join W) := by
  intro s x y h i
  cases i with
  | inl i => exact h.1 i
  | inr i => exact h.2 i

end Wires

variable [Dist S] {L : Layout S X} {M : Layout S Y}
variable {T T' : X → ℂ} {U : Y → ℂ} {p q r d : ℝ}

/-! ## Exact supply -/

theorem Wires.supply (W : Wires S) : Supply W.layout (W.tensor ℂ) W.cost :=
  ⟨W, le_rfl, W.layout.res_refl _⟩

theorem Supply.mono (h : Supply L T p) (hp : p ≤ q) : Supply L T q := by
  obtain ⟨W,hw,e⟩ := h
  exact ⟨W,hw.trans hp,e⟩

theorem Supply.pull [Finite X] (h : Supply L T p)
    {f : Y → X} (hf : M.Local L f) : Supply M (fun y => T (f y)) p :=
  h.res (Layout.res_pull T hf)

theorem Supply.tmul (h : Supply L T p) (k : Supply M U q) :
    Supply (L.prod M) (tmul T U) (p + q) := by
  obtain ⟨V,hv,e⟩ := h
  obtain ⟨W,hw,e'⟩ := k
  have z := (V.append W).supply.pull (V.local_join W)
  rw [funext (fun p => V.tensor_join W p ℂ), Wires.cost_append] at z
  exact (z.res (e.tmul e')).mono (add_le_add hv hw)

theorem Layout.Pure.supply (h : L.Pure T) : Supply L T 0 := by
  let W := Wires.empty S
  let a : W.Index := fun i => Empty.elim i
  have hc : W.cost = 0 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.cost]
  have he : W.tensor ℂ a = 1 := by
    have : IsEmpty W.E := show IsEmpty Empty from inferInstance
    simp [Wires.tensor, tpi]
  have z := W.supply.res
    (Layout.res_pull_mul _ (L.local_const W.layout a) h)
  simpa only [hc,he,one_mul] using z

theorem supply_wire (s t : S) (X : Type) [Finite X] :
    Supply (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) := by
  rcases isEmpty_or_nonempty X with he | hn
  · rw [bits_subsingleton, mul_zero]
    have e : wire X ℂ = fun _ => 1 := funext fun p => isEmptyElim p.1
    rw [e]
    exact (Layout.pure_const ..).supply
  let W := Wires.single s t X
  let a (p : X × X) : W.Index := fun _ => p
  have ha : (Layout.wire s t X).Local W.layout a := fun _ _ _ h _ => h
  have hc : W.cost = dist s t * bits X := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    simp only [Wires.cost]
    change (∑ _ : W.E, dist s t * bits X) = _
    rw [Finset.sum_const, Finset.card_univ, hcard, one_nsmul]
  have he (p) : W.tensor ℂ (a p) = wire X ℂ p := by
    have hcard : @Fintype.card W.E W.finE = 1 :=
      @Fintype.card_unique W.E (show Unique Unit from inferInstance) W.finE
    change (∏ _ : W.E, wire X ℂ p) = _
    rw [Finset.prod_const, Finset.card_univ, hcard, pow_one]
  simpa only [hc,he] using W.supply.pull ha

theorem Supply.mul [Finite X] (h : Supply L T p) (k : Supply L T' q) :
    Supply L (fun x => T x * T' x) (p + q) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)

theorem supply_prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, Supply L (T i) (p i)) :
    Supply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem supply_tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, Supply (L i) (T i) (p i)) :
    Supply (Layout.pi L) (tpi T) (∑ i, p i) :=
  supply_prod (fun i _ => (h i).pull (Layout.local_eval L i))

theorem Supply.tpow [Finite X] (h : Supply L T p) (n : ℕ) :
    Supply (L.pow n) (tpow T n) (n * p) := by
  simpa using supply_tpi (fun _ : Fin n => h)

/-! ## Short sums -/

theorem Supply.short (h : Supply L T p) : ShortSupply L T p 0 :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

namespace ShortSupply

theorem zero (L : Layout S X) (p r : ℝ) : ShortSupply L 0 p r :=
  ⟨Empty, inferInstance, Empty.elim,
    by simp only [Fintype.card_empty, Nat.cast_zero] <;> positivity, fun i => i.elim, by simp⟩

theorem mono (h : ShortSupply L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    ShortSupply L T q d := by
  obtain ⟨I,inst,W,hc,hw,e⟩ := h
  exact ⟨I,inst,W,hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr),
    fun i => (hw i).mono hp,e⟩

theorem pull [Finite X] (h : ShortSupply L T p r)
    {f : Y → X} (hf : M.Local L f) : ShortSupply M (fun y => T (f y)) p r :=
  h.res (Layout.res_pull T hf)

theorem tmul (h : ShortSupply L T p r) (k : ShortSupply M U q d) :
    ShortSupply (L.prod M) (tmul T U) (p + q) (r + d) := by
  obtain ⟨I,inst,V,hI,hv,rfl⟩ := h
  obtain ⟨J,inst',W,hJ,hw,rfl⟩ := k
  refine ⟨I × J, inferInstance, fun a => Tensor.tmul (V a.1) (W a.2), ?_,
    fun a => (hv a.1).tmul (hw a.2), ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul hI hJ (by positivity) (by positivity)
  · funext a
    simp only [Fintype.sum_prod_type, tmul_apply, Finset.sum_apply]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]

theorem mul [Finite X] (h : ShortSupply L T p r) (k : ShortSupply L T' q d) :
    ShortSupply L (fun x => T x * T' x) (p + q) (r + d) :=
  (h.tmul k).pull (L.local_id.prod L.local_id)

end ShortSupply

/-! ## Tensor price upper bounds -/

theorem Supply.tp [Finite X] (h : Supply L T p) : TP L T p :=
  fun ε hε => Filter.Eventually.of_forall fun n =>
    (h.tpow n).short.mono (by linarith only [mul_nonneg hε.le (Nat.cast_nonneg n)])
      (mul_nonneg hε.le (Nat.cast_nonneg n))

theorem Layout.Pure.tp [Finite X] (h : L.Pure T) : TP L T 0 := h.supply.tp

theorem Layout.At.tp [Finite X] {s : S} (h : L.At s T) : TP L T 0 := h.pure.tp

theorem tp_wire (s t : S) (X : Type) [Finite X] :
    TP (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) :=
  (supply_wire ..).tp

namespace TP

theorem mono (h : TP L T p) (hp : p ≤ q) : TP L T q := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.mono (by gcongr) le_rfl

theorem congr (h : TP L T p) (e : ∀ x, T x = T' x) : TP L T' p := funext e ▸ h

theorem of_forall_lt (h : ∀ q, p < q → TP L T q) : TP L T p := by
  intro ε hε
  filter_upwards [h (p + ε/2) (by linarith) _ (half_pos hε)] with n hn
  exact hn.mono (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n))

theorem zero (L : Layout S X) (p : ℝ) : TP L 0 p := by
  intro ε _
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have e : _root_.OAI.NumberTheory.Transcendence.Tensor.tpow (0 : X → ℂ) n = 0 := by funext x; simp [hn.ne']
  rw [e]
  exact ShortSupply.zero ..

theorem const (L : Layout S X) [Finite X] (c : ℂ) : TP L (fun _ => c) 0 :=
  (L.pure_const c).tp

theorem mul [Finite X] (h : TP L T p) (k : TP L T' q) :
    TP L (fun x => T x * T' x) (p + q) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with n hn kn
  have e : _root_.OAI.NumberTheory.Transcendence.Tensor.tpow (fun x => T x * T' x) n = fun x => _root_.OAI.NumberTheory.Transcendence.Tensor.tpow T n x * _root_.OAI.NumberTheory.Transcendence.Tensor.tpow T' n x := by
    funext x; simp [Finset.prod_mul_distrib]
  rw [e]
  exact (hn.mul kn).mono (le_of_eq (by ring)) (le_of_eq (by ring))

theorem tmul [Finite X] [Finite Y] (h : TP L T p) (k : TP M U q) :
    TP (L.prod M) (tmul T U) (p + q) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))

theorem smul [Finite X] (h : TP L T p) (c : ℂ) : TP L (c • T) p :=
  ((const L c).mul h).mono (zero_add p).le

theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, TP L (T i) (p i)) :
    TP L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const L 1
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem tpi {I : Type} [Fintype I] {X : I → Type} [∀ i, Finite (X i)]
    {L : ∀ i, Layout S (X i)} {T : ∀ i, X i → ℂ} {p : I → ℝ}
    (h : ∀ i, TP (L i) (T i) (p i)) :
    TP (Layout.pi L) (tpi T) (∑ i, p i) :=
  prod (fun i _ => (h i).pull (Layout.local_eval L i))

theorem tpow [Finite X] (h : TP L T p) (n : ℕ) :
    TP (L.pow n) (tpow T n) (n * p) := by
  simpa using tpi (fun _ : Fin n => h)

/-- Sum out a whole index, at no extra cost. -/
theorem contract [Finite X] [Fintype Y] {V : X × Y → ℂ} (h : TP (L.prod M) V p) :
    TP L (fun x => ∑ y, V (x,y)) p :=
  h.res (L.res_contract M V)

/-- Contract a wire. -/
theorem trace [Finite X] [Fintype Y] {s t : S} {V : X × Y × Y → ℂ}
    (h : TP (L.prod (Layout.wire s t Y)) V p) :
    TP L (fun x => ∑ y, V (x,y,y)) (p + dist s t * bits Y) := by
  refine (h.mul ((tp_wire s t Y).pull (L.local_snd _))).contract.congr (fun x => ?_)
  classical
  simp [wire,Fintype.sum_prod_type]

end TP

namespace Width

variable {A B : Set S}

theorem mono (h : Width A p) (hp : p ≤ q) : Width A q where
  nonneg := h.nonneg.trans hp
  tp f hf X := (h.tp f hf X).mono (mul_le_mul_of_nonneg_right hp (bits_nonneg X))

theorem subset (h : Width A p) (hB : B ⊆ A) : Width B p where
  nonneg := h.nonneg
  tp f hf X := h.tp f (fun i => hB (hf i)) X

end Width

/-- If all summands are restrictions of a common resource, add them by
sharing a control index. -/
theorem TP.sum_res [Finite X] [Finite Y] (h : TP L T p)
    {I : Type} [Fintype I] {U : I → Y → ℂ} {w : ℝ}
    (hw : Width (L.supp ∪ M.supp) w)
    (hr : ∀ i, L.Res T M (U i)) :
    TP M (fun y => ∑ i, U i y) (p + w * bits I) := by
  let s := (L.finite_supp.union M.finite_supp).toFinset
  have he : (s : Set S) = L.supp ∪ M.supp := by simp [s]
  have hw' := hw.tp (fun i : s => (i:S))
    (by rw [← he]; exact fun i => i.property) I
  exact (h.tmul hw').res
    (Layout.res_sum_shared s
      (by rw [he]; exact Set.subset_union_left)
      (by rw [he]; exact Set.subset_union_right) hr)

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_PowerSpan
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Powers of tensors in an affine Zariski closure

A linear functional of the coefficients of an `n`th tensor power is a
polynomial in the original coefficients. The powers of points of a Zariski
closure therefore lie in the span of the powers of the original points.

Port of `OAI/LinearAlgebra/SpectralBooks/PowerSpan.lean` (November
release of OpenAI; Apache License 2.0; see LICENSE). Changed for this
library including module mode, names and use of `Tensor.tpow`.
-/

section
namespace OAI.NumberTheory.Transcendence

section
variable {K : Type*} [Field K]

/-- Every linear subspace of a finite-dimensional coordinate space is affine
Zariski closed. -/
theorem zcl_submodule {κ : Type*} [Fintype κ] (U : Submodule K (κ → K)) :
    zcl (U : Set (κ → K)) = U := by
  classical
  apply Set.Subset.antisymm _ (subset_zcl _)
  intro x hx
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U x).mp
  intro f hf
  let e (i : κ) : κ → K := fun j ↦ if i = j then 1 else 0
  let p : MvPolynomial κ K := ∑ i, MvPolynomial.C (f (e i)) * MvPolynomial.X i
  have hp (y : κ → K) : MvPolynomial.eval y p = f y := by
    have hy : ∑ i, y i • e i = y := by
      ext j
      simp [e, Finset.sum_apply, Pi.smul_apply, mul_ite]
    simpa [p, mul_comm] using congrArg f hy
  rw [← hp x]
  apply hx p
  intro y hy
  rw [hp]
  exact (Submodule.mem_dualAnnihilator f).mp hf y hy

end

namespace Tensor

variable {ι K : Type} [Field K]

/-- Membership in the affine Zariski closure preserves linear-span constraints
on the coordinates of each tensor power. -/
theorem tpow_mem_span_of_zcl [Fintype ι] {S : Set (ι → K)}
    {x : ι → K} (hx : x ∈ zcl S) (n : ℕ) :
    tpow x n ∈ Submodule.span K ((fun y => tpow y n) '' S) := by
  classical
  let f (w : Fin n → ι) : MvPolynomial ι K := ∏ j, MvPolynomial.X (w j)
  let U := Submodule.span K ((fun y => tpow y n) '' S)
  have heval (y : ι → K) (w : Fin n → ι) : MvPolynomial.eval y (f w) = tpow y n w := by
    simp [f, tpow]
  have hm : Set.MapsTo (fun y w ↦ MvPolynomial.eval y (f w)) S (U : Set _) := by
    intro y hy
    simp only [heval]
    exact Submodule.subset_span ⟨y, hy, rfl⟩
  have hh := mapsTo_zcl_of_polynomial f hm hx
  simp only [zcl_submodule, heval] at hh
  exact hh

end Tensor
end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Price_Power
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Taking roots of price upper bounds

If a block (tensor power) is a sum of terms with price bounds, the
`ShortSupply` witnesses for those terms combine over repetitions of the
block. In the log-cardinality rate we need only pay an additional
`bits`(index set) per block. In particular we have a price upper bound
if blocks give arbitrarily good rates with o(block length) additional
bits.

The bookkeeping uses `Rate`: supplies along affine lines with arbitrary
fixed overhead in cost and log-cardinality.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X Y I : Type} [Dist S] {L : Layout S X} {T : X → ℂ}
variable {p q r d : ℝ}

namespace ShortSupply

theorem congr (h : ShortSupply L T p r) {U : X → ℂ} (e : ∀ x, T x = U x) :
    ShortSupply L U p r := funext e ▸ h

theorem prod [Finite X] {I : Type*} {s : Finset I} {T : I → X → ℂ} {p r : I → ℝ}
    (h : ∀ i ∈ s, ShortSupply L (T i) (p i) (r i)) :
    ShortSupply L (fun x => ∏ i ∈ s, T i x) (∑ i ∈ s, p i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (L.pure_const (1 : ℂ)).supply.short
  | @insert i s his ih =>
    simp only [Finset.prod_insert his, Finset.sum_insert his]
    exact (h i (by simp)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, ShortSupply L (T i) p r) :
    ShortSupply L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold ShortSupply at h
  choose J fin U hc hu he using h
  refine ⟨Σ i, J i, inferInstance, fun a => U a.1 a.2, ?_, fun a => hu a.1 a.2, ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, Real.rpow_add (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ ∑ _i : I, (2:ℝ)^r := Finset.sum_le_sum (fun i _ => hc i)
      _ = (Fintype.card I : ℝ) * _ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_le_rpow_bits _) (by positivity)
  · funext x
    simp only [Fintype.sum_sigma, he, Finset.sum_apply]

theorem format [Finite X] (L : Layout S X) (T : X → ℂ) :
    ShortSupply L T 0 (bits X) := by
  classical
  let := Fintype.ofFinite X
  let U (i x : X) := T i * (if x = i then (1 : ℂ) else 0)
  refine ⟨X, inferInstance, U, card_le_rpow_bits _, ?_, ?_⟩
  · exact fun i => ((L.pure_const (T i)).mul
      (Layout.pure_eq L.local_id (L.local_const L i))).supply
  · funext x; simp [U]

theorem pow_add [Finite X] {m n : ℕ}
    (h : ShortSupply (L.pow m) (tpow T m) p r)
    (k : ShortSupply (L.pow n) (tpow T n) q d) :
    ShortSupply (L.pow (m+n)) (tpow T (m+n)) (p+q) (r+d) := by
  have hf : (L.pow (m+n)).Local (L.pow m) (fun x i => x (Fin.castAdd n i)) :=
    fun _ _ _ e i => e _
  have hg : (L.pow (m+n)).Local (L.pow n) (fun x i => x (Fin.natAdd m i)) :=
    fun _ _ _ e i => e _
  exact ((h.pull hf).mul (k.pull hg)).congr
    (fun x => (Fin.prod_univ_add (fun i => T (x i))).symm)

theorem pow_mul [Finite X] {m n : ℕ}
    (h : ShortSupply ((L.pow n).pow m) (tpow (tpow T n) m) p r) :
    ShortSupply (L.pow (m*n)) (tpow T (m*n)) p r := by
  have hf : (L.pow (m*n)).Local ((L.pow n).pow m)
      (fun x i j => x (finProdFinEquiv (i,j))) :=
    fun _ _ _ e i j => e _
  refine (h.pull hf).congr (fun x => ?_)
  simpa only [Fintype.prod_prod_type,tpow_apply] using
    (finProdFinEquiv.prod_comp (fun i => T (x i)))

end ShortSupply

theorem Rate.mono (h : Rate L T p r) (hp : p ≤ q) (hr : r ≤ d) :
    Rate L T q d := by
  obtain ⟨c,h⟩ := h
  exact ⟨c, fun n => (h n).mono (by gcongr) (by gcongr)⟩

/-- Supply along any slope pair on a finite initial segment. -/
theorem shortSupply_initial [Finite X] (L : Layout S X) (T : X → ℂ)
    (p r : ℝ) (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i < n,
      ShortSupply (L.pow i) (tpow T i) (p*i+c) (r*i+c) := by
  induction n with
  | zero => exact ⟨0,le_rfl,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨c,hc,h⟩ := ih
    let x := - (p*n)
    let y := bits (Fin n → X) - r*n
    let z := max c (max x y)
    have hcz : c ≤ z := le_max_left ..
    refine ⟨z,hc.trans hcz,?_⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact (h i hi).mono (by gcongr) (by gcongr)
    · have hx : x ≤ z := le_max_of_le_right (le_max_left ..)
      have hy : y ≤ z := le_max_of_le_right (le_max_right ..)
      unfold x at hx
      unfold y at hy
      exact (ShortSupply.format ..).mono (by linarith) (by linarith)

theorem TP.rate [Finite X] (h : TP L T p) (ε : ℝ) (hε : 0 < ε) :
    Rate L T (p+ε) ε := by
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 (h ε hε)
  obtain ⟨c,hc,h⟩ := shortSupply_initial L T (p+ε) ε n
  refine ⟨c,fun i => ?_⟩
  rcases lt_or_ge i n with hi|hi
  · exact h i hi
  · exact (hn i hi).mono (le_add_of_nonneg_right hc) (le_add_of_nonneg_right hc)

theorem TP.of_rate (h : ∀ ε : ℝ, 0 < ε → Rate L T (p+ε) ε) : TP L T p := by
  intro ε hε
  obtain ⟨c,h⟩ := h _ (half_pos hε)
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ)
      (Filter.eventually_ge_atTop (c / (ε/2)))] with n hn
  have hcn : c ≤ n * (ε/2) := (div_le_iff₀ (half_pos hε)).mp hn
  exact (h n).mono (by linarith) (by linarith)

theorem Rate.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : Rate (L.pow m) (tpow T m) (p*m) (r*m)) :
    Rate L T p r := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,_,k⟩ := shortSupply_initial L T p r m
  refine ⟨c+d,?_⟩
  intro n
  obtain ⟨a,b,hb,rfl⟩ : ∃ a b, b < m ∧ n = a*m + b :=
    ⟨_,_, Nat.mod_lt n hm, (Nat.div_add_mod' n m).symm⟩
  push_cast
  exact ((h a).pow_mul.pow_add (k b hb)).mono
    (le_of_eq (by ring)) (le_of_eq (by ring))

theorem TP.of_tpow [Finite X] {m : ℕ} (hm : 0 < m)
    (h : TP (L.pow m) (Tensor.tpow T m) (m * p)) : TP L T p := by
  refine TP.of_rate (fun ε hε => Rate.of_tpow hm ?_)
  exact (h.rate (ε * m) (by positivity)).mono (le_of_eq (by ring)) le_rfl

/-- Pool equal letters of a word together for supply estimates. -/
theorem ShortSupply.word [Finite X] [Fintype I]
    {Tp : I → X → ℂ} {p r c : I → ℝ}
    (h : ∀ i (n : ℕ),
      ShortSupply (L.pow n) (tpow (Tp i) n) (p i*n + c i) (r i*n + c i))
    {n : ℕ} (f : Fin n → I) :
    ShortSupply (L.pow n) (tpi fun j => Tp (f j))
      ((∑ j, p (f j)) + ∑ i, c i) ((∑ j, r (f j)) + ∑ i, c i) := by
  classical
  let V (i : I) (x : Fin n → X) := ∏ j : {j // f j = i}, Tp (f j.val) (x j)
  have hi (i : I) :
      ShortSupply (L.pow n) (V i)
        ((∑ j : {j // f j = i}, p (f j.val)) + c i)
        ((∑ j : {j // f j = i}, r (f j.val)) + c i) := by
    let m := Fintype.card {j // f j = i}
    let e : Fin m ≃ {j // f j = i} := (Fintype.equivFin _).symm
    have ha : (L.pow n).Local (L.pow m) (fun x j => x (e j)) :=
      fun _ _ _ k j => k _
    have hz (d : I → ℝ) : ∑ j : {j // f j = i}, d (f j.val) = d i*m := by
      simp [show ∀ j : {j // f j = i}, f j.val = i from Subtype.property, m, mul_comm]
    rw [hz,hz]
    exact ((h i m).pull ha).congr (fun x =>
      Fintype.prod_equiv e _ _ (fun j => by rw [(e j).property]))
  have z := ShortSupply.prod (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => p (f j)),
      Finset.sum_add_distrib, Fintype.sum_fiberwise f (fun j => r (f j))] at z
  exact z.congr (fun x => Fintype.prod_fiberwise f (fun j => Tp (f j) (x j)))

theorem Rate.sum [Finite X] [Fintype I] {T : I → X → ℂ}
    (h : ∀ i, Rate L (T i) p r) :
    Rate L (fun x => ∑ i, T i x) p (bits I + r) := by
  unfold Rate at h
  obtain ⟨c,h⟩ := Classical.axiomOfChoice h
  refine ⟨∑ i, c i, fun n => ?_⟩
  have hw (f : Fin n → I) :
      ShortSupply (L.pow n) (tpi fun j => T (f j)) (p*n + ∑ i, c i) (r*n + ∑ i, c i) := by
    simpa [mul_comm] using
      ShortSupply.word (p := fun _ => p) (r := fun _ => r) (c := c) h f
  have hz := ShortSupply.sum hw
  rw [bits_fun, Nat.card_fin] at hz
  exact (hz.mono le_rfl (le_of_eq (by ring))).congr
    (fun x => (Fintype.prod_sum (fun j i => T i (x j))).symm)

/-- An upper bound from arbitrarily good growing blocks. -/
theorem tp_of_blocks [Finite X]
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (n : ℕ) (I : Type) (_ : Fintype I) (U : I → (Fin n → X) → ℂ),
        0 < n ∧ bits I ≤ ε * n ∧
        (∀ i, TP (L.pow n) (U i) ((p+ε)*n)) ∧
        (∀ x, tpow T n x = ∑ i, U i x)) :
    TP L T p := by
  refine TP.of_rate (fun ε hε => ?_)
  obtain ⟨n,I,inst,U,hn,hI,hu,e⟩ := h _ (half_pos hε)
  refine Rate.of_tpow hn ?_
  rw [funext e]
  exact (Rate.sum (fun i => (hu i).rate (ε/2*n) (by positivity))).mono
    (le_of_eq (by ring)) (by linarith)

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Price_Sums
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adding price bounds

Expand a block power of a sum and group the words by type. Within one type
the terms are restrictions of a common resource (in fact permutations), so
we can use `TP.sum_res`. This charges width times the log of the type class
size. There are just subexponentially many types, so the block criterion lets
us combine without further loss.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {I : Type} {n : ℕ}

/-- Kraft length of a word is at least log size of its type class. -/
theorem bits_wordType_fiber [Fintype I] (f : Fin n → I)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1) :
    bits {g // wordType g = wordType f} ≤ ∑ j, ℓ (f j) := by
  classical
  let len (g : Fin n → I) := ∑ j, ℓ (g j)
  let W (g : Fin n → I) := (2:ℝ)^(-len g)
  have hw : ∑ g, W g ≤ 1 := by
    calc
      _ = ∑ g : Fin n → I, ∏ j, (2:ℝ)^(-ℓ (g j)) := by
        simp only [W,len, ← Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), Finset.sum_neg_distrib]
      _ = (∑ i, (2:ℝ)^(-ℓ i))^n := by
        simpa using (Fintype.prod_sum (fun (_ : Fin n) i => (2:ℝ)^(-ℓ i))).symm
      _ ≤ _ := pow_le_one₀ (Finset.sum_nonneg (fun _ _ => by positivity)) hℓ
  let weight (a : I → Fin (n+1)) := ∑ g : {g // wordType g = a}, W g
  have ha : weight (wordType f) ≤ 1 := by
    have hsum : ∑ a, weight a ≤ 1 :=
      (Fintype.sum_fiberwise wordType W).trans_le hw
    have hnon (a) : 0 ≤ weight a :=
      Finset.sum_nonneg (fun _ _ => by unfold W; positivity)
    exact (Finset.single_le_sum (fun a _ => hnon a) (Finset.mem_univ _)).trans hsum
  have eq (g : {g // wordType g = wordType f}) : W g = W f := by
    obtain ⟨e,he⟩ := perm_of_wordType_eq g.property
    have : len g = len f := Fintype.sum_equiv e _ _ (fun j => congrArg ℓ (he j).symm)
    simp only [W,this]
  simp only [weight,eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ha
  dsimp only [W,len] at ha
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv] at ha
  have : Nonempty {g // wordType g = wordType f} := ⟨⟨f,rfl⟩⟩
  rw [bits_le_iff]
  simpa using (div_le_iff₀ (by positivity)).mp ha

variable {S X : Type} [Dist S] {L : Layout S X}

omit [Dist S] in
/-- Products of the same type are mutual restrictions by local permutation. -/
theorem res_of_wordType_eq [Finite X] {f g : Fin n → I} (h : wordType f = wordType g)
    (L : Layout S X) (T : I → X → ℂ) :
    (L.pow n).Res (tpi fun j => T (f j)) (L.pow n) (tpi fun j => T (g j)) := by
  obtain ⟨e,he⟩ := perm_of_wordType_eq h
  have ha : (L.pow n).Local (L.pow n) (fun x j => x (e j)) := fun _ _ _ h j => h _
  have eq : (fun x => tpi (fun j => T (f j)) (fun j => x (e j))) =
      tpi (fun j => T (g j)) := by
    funext x
    exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])
  rw [← eq]
  exact Layout.res_pull _ ha

variable [Finite X] {w p q : ℝ}

/-- Assign each summand a length. Pay width times length. -/
theorem tp_sum_length [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w)
    (ℓ : I → ℝ) (hℓ : ∑ i, (2:ℝ)^(-ℓ i) ≤ 1)
    (h : ∀ i, TP L (T i) (p - w * ℓ i)) :
    TP L (fun x => ∑ i, T i x) p := by
  classical
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n,hn,hcard⟩ :=
    ((Filter.eventually_gt_atTop 0).and (eventually_bits_types I hε)).exists
  let U (f : Fin n → I) := tpi (fun j => T (f j))
  let V (a : I → Fin (n+1)) (x : Fin n → X) :=
    ∑ f : {f // wordType f = a}, U f x
  refine ⟨n, I → Fin (n+1), inferInstance, V, hn, hcard, ?_, ?_⟩
  · intro a
    rcases isEmpty_or_nonempty {f // wordType f = a} with he | hne
    · exact (TP.zero _ _).congr (fun x => by simp [V])
    obtain ⟨⟨f,rfl⟩⟩ := hne
    have hu := TP.tpi (fun j => h (f j))
    have hw' : Width ((L.pow n).supp ∪ (L.pow n).supp) w :=
      hw.subset (Set.union_subset (L.supp_pow n) (L.supp_pow n))
    have hv := hu.sum_res hw' (fun g : {g // wordType g = wordType f} =>
      res_of_wordType_eq g.property.symm L T)
    refine hv.mono ?_
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (bits_wordType_fiber f ℓ hℓ) hw.nonneg,
                   mul_nonneg hε.le (Nat.cast_nonneg n)]
  · intro x
    exact (Fintype.prod_sum (fun j i => T i (x j))).trans
      (Fintype.sum_fiberwise wordType (fun f => U f x)).symm

/-- Uniform sum bound. -/
theorem TP.sum [Fintype I] {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i, TP L (T i) p) :
    TP L (fun x => ∑ i, T i x) (p + w * bits I) := by
  refine tp_sum_length hw (fun _ => bits I) ?_ (fun i => (h i).mono (by linarith))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (card_le_rpow_bits _)

theorem TP.sum_finset {s : Finset I} {T : I → X → ℂ}
    (hw : Width L.supp w) (h : ∀ i ∈ s, TP L (T i) p) :
    TP L (fun x => ∑ i ∈ s, T i x) (p + w * Real.logb 2 s.card) := by
  have h' := TP.sum hw (fun i : s => h i i.property)
  rw [bits_eq, Fintype.card_coe] at h'
  exact h'.congr (fun x =>
    (s.sum_subtype (p := (· ∈ s)) (fun _ => Iff.rfl) (fun i => T i x)).symm)

theorem TP.add {T U : X → ℂ}
    (h : TP L T p) (k : TP L U q) (hw : Width L.supp w) :
    TP L (T + U) (max p q + w) := by
  let V (i : Bool) := if i then T else U
  have hv : ∀ i, TP L (V i) (max p q) := by
    intro i
    cases i
    · exact k.mono (le_max_right ..)
    · exact h.mono (le_max_left ..)
  have z := TP.sum hw hv
  rw [bits_bool,mul_one] at z
  exact z.congr (fun x => by simp [V])

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Dual_Symmetric
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Span compression for symmetric tensors; Zariski price lemma

Tensors here are just arrays of coefficients indexed by words. We need
the usual facts on symmetric tensors (invariants, not coinvariants):
dimension grows polynomially with degree, and they are spanned by pure
powers over an infinite field.

This gives span compression, and the Zariski price lemma via the block
criterion. We use the Zariski power-span argument from the November
release of OpenAI, and the same histogram idea as in
`OAI/LinearAlgebra/SpectralBooks/PowerSpanDimension.lean`, here for general
symmetric tensors (not necessarily presented as combinations of pure powers).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor

variable {I K : Type} {n : ℕ}

theorem isSymmetric_tpow [CommMonoid K] (x : I → K) (n : ℕ) :
    IsSymmetric (tpow x n) :=
  fun σ w => Equiv.prod_comp σ (x ∘ w)

theorem IsSymmetric.factor [Nonempty K] {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    ∃ f, T = f ∘ wordType := by
  apply (Function.factorsThrough_iff T).mp
  intro w w' h
  obtain ⟨σ, hσ⟩ := perm_of_wordType_eq h
  have : w = w' ∘ σ := (funext hσ).symm
  rw [this]
  exact hT σ w'

section Linear
variable [Field K]

theorem span_le_symmetricSpace {A : Set ((Fin n → I) → K)} (hA : ∀ T ∈ A, IsSymmetric T) :
    Submodule.span K A ≤ symmetricSpace I K n :=
  Submodule.span_le.mpr fun T => hA T

theorem finrank_symmetricSpace_le [Finite I] :
    Module.finrank K (symmetricSpace I K n) ≤ (n + 1)^Nat.card I := by
  let L := LinearMap.funLeft K K (@wordType I n)
  have h : symmetricSpace I K n ≤ LinearMap.range L := by
    intro T hT
    obtain ⟨f, rfl⟩ := IsSymmetric.factor hT
    exact ⟨f, rfl⟩
  apply (Submodule.finrank_mono h).trans
  apply L.finrank_range_le.trans
  classical
  let := Fintype.ofFinite I
  simp [Nat.card_eq_fintype_card]

theorem compress_span [Finite I] {A : Set ((Fin n → I) → K)}
    (hA : ∀ T ∈ A, IsSymmetric T) {U} (hU : U ∈ Submodule.span K A) :
    ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
      k ≤ (n + 1)^Nat.card I ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  obtain ⟨T, hT, h, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K A
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K (v := T) (x := U)).mp (h.symm ▸ hU)
  refine ⟨_, T, c, ?_, hT, hc.symm⟩
  exact (Submodule.finrank_mono (span_le_symmetricSpace hA)).trans finrank_symmetricSpace_le

open MvPolynomial

theorem IsSymmetric.mem_span_tpow [Finite I] [Infinite K]
    {T : (Fin n → I) → K} (hT : IsSymmetric T) :
    T ∈ Submodule.span K (Set.range fun x => tpow x n) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨f, rfl⟩ := hT.factor
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).mp
  intro φ hφ
  let H := I → Fin (n+1)
  let e (h : H) (w) : K := if h = wordType w then 1 else 0
  have formula (g : H → K) :
      φ (g ∘ wordType) = ∑ h, φ (e h) * g h := by
    rw [show g ∘ wordType = ∑ h, g h • e h by ext; simp [e, H], map_sum]
    simp [mul_comm]
  let d (h : H) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => h i
  have inj : Function.Injective d := by
    intro h h' he
    exact _root_.funext fun i =>
      Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective he) i)
  have eq : ∑ h, monomial (d h) (φ (e h)) = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [map_sum, eval_monomial, map_zero]
    rw [← formula (fun h => (d h).prod (fun i j => x i ^ j))]
    apply (Submodule.mem_dualAnnihilator φ).mp hφ
    refine Submodule.subset_span ⟨x, ?_⟩
    funext w
    simp only [tpow_apply, Function.comp_apply]
    rw [Finsupp.prod_fintype _ _ (by simp)]
    simpa [d, wordType, Nat.card_eq_fintype_card] using (Fintype.prod_fiberwise' w x).symm
  rw [formula]
  apply Finset.sum_eq_zero
  intro h _
  have hz : φ (e h) = 0 := by
    simpa [MvPolynomial.coeff_sum, coeff_monomial, inj.eq_iff, H] using congrArg (fun p : MvPolynomial I K => p.coeff (d h)) eq
  rw [hz, zero_mul]

end Linear

open Filter

variable [Finite I]

/-- Span compression at arbitrarily small rate. -/
theorem eventually_compress [Field K] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : Set ((Fin n → I) → K)),
      (∀ T ∈ A, IsSymmetric T) → ∀ U ∈ Submodule.span K A,
      ∃ (k : ℕ) (T : Fin k → (Fin n → I) → K) (c : Fin k → K),
        bits (Fin k) ≤ ε*n ∧ (∀ i, T i ∈ A) ∧ U = ∑ i, c i • T i := by
  filter_upwards [eventually_poly_le (Nat.card I) hε] with n hn
  intro A hA U hU
  obtain ⟨k, T, c, hk, hT, heq⟩ := compress_span hA hU
  refine ⟨k, T, c, ?_, hT, heq⟩
  rcases isEmpty_or_nonempty (Fin k) with h | h
  · rw [bits_subsingleton]
    positivity
  · rw [bits_le_iff, Fintype.card_fin]
    apply le_trans _ hn
    exact_mod_cast hk

variable {S : Type} [Dist S]

/-- A uniform price bound for the span of a family of cheap symmetric
tensors (possibly priced after a linear map). -/
theorem eventually_tp_span {w ε : ℝ} (hw : 0 ≤ w) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (X : Type) [Finite X] (L : Layout S X), Width L.supp w →
      ∀ (f : ((Fin n → I) → ℂ) →ₗ[ℂ] (X → ℂ)) (p : ℝ) (A : Set ((Fin n → I) → ℂ)),
      (∀ T ∈ A, IsSymmetric T) → (∀ T ∈ A, TP L (f T) p) →
      ∀ U ∈ Submodule.span ℂ A, TP L (f U) (p + ε*n) := by
  filter_upwards [eventually_compress (I := I) (K := ℂ)
    (show 0 < ε / (w+1) by positivity)] with n hn
  intro X _ L hL f p A hsym hA U hU
  obtain ⟨k, T, c, hk, hT, rfl⟩ := hn A hsym U hU
  rw [map_sum]
  refine ((TP.sum hL fun i => (hA _ (hT i)).smul (c i)).mono ?_).congr ?_
  · gcongr 1
    calc
      w * bits (Fin k) ≤ (w+1) * (ε / (w+1) * n) :=
        mul_le_mul (by linarith) hk (bits_nonneg _) (by linarith)
      _ = ε * n := by field_simp
  · simp

/-- Price sublevels are Zariski closed. -/
theorem TP.of_mem_zcl {L : Layout S I} {p : ℝ}
    {A : Set (I → ℂ)} (hA : ∀ T ∈ A, TP L T p)
    {U} (hU : U ∈ zcl A) :
    TP L U p := by
  let := Fintype.ofFinite I
  apply tp_of_blocks
  intro ε hε
  obtain ⟨n, hn, h⟩ :=
    ((eventually_gt_atTop 0).and (eventually_compress (I := I) (K := ℂ) hε)).exists
  obtain ⟨k, T, c, hk, hT, heq⟩ :=
    h _ (by rintro _ ⟨x, -, rfl⟩; exact isSymmetric_tpow x n) _ (tpow_mem_span_of_zcl hU n)
  refine ⟨n, Fin k, inferInstance, fun i => c i • T i, hn, hk, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx, he⟩ := hT i
    beta_reduce
    rw [← he]
    refine (((hA x hx).tpow n).smul (c i)).mono ?_
    rw [mul_comm]
    gcongr
    exact le_add_of_nonneg_right hε.le
  · intro x
    rw [heq, Finset.sum_apply]

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Price_Width
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sharing at half the perimeter

A common variable on the vertices of a polygon can be supplied at cost
(half the perimeter) times its size in bits. Our proof goes through
a simple wire *degeneration*.

Amplify and break the variable into (intercept, slope). Choose one closing
edge and send slope across that edge. On the remaining path, on edge j send
"intercept + j * slope". This by itself would admit inconsistent choices of
the variable; to repair it, penalize the square of the deviation of the slope
read at each vertex from the closing-edge slope. The *total* penalty can be
priced into local factors by telescoping (thus no need to communicate the
closing-edge slope to everyone). In the limit only the diagonal survives.

We expose here the resulting `Width` API, including the important case of
a triangle. We also provide the `Band` API for simple network upper
bounds via delivering information to a site.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X Y I J : Type}
variable [PseudoMetricSpace S]
open scoped Classical

/-! ### Sharing restrictions -/

/-- Use sharing on a bigger set of sites (carried as the image of `f`). -/
theorem TP.shared_of_subset [Finite I] [Finite J] [Nonempty J] [Finite X]
    {f : I → S} {g : J → S} {p : ℝ}
    (h : TP (Layout.shared f X) (shared I X ℂ) p) (hs : Set.range g ⊆ Set.range f) :
    TP (Layout.shared g X) (shared J X ℂ) p := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite I
  choose j hj using fun k => hs (Set.mem_range_self (f := g) k)
  let := Fintype.ofFinite J
  have : Nonempty I := Nonempty.map j inferInstance
  have hf : ((Layout.shared f X).prod (Layout.shared g X)).Local (Layout.shared g X)
      (fun a k => a.1 (j k)) :=
    fun _ _ _ e k t => e.1 (j k) (t.trans (hj k).symm)
  apply h.res
  rw [Layout.res_iff]
  refine ⟨_, Layout.pure_eq hf (Layout.local_snd _ _), ?_⟩
  intro y
  rw [Layout.sum_shared_mul]
  simpa using Layout.sum_shared_mul
    (fun z : J → X => if z = y then (1 : ℂ) else 0)

/-- Relabel injection. -/
theorem TP.shared_of_injective [Finite I] [Finite Y] {f : I → S} {p : ℝ}
    (h : TP (Layout.shared f Y) (shared I Y ℂ) p) (e : X ↪ Y) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : (Layout.shared f X).Local (Layout.shared f Y) (fun a i => e (a i)) :=
    fun _ _ _ g i t => congrArg _ (g i t)
  exact (h.pull hf).congr (by intro; simp [shared])

theorem TP.shared_of_block [Finite I] [Finite X] {f : I → S} {p : ℝ} {m : ℕ} (hm : 0 < m)
    (h : TP (Layout.shared f (Fin m → X)) (shared I (Fin m → X) ℂ) (m*p)) :
    TP (Layout.shared f X) (shared I X ℂ) p := by
  have hf : ((Layout.shared f X).pow m).Local (Layout.shared f (Fin m → X))
      (fun a i j => a j i) :=
    fun _ _ _ g i t => funext fun j => g j i t
  refine TP.of_tpow hm ((h.pull hf).congr (fun x => ?_))
  simp only [shared, tpow_apply, funext_iff]
  rw [Finset.prod_boole]
  congr 1
  simp only [Finset.mem_univ, forall_const]
  grind

theorem width_range [Finite I] {f : I → S} {p : ℝ} (hp : 0 ≤ p)
    (h : ∀ X : Type, [Finite X] →
      TP (Layout.shared f X) (shared I X ℂ) (p * bits X)) :
    Width (Set.range f) p where
  nonneg := hp
  tp {J} _ g hg X _ := by
    rcases isEmpty_or_nonempty J with e|e
    · exact ((TP.const _ 1).congr (by simp [shared])).mono
        (mul_nonneg hp (bits_nonneg X))
    · exact (h X).shared_of_subset (by rintro _ ⟨j,rfl⟩; exact hg j)

/-! ### Specializing a Laurent weighting -/

theorem TP.initial [Finite X] {L : Layout S X} (T : X → ℂ) (e : X → ℤ)
    (he : ∀ x, T x ≠ 0 → 0 ≤ e x) {p : ℝ}
    (h : ∀ z : ℂ, z ≠ 0 → TP L (fun x => T x * z ^ e x) p) :
    TP L (fun x => if e x = 0 then T x else 0) p := by
  let A := {u | TP L u p}
  let c (x : X) := Polynomial.C (T x) * Polynomial.X ^ (e x).toNat
  have H : TP L (fun x => (c x).eval 0) p := by
    apply TP.of_mem_zcl (A:=A) (fun _ a => a) (polynomialCurve_zero_mem_zcl c _)
    intro z hz
    apply (h z hz).congr
    intro x
    simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hx : T x = 0
    · simp [hx]
    rw [← zpow_natCast, Int.toNat_of_nonneg (he x hx)]
  refine H.congr (fun x => ?_)
  simp only [c, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  by_cases hx : T x = 0
  · simp [hx]
  split
  · rename_i h0; simp [h0]
  · have := he x hx
    rw [zero_pow (by omega), mul_zero]

/-! ### Intercept-slope construction -/

namespace SharingCycle

variable {n q : ℕ}

/-- Total slope equals final minus initial position. -/
theorem valid.sum {x : Scene n q} (h : valid x) :
    ∑ i, ((x i).2.val : ℤ) =
      atTime (x (Fin.last n)) (n+1) - (atTime (x 0) 0 : ℤ) := by
  let u (i : Fin (n+1)) : ℤ := atTime (x i) i.val
  let v (i : Fin (n+1)) : ℤ := atTime (x i) (i.val+1)
  have link (i : Fin n) : v i.castSucc = u i.succ :=
    congrArg (fun a : Track n q => (a.val : ℤ)) (h.2 i)
  have vel (i : Fin (n+1)) : ((x i).2.val : ℤ) = v i - u i := by
    unfold v u atTime
    push_cast
    ring
  change _ = v (Fin.last n) - u 0
  simp_rw [vel]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc v, Fin.sum_univ_succ u]
  simp_rw [link]
  ring

theorem valid.energy_eq {x : Scene n q} (h : valid x) :
    energy x = ∑ i, (((x i).2.val : ℤ) - (x 0).2.val)^2 := by
  simp_rw [sub_sq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, h.sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold energy
  rw [h.1]
  push_cast
  ring

theorem valid.nonneg {x : Scene n q} (h : valid x) : 0 ≤ energy x := by
  rw [h.energy_eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem zero_iff (x : Scene n q) : energy x = 0 ∧ valid x ↔ ∀ i j, x i = x j := by
  constructor
  · rintro ⟨e,h⟩
    have vel (i) : (x i).2 = (x 0).2 := by
      rw [h.energy_eq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at e
      have := e i (Finset.mem_univ _)
      rw [sq_eq_zero_iff, sub_eq_zero] at this
      exact Fin.ext (by exact_mod_cast this)
    have eq (i : Fin n) : x i.castSucc = x i.succ := by
      have hs := congrArg Fin.val (h.2 i)
      simp only [packet, atTime] at hs
      rw [vel i.castSucc, vel i.succ] at hs
      exact Prod.ext (Fin.ext (Nat.add_right_cancel hs))
        ((vel _).trans (vel _).symm)
    have eq0 (i) : x 0 = x i :=
      Fin.induction rfl (fun i e => e.trans (eq i)) i
    exact fun i j => (eq0 _).symm.trans (eq0 _)
  · intro g
    have h : valid x :=
      ⟨congrArg _ (g ..), fun i => congrArg _ (g ..)⟩
    refine ⟨?_,h⟩
    rw [h.energy_eq]
    exact Finset.sum_eq_zero fun i _ => by rw [g i 0]; simp

variable (f : Fin (n+1) → S)

theorem site (a : Label q → ℂ) (i : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => a (x i)) 0 := by
  apply Layout.At.tp (s := f i)
  exact fun _ _ h => congrArg _ (h i rfl)

theorem edge {A : Type} [Finite A] [DecidableEq A] (a : Label q → A) (i j : Fin (n+1)) :
    TP (Layout.shared f (Label q)) (fun x => if a (x i) = a (x j) then 1 else 0)
      (dist (f i) (f j) * bits A) := by
  have hf : (Layout.shared f (Label q)).Local (Layout.wire (f i) (f j) A)
      (fun x => (a (x i), a (x j))) :=
    fun _ _ _ h => ⟨fun t => congrArg a (h i t), fun t => congrArg a (h j t)⟩
  refine ((tp_wire _ _ _).pull hf).congr (fun x => ?_)
  by_cases g : a (x i) = a (x j) <;> simp [wire,g]

theorem price_mask :
    TP (Layout.shared f (Label q)) (fun x => if valid x then 1 else 0)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  rw [path, Finset.sum_mul]
  refine ((edge f Prod.snd (Fin.last n) 0).mul
    (TP.prod (fun i _ => edge f (packet i) i.castSucc i.succ))).congr ?_
  intro x
  rw [Finset.prod_boole]
  by_cases e : (x (Fin.last n)).2 = (x 0).2 <;> simp [valid,e]

theorem price_weight {z : ℂ} (hz : z ≠ 0) :
    TP (Layout.shared f (Label q)) (fun x => z ^ energy x) 0 := by
  have core (s : Finset (Fin (n+1))) : TP (Layout.shared f (Label q))
      (fun x => z ^ ∑ i ∈ s, ((x i).2.val : ℤ)^2) 0 := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zpow_zero]
      exact TP.const _ _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, zpow_add₀ hz]
      simpa using (site f (fun a => z ^ (a.2.val : ℤ)^2) i).mul ih
  have first := site f (q:=q)
    (fun a => z ^ (2 * a.2.val * (atTime a 0 : ℤ) + (n+1 : ℤ) * (a.2.val : ℤ)^2)) 0
  have last := site f (q:=q)
    (fun a => z ^ (-2 * a.2.val * (atTime a (n+1) : ℤ))) (Fin.last n)
  simpa only [energy, zpow_add₀ hz, add_zero] using ((core Finset.univ).mul first).mul last

theorem price :
    TP (Layout.shared f (Label q)) (shared _ _ _)
      (dist (f (Fin.last n)) (f 0) * bits (Fin q) + path f * bits (Track n q)) := by
  refine (TP.initial (L:=Layout.shared f (Label q))
    (fun x => if valid x then 1 else 0) energy ?_ ?_).congr ?_
  · simpa using (fun x h => valid.nonneg (x:=x) h)
  · intro z hz
    simpa only [add_zero] using (price_mask f (q:=q)).mul (price_weight f hz)
  · intro x
    simp [shared, ← zero_iff, ite_and]

end SharingCycle

/-! ### Amplification -/

variable {n : ℕ}

theorem semiPerim_nonneg (f : Fin (n+1) → S) : 0 ≤ semiPerim f :=
  div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) dist_nonneg) (by norm_num)

open SharingCycle in
theorem width_polygon (f : Fin (n+1) → S) : Width (Set.range f) (semiPerim f) := by
  refine width_range (semiPerim_nonneg f) ?_
  intro X _
  rcases isEmpty_or_nonempty X with he|hne
  · exact (TP.zero _ _).congr (fun x => isEmptyElim (x 0))
  refine TP.of_forall_lt ?_
  intro p hp
  let d := path f * bits (Fin (n+2))
  let e := p - semiPerim f * bits X
  have he : 0 < e := sub_pos.mpr hp
  obtain ⟨k,hk⟩ := exists_nat_gt (max (d/(2*e)) 0)
  have hk0 : 0 < k := Nat.cast_pos.mp (lt_of_le_of_lt (le_max_right _ _) hk)
  have hd : d ≤ k*(2*e) := (div_le_iff₀ (by positivity : 0 < 2*e)).mp
    ((le_max_left (d/(2*e)) _).trans hk.le)

  let q := Nat.card (Fin k → X)
  have hbits : bits (Fin q) = k * bits X := by
    rw [← bits_congr (Finite.equivFin (Fin k → X)), bits_fun, Nat.card_fin]
  have htrack : bits (Track n q) = bits (Fin (n+2)) + k * bits X := by
    have hq : 0 < q := Nat.card_pos
    have : NeZero q := ⟨hq.ne'⟩
    exact (bits_congr (finProdFinEquiv.symm)).trans
      ((bits_prod _ _).trans (by rw [hbits]))

  refine TP.shared_of_block (m:=k+k) (by omega) ?_
  have eq : Nat.card (Fin (k+k) → X) = Nat.card (Label q) := by
    simp [Label, q, Nat.card_fun, pow_add]
  obtain ⟨g⟩ := Finite.card_eq.mp eq
  refine ((price f).shared_of_injective g.toEmbedding).mono ?_
  rw [hbits,htrack]
  push_cast
  unfold d e semiPerim path at hd
  unfold path
  linarith only [hd]

/-! ### Short polygons -/

theorem width_triangle (a b c : S) :
    Width ({a,b,c} : Set S) (perim3 a b c) := by
  refine ((width_polygon (n:=2) ![a,b,c]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,perim3,Fin.sum_univ_succ]

theorem width_quad (a b c d : S) :
    Width ({a,b,c,d} : Set S) ((dist a b + dist b c + dist c d + dist d a)/2) := by
  refine ((width_polygon (n:=3) ![a,b,c,d]).subset ?_).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim,Fin.sum_univ_succ,add_assoc]

theorem tp_triple (a b c : S) (X : Type) [Finite X] :
    TP (Layout.triple a b c X) (triple X ℂ) (perim3 a b c * bits X) := by
  have hf : (Layout.triple a b c X).Local (Layout.shared ![a,b,c] X)
      (fun x => ![x.1,x.2.1,x.2.2]) := by
    intro _ _ _ h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  refine (((width_triangle a b c).tp _ ?_ X).pull hf).congr ?_
  · intro i; fin_cases i <;> simp
  · intro x
    simp [triple,shared,Fin.forall_fin_succ]
    grind

/-! ### Band: delivering data to a site

For network upper bounds where a site requires several inputs at once and
indices are moved among sites.
-/

/-! ### Finiteness and closedness -/

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Seed_Price
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resource calculus

We work with four-site tensors and the common `Tensor.TP` price predicate.
The resource conditions record the kinds of price bounds, targeting data,
etc. that can be composed to establish the hypotheses of a robust price
obstruction during descent.

* Price upper bound: preserved by local maps, additive on tensor products
  as a budget; includes the gathering bound by bringing all legs to site B.
* `Passive`: a bounded-size integral resource counted at a price upper bound.
* `Starts`: a way to initiate with nearly as much true price as the budget,
  certified by degenerating to a product of copy labels.

This file gives compositional rules for these conditions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Shape

open OAI.NumberTheory.Transcendence.Tensor hiding tmul tpi

/-! ## Product size and gathering -/

variable {L : ℕ} {X Y X' Y' : Shape} {I : Type} [Fintype I]

theorem Fits.mono {s t : ℝ} (h : Fits X s) (hst : s ≤ t) : Fits X t :=
  le_trans h (Real.exp_le_exp.mpr hst)

theorem Fits.prod {s t : ℝ} (h : Fits X s) (k : Fits Y t) : Fits (X.prod Y) (s + t) := by
  rw [Fits, card_prod_idx, Nat.cast_mul, Real.exp_add]
  exact mul_le_mul h k (by positivity) (by positivity)

theorem fits_unit : Fits unitFmt 0 := by simp [Fits]

theorem legs_nonempty :
    Nonempty X.Idx ↔ Nonempty X.W ∧ Nonempty X.A ∧ Nonempty X.B ∧ Nonempty X.C := by
  simp [Idx]

theorem gather_unit : gather unitFmt = 0 := by
  simp only [gather, bits_subsingleton]
  ring

theorem gather_prod (hX : Nonempty X.Idx) (hY : Nonempty Y.Idx) :
    (X.prod Y).gather = X.gather + Y.gather := by
  obtain ⟨_, _, _, _⟩ := legs_nonempty.mp hX
  obtain ⟨_, _, _, _⟩ := legs_nonempty.mp hY
  simp only [gather, bits_prod]
  ring

theorem exp_le_two_rpow {s t : ℝ} (ht : 0 ≤ t) (h : 2 * s ≤ t) :
    Real.exp s ≤ (2 : ℝ) ^ t := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  exact Real.exp_le_exp.mpr (le_trans (by linarith) (mul_le_mul_of_nonneg_right
    (Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)) ht))

/-! ## Layout restriction and price bounds -/

variable {T T' : X.Idx → ℂ} {U : Y.Idx → ℂ} {s t p q : ℝ}

theorem Local.pure_kernel {R : Type} [CommSemiring R] (f : X.Local Y R) (L : ℕ) :
    ((layout L X).prod (layout L Y)).Pure (fun z => f.kernel z.1 z.2) := by
  unfold kernel
  refine Layout.Pure.mul (Layout.Pure.mul (Layout.Pure.mul
    (Layout.At.pure (s := siteW) ?_) (Layout.At.pure (s := siteA L) ?_))
    (Layout.At.pure (s := siteB) ?_)) (Layout.At.pure (s := siteC) ?_)
  · exact fun _ _ h => congrArg₂ f.w (h.1.1 rfl) (h.2.1 rfl)
  · exact fun _ _ h => congrArg₂ f.a (h.1.2.1 rfl) (h.2.2.1 rfl)
  · exact fun _ _ h => congrArg₂ f.b (h.1.2.2.1 rfl) (h.2.2.2.1 rfl)
  · exact fun _ _ h => congrArg₂ f.c (h.1.2.2.2 rfl) (h.2.2.2.2 rfl)

/-- Our coordinate restrictions are tensor-layout restrictions.
(Sites happen to be distinct here; this direction doesn't need that.) -/
theorem Res.layout_res {R : Type} [CommSemiring R] {A : X.Idx → R} {B : Y.Idx → R}
    (h : Res A B) (L : ℕ) :
    (layout L X).Res A (layout L Y) B := by
  obtain ⟨f, rfl⟩ := h
  exact Layout.res_kernel A (f.pure_kernel L)

theorem Price.tp (h : Price L T p) : TP (layout L X) T p := h

theorem Price.mono (h : Price L T p) (hp : p ≤ q) : Price L T q :=
  h.tp.mono hp

theorem Price.congr (h : Price L T p) (e : ∀ x, T x = T' x) : Price L T' p :=
  h.tp.congr e

theorem Price.res (h : Price L T p) (k : Res T U) : Price L U p :=
  h.tp.res (k.layout_res L)

theorem Price.mul (h : Price L T p) (k : Price L T' q) : Price L (T * T') (p + q) :=
  h.tp.mul k.tp

theorem Price.prod (h : Price L T p) (k : Price L U q) :
    Price L (tmul T U) (p + q) :=
  (h.tp.tmul k.tp).pull (f := split X Y) (fun s x y => (layout_split L X Y s x y).mp)

theorem Price.pi [DecidableEq I] {D : I → Shape} {A : ∀ i, (D i).Idx → ℂ} {c : I → ℝ}
    (h : ∀ i, Price L (A i) (c i)) :
    Price L (tpi A) (∑ i, c i) :=
  (TP.tpi (fun i => (h i).tp)).pull (f := splitPi D) (fun s x y => (layout_splitPi L D s x y).mp)

theorem Price.zero (L : ℕ) (X : Shape) (p : ℝ) : Price L (0 : X.Idx → ℂ) p :=
  TP.zero (layout L X) p

theorem Price.const (L : ℕ) (X : Shape) (c : ℂ) : Price L (fun _ : X.Idx => c) 0 :=
  TP.const (layout L X) c

variable {J : Type}

open Classical in
theorem price_edge [Finite J] {a b : Plane} {f g : X.Idx → J}
    (hf : (layout L X).At a f) (hg : (layout L X).At b g) :
    Price L (fun x => if f x = g x then 1 else 0) (dist a b * bits J) :=
  (tp_wire a b J).pull (hf.local_atom.prod hg.local_atom)

theorem atW (L : ℕ) (X : Shape) (f : X.W → J) :
    (layout L X).At siteW (fun x => f x.1) :=
  fun _ _ h => congrArg f (h.1 rfl)

theorem atA (L : ℕ) (X : Shape) (f : X.A → J) :
    (layout L X).At (siteA L) (fun x => f x.2.1) :=
  fun _ _ h => congrArg f (h.2.1 rfl)

theorem atB (L : ℕ) (X : Shape) (f : X.B → J) :
    (layout L X).At siteB (fun x => f x.2.2.1) :=
  fun _ _ h => congrArg f (h.2.2.1 rfl)

theorem atC (L : ℕ) (X : Shape) (f : X.C → J) :
    (layout L X).At siteC (fun x => f x.2.2.2) :=
  fun _ _ h => congrArg f (h.2.2.2 rfl)

section mesh
variable (L : ℕ) (WA WB AB BC : Type) [Fintype WA] [Fintype WB] [Fintype AB] [Fintype BC]

theorem price_mesh : Price L (meshTensor WA WB AB BC)
    ((19 + 1.11 * Pace.bend L) * bits WA + 20 * bits WB + bits AB + 20 * bits BC) := by
  let M := mesh WA WB AB BC
  have h₁ := price_edge (atW L M Prod.fst) (atA L M Prod.fst)
  have h₂ := price_edge (atW L M Prod.snd) (atB L M (fun x => x.2.1))
  have h₃ := price_edge (atA L M Prod.snd) (atB L M Prod.fst)
  have h₄ := price_edge (atB L M (fun x => x.2.2)) (atC L M id)
  rw [dist_WB] at h₂
  rw [dist_AB, one_mul] at h₃
  rw [dist_BC] at h₄
  have h₀ := h₁.mono (mul_le_mul_of_nonneg_right (dist_WA_le L) (bits_nonneg _))
  refine (((h₀.mul h₂).mul h₃).mul h₄).congr fun x => ?_
  classical
  simp only [Pi.mul_apply, id_eq, meshTensor, meshTensorOver, ite_mul, one_mul, zero_mul, ite_and]

end mesh

/-- Select coordinates at three sites; form linear combinations at B. -/
theorem res_combine_B {R : Type} [CommSemiring R] {A : X.Idx → R} {B : Y.Idx → R}
    (w : Y.W → X.W) (a : Y.A → X.A) (b : Y.B → X.B → R) (c : Y.C → X.C)
    (h : ∀ y, B y = ∑ i, b y.2.2.1 i * A (w y.1, a y.2.1, i, c y.2.2.2)) :
    Res A B := by
  classical
  let f : X.Local Y R := .mk
    (fun i j => if i = w j then 1 else 0)
    (fun i j => if i = a j then 1 else 0)
    (fun i j => b j i)
    (fun i j => if i = c j then 1 else 0)
  refine ⟨f, funext fun y => ?_⟩
  simp [h, act, Fintype.sum_prod_type, Local.kernel, f, ite_mul, mul_ite]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)

/-- The three-leg gather protocol. -/
theorem res_gather (T : X.Idx → ℂ) : Res (meshTensor Unit X.W X.A X.C) T := by
  classical
  refine res_combine_B (fun x => ((), x)) (fun x => ((), x))
    (fun b p => T (p.2.1, p.1, b, p.2.2)) id ?_
  rintro ⟨w, a, b, c⟩
  simp [meshTensor, meshTensorOver, ite_and, Fintype.sum_prod_type]

theorem price_gather (L : ℕ) (T : X.Idx → ℂ) : Price L T X.gather := by
  have h := (price_mesh L Unit X.W X.A X.C).res (res_gather T)
  rw [bits_subsingleton Unit, mul_zero, zero_add] at h
  exact h

/-! ## Passive resources -/

namespace Passive

theorem fits (h : Passive L T s p) : Fits X s := h.card

theorem mono (h : Passive L T s p) (hst : s ≤ t) (hp : p ≤ q) :
    Passive L T t q where
  card := h.fits.mono hst
  norm x := (h.norm x).trans (Real.exp_le_exp.mpr hst)
  integer := h.integer
  price := h.price.mono hp

theorem prod (h : Passive L T s p) (k : Passive L U t q) :
    Passive L (tmul T U) (s+t) (p+q) where
  card := h.fits.prod k.fits
  norm x := by
    rw [tmul, norm_mul, Real.exp_add]
    exact mul_le_mul (h.norm _) (k.norm _) (norm_nonneg _) (Real.exp_pos _).le
  integer _ := mul_mem (h.integer _) (k.integer _)
  price := h.price.prod k.price

theorem unit (L : ℕ) : Passive L one 0 0 where
  card := fits_unit
  norm _ := by simp [one]
  integer _ := one_mem _
  price := Price.const _ _ _

end Passive

/-! ## Starting certificates -/

namespace Full

theorem target (h : Full L T) : IsTarget (layout L X) T X.gather := h

theorem nonempty (h : Full L T) : Nonempty X.Idx := h.target.nonempty

theorem prod (h : Full L T) (k : Full L U) : Full L (tmul T U) := by
  rw [Full, gather_prod h.nonempty k.nonempty]
  exact (h.target.prod k.target).reindex (split X Y) (layout_split L X Y) (fun _ => rfl)

theorem unit (L : ℕ) : Full L one := by
  rw [Full, gather_unit]
  have h := IsTarget.wire siteB siteB Unit
  rw [dist_self, zero_mul] at h
  apply h.reindex ⟨fun _ => ((), ()), fun _ => ((), (), (), ()),
    fun _ => Subsingleton.elim .., fun _ => Subsingleton.elim ..⟩
  · intro _ x y
    rw [Subsingleton.elim x y]
    simp
  · intro _
    simp [wire, one]

end Full

theorem Deg.ne_zero (h : Deg T U) (hu : U ≠ 0) : T ≠ 0 := by
  intro h0
  suffices U ∈ ({0} : Set (Y.Idx → ℂ)) from hu this
  apply closure_minimal _ isClosed_singleton h
  rintro _ ⟨f, rfl⟩
  simp [h0, funext_iff, act]

theorem res_interchange {R : Type} [CommSemiring R]
    (A : X.Idx → R) (B : Y.Idx → R) (C : X'.Idx → R) (D : Y'.Idx → R) :
    Res (tmul (tmul A B) (tmul C D)) (tmul (tmul A C) (tmul B D)) :=
  res_pull
    (fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
    (fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
    (fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
    (fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
    (fun _ => mul_mul_mul_comm ..)

namespace Starts

theorem ne_zero (h : Starts L T s p) : T ≠ 0 := by
  obtain ⟨_, cat, _, _, _, _, _, hf, _, hd⟩ := h
  rintro rfl
  exact hd.ne_zero hf.ne_zero (by funext; simp [tmul])

theorem nonempty (h : Starts L T s p) : Nonempty X.Idx := by
  by_contra! he
  exact h.ne_zero (Subsingleton.elim ..)

theorem of_deg (h : Starts L U s p) (hd : Deg T U)
    (hb : X.gather - q ≤ Y.gather - p) : Starts L T s q := by
  obtain ⟨K, cat, c, hc, Z, V, hf, hfull, hb', hd'⟩ := h
  exact ⟨K, cat, c, hc, Z, V, hf, hfull, by linarith only [hb, hb'],
    (hd.prod (deg_refl _)).trans hd'⟩

theorem of_full (h : Full L T) (hs : 0 ≤ s) (hf : Fits X s) :
    Starts L T s 0 :=
  ⟨_, one, _, (Passive.unit L).mono hs le_rfl, _, T, hf, h, by simp, (res_unit T).deg⟩

theorem unit (L : ℕ) : Starts L one 0 0 :=
  of_full (Full.unit L) le_rfl fits_unit

theorem prod (h : Starts L T s p) (k : Starts L U t q) :
    Starts L (tmul T U) (s+t) (p+q) := by
  have he := gather_prod h.nonempty k.nonempty
  obtain ⟨_, cat, _, hc, _, V, hf, hv, hb, hd⟩ := h
  obtain ⟨_, cat', _, hc', _, V', hf', hv', hb', hd'⟩ := k
  refine ⟨_, tmul cat cat', _, hc.prod hc', _, tmul V V', Fits.prod hf hf',
    Full.prod hv hv', ?_, (res_interchange ..).deg.trans (hd.prod hd')⟩
  rw [he, gather_prod hv.nonempty hv'.nonempty]
  linarith only [hb, hb']

end Starts

/-! ## The ABC bypass protocol -/

/-- A direct A–C wire in parallel with a pair A–B and B–C.
Used in the *price saving* part of the seed argument. -/
theorem price_bypass (L : ℕ) {Pass AB BC : Type}
    [Fintype Pass] [Fintype AB] [Fintype BC]
    (dec : X.C → Pass → BC → ℂ)
    (mid : X.B → BC → AB → ℂ)
    (enc : X.A → Pass → AB → ℂ)
    (h : ∀ x, T x = ∑ i, ∑ j, dec x.2.2.2 i j * ∑ k, mid x.2.2.1 j k * enc x.2.1 i k) :
    Price L T (bits AB + 20 * bits BC + (21 - angleBudget L) * bits Pass) := by
  have base : TP ((((layout L X).prod (Layout.wire (siteA L) siteC Pass)).prod
      (Layout.wire siteB siteC BC)).prod (Layout.wire (siteA L) siteB AB))
      (fun z => dec z.1.1.1.2.2.2 z.1.1.2.2 z.1.2.2 *
        (mid z.1.1.1.2.2.1 z.1.2.1 z.2.2 * enc z.1.1.1.2.1 z.1.1.2.1 z.2.1)) 0 := by
    refine Layout.Pure.tp (Layout.Pure.mul (Layout.At.pure (s := siteC) ?_)
      (Layout.Pure.mul (Layout.At.pure (s := siteB) ?_) (Layout.At.pure (s := siteA L) ?_)))
    · exact fun _ _ e => congr (congrArg₂ dec (e.1.1.1.2.2.2 rfl) (e.1.1.2.2 rfl)) (e.1.2.2 rfl)
    · exact fun _ _ e => congr (congrArg₂ mid (e.1.1.1.2.2.1 rfl) (e.1.2.1 rfl)) (e.2.2 rfl)
    · exact fun _ _ e => congr (congrArg₂ enc (e.1.1.1.2.1 rfl) (e.1.1.2.1 rfl)) (e.2.1 rfl)
  have h' := base.trace.trace.trace
  rw [zero_add, dist_AB, one_mul, dist_BC, dist_AC] at h'
  exact h'.congr (fun x => by simp only [h, Finset.mul_sum])

/-! ## An exact-price network

Two payload wires AB, BC and a through-wire WC, as in the seed
bundle. Note W–B–C are collinear, so we aren't losing nominal
price by passing straight through.
-/

section freight
variable (AB BC WC : Type) [Fintype AB] [Fintype BC] [Fintype WC]

theorem fits_freight {s : ℝ}
    (h : ((Fintype.card AB : ℝ) * Fintype.card BC * Fintype.card WC)^2 ≤ Real.exp s) :
    Fits (freightShape AB BC WC) s := by
  simp only [Fits, freightShape, Idx, Fintype.card_prod, Nat.cast_mul]
  exact le_of_eq_of_le (by ring) h

variable [Nonempty AB] [Nonempty BC] [Nonempty WC]

omit [Nonempty AB] in
theorem gather_freight :
    (freightShape AB BC WC).gather = bits AB + 20 * bits BC + 40 * bits WC := by
  change 20 * bits WC + bits AB + 20 * bits (BC × WC) = _
  rw [bits_prod]
  ring

theorem full_freight (L : ℕ) : Full L (freight AB BC WC) := by
  have h :=
    ((IsTarget.wire (siteA L) siteB AB).prod (IsTarget.wire siteB siteC BC)).prod
      (IsTarget.wire siteW siteC WC)
  rw [dist_AB, one_mul, dist_BC, dist_WC] at h
  rw [Full, gather_freight]
  let e : (freightShape AB BC WC).Idx ≃ ((AB × AB) × BC × BC) × WC × WC := {
    toFun x := (((x.2.1, x.2.2.1.1), x.2.2.1.2, x.2.2.2.1), x.1, x.2.2.2.2)
    invFun x := (x.2.1, x.1.1.1, (x.1.1.2, x.1.2.1), x.1.2.2, x.2.2)
    left_inv _ := rfl
    right_inv _ := rfl
  }
  refine h.reindex e ?_ ?_
  · intro z x y
    simp only [layout_rel, Layout.rel_prod, Layout.wire, Layout.rel_atom, e, Equiv.coe_fn_mk]
    simp only [Prod.ext_iff, forall_and]
    apply iff_of_eq
    ac_rfl
  · intro x
    classical
    simp only [freight, e, Equiv.coe_fn_mk, tmul_apply, wire, ite_and, ite_mul, one_mul,
      zero_mul]

end freight

/-! ## Width and sums -/

theorem width_layout (L : ℕ) (X : Shape) : Width (layout L X).supp 100 := by
  apply Width.subset _ (supp_layout L X)
  refine (width_quad ..).mono ?_
  rw [dist_AB, dist_BC, dist_comm siteC siteW, dist_WC]
  have h := dist_triangle siteW siteB (siteA L)
  rw [dist_WB, dist_comm siteB, dist_AB] at h
  linarith

theorem Price.add (h : Price L T p) (k : Price L T' q) :
    Price L (T + T') (max p q + 100) :=
  h.tp.add k.tp (width_layout ..)

/-! ## Degeneration to a face -/

open Filter Topology

/-- Torus degeneration retaining a face, specified here by the
weights on the three sites A, B, C. -/
theorem deg_face (a : X.A → ℝ) (c : X.C → ℝ) (cap : X.B → ℝ)
    (keep : ∀ x, T' x ≠ 0 → a x.2.1 + c x.2.2.2 = cap x.2.2.1 ∧ T x = T' x)
    (drop : ∀ x, T' x = 0 → T x ≠ 0 → a x.2.1 + c x.2.2.2 < cap x.2.2.1) :
    Deg T T' := by
  let weight (x : X.Idx) := a x.2.1 + c x.2.2.2 - cap x.2.2.1
  let family (t : ℝ) (x : X.Idx) := T x * (Real.exp (t * weight x) : ℂ)
  have lim : Tendsto family atTop (𝓝 T') := by
    rw [tendsto_pi_nhds]
    intro x
    dsimp only [family]
    by_cases hx : T' x = 0
    · rw [hx]
      by_cases hz : T x = 0
      · simp [hz]
      have neg : weight x < 0 := sub_neg.mpr (drop x hx hz)
      have lim0 : Tendsto (fun t => Real.exp (t * weight x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg neg)
      simpa only [Complex.ofReal_zero, mul_zero] using lim0.ofReal.const_mul (T x)
    · obtain ⟨hw, he⟩ := keep x hx
      simp [weight, hw, he]
  refine mem_closure_of_tendsto lim (Eventually.of_forall fun t => ?_)
  change Res T (family t)
  have h := res_select (Y := X) T id (fun _ => 1)
    id (fun i => Real.exp (t * a i)) id (fun i => Real.exp (t * -cap i))
    id (fun i => Real.exp (t * c i))
  simp only [id_eq, Prod.mk.eta, one_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← mul_add] at h
  simpa only [family, weight, sub_eq_add_neg, add_right_comm] using h

/-! ## A three-site resource

An equality label shared on WAB. The cost per bit is at most
20 + 0.555γ. We don't need to treat this label as a price-obstruction
target: instead it will be spent as the
"catalyst" payment to yield exact-price targets made out of wires.
-/

section
variable (M : Type) [Fintype M]

theorem price_catalyst (L : ℕ) :
    Price L (catalyst M) ((20 + 0.555 * Pace.bend L) * bits M) := by
  have h := (tp_triple siteW (siteA L) siteB M).pull
    (((atW L (catalystShape M) id).local_atom).prod
      ((atA L (catalystShape M) id).local_atom.prod (atB L (catalystShape M) id).local_atom))
  apply h.mono
  apply mul_le_mul_of_nonneg_right _ (bits_nonneg M)
  rw [perim3, dist_AB, dist_comm siteB, dist_WB]
  linarith only [dist_WA_le L]

theorem passive_catalyst (L : ℕ) (hs : 0 ≤ s) (hf : (Fintype.card M : ℝ)^3 ≤ Real.exp s) :
    Passive L (catalyst M) s ((20 + 0.555 * Pace.bend L) * bits M) where
  card := by
    simp only [Idx, catalystShape, Fintype.card_prod, Fintype.card_unit, Nat.cast_mul, Nat.cast_one]
    exact le_of_eq_of_le (by ring) hf
  norm x := by
    apply le_trans _ (Real.one_le_exp hs)
    unfold catalyst; split <;> simp
  integer x := by unfold catalyst; split <;> simp
  price := price_catalyst M L

end
end OAI.NumberTheory.Transcendence.CurvePeriods.Shape
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_MvPolynomial_Sum
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splitting variables into two blocks

API for `MvPolynomial.sumAlgEquiv`: coefficient and degree formulas;
compatibility with change of coefficients, substitution and ℓ¹-(semi)norms.
-/

section
noncomputable section

open scoped NNReal OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {σ τ : Type*}

namespace MvPolynomial

variable {R S : Type*}

section

variable [CommSemiring R] [CommSemiring S]
  (a : σ →₀ ℕ) (b : τ →₀ ℕ)
  (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial σ (MvPolynomial τ R))

lemma coeff_coeff_sumAlgEquiv :
    coeff b (coeff a (sumAlgEquiv R σ τ p)) = coeff (a.sumElim b) p := by
  exact AddMonoidAlgebra.coeff_domCongr (R := R) Finsupp.sumFinsuppAddEquivProdFinsupp p (a, b)

lemma eval₂Hom_sumAlgEquiv (f : R →+* S) (x : σ → S) (y : τ → S) :
    eval₂Hom (eval₂Hom f y) x (sumAlgEquiv R σ τ p) = eval₂Hom f (Sum.elim x y) p := by
  induction p using induction_on with
  | C => simp
  | add _ _ h g => rw [map_add, map_add, map_add, h, g]
  | mul_X _ i h =>
    rw [map_mul, map_mul, map_mul, h]
    cases i <;> simp

lemma mem_support_sumAlgEquiv :
    a ∈ (sumAlgEquiv R σ τ p).support ↔ ∃ b, a.sumElim b ∈ p.support := by
  simp only [mem_support_iff, ← coeff_coeff_sumAlgEquiv]
  simp [Ne, MvPolynomial.ext_iff]

lemma mem_support_coeff_sumAlgEquiv :
    b ∈ (coeff a (sumAlgEquiv R σ τ p)).support ↔ a.sumElim b ∈ p.support := by
  rw [mem_support_iff, mem_support_iff]
  change coeff b (coeff a (sumAlgEquiv R σ τ p)) ≠ 0 ↔ coeff (a.sumElim b) p ≠ 0
  rw [coeff_coeff_sumAlgEquiv]

end

section Subring

variable [CommRing R] (s : Subring R)

lemma sumAlgEquiv_mem_coeffsSubring (p : MvPolynomial (σ ⊕ τ) R) :
    sumAlgEquiv R σ τ p ∈ coeffsSubring σ (coeffsSubring τ s) ↔ p ∈ coeffsSubring _ s := by
  simp only [mem_coeffsSubring, coeff_coeff_sumAlgEquiv]
  exact ⟨fun h d => Finsupp.induction_sumElim d h, fun h _ _ => h _⟩

lemma sumAlgEquiv_symm_mem_coeffsSubring (q : MvPolynomial σ (MvPolynomial τ R)) :
    (sumAlgEquiv R σ τ).symm q ∈ coeffsSubring _ s ↔
      q ∈ coeffsSubring σ (coeffsSubring τ s) := by
  rw [← sumAlgEquiv_mem_coeffsSubring, AlgEquiv.apply_symm_apply]

end Subring

lemma sum_support_split [CommSemiring R] {M : Type*} [AddCommMonoid M]
    (p : MvPolynomial (σ ⊕ τ) R) (f : (σ ⊕ τ →₀ ℕ) → M) :
    ∑ d ∈ p.support, f d =
      ∑ a ∈ (sumAlgEquiv R σ τ p).support,
        ∑ b ∈ (coeff a (sumAlgEquiv R σ τ p)).support, f (a.sumElim b) := by
  rw [Finset.sum_sigma']
  symm
  apply Finset.sum_bij (fun x _ => x.1.sumElim x.2)
  · intro x hx
    exact (mem_support_coeff_sumAlgEquiv ..).mp (Finset.mem_sigma.mp hx).2
  · rintro ⟨a, b⟩ _ ⟨i, j⟩ _ h
    have : (a, b) = (i, j) := Finsupp.sumFinsuppEquivProdFinsupp.symm.injective h
    cases this; rfl
  · intro d
    induction d using Finsupp.induction_sumElim with
    | sumElim a b =>
      intro hd
      refine ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
      · exact (mem_support_sumAlgEquiv ..).mpr ⟨b, hd⟩
      · exact (mem_support_coeff_sumAlgEquiv ..).mpr hd
  · intro; intros; rfl

section

lemma radiusWeight_sumElim (r : σ → ℝ≥0) (s : τ → ℝ≥0)
    (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    radiusWeight (Sum.elim r s) (a.sumElim b) = radiusWeight r a * radiusWeight s b := by
  unfold radiusWeight
  rw [Finsupp.prod_sumElim]
  rfl

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0) (s : τ → ℝ≥0)
  (p : MvPolynomial (σ ⊕ τ) R) (q : MvPolynomial σ (MvPolynomial τ R))

lemma l1_sumAlgEquiv :
    l1 (l1 v s) r (sumAlgEquiv R σ τ p) = l1 v (Sum.elim r s) p := by
  simp only [l1_apply, Finset.sum_mul]
  rw [sum_support_split p]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [coeff_coeff_sumAlgEquiv, radiusWeight_sumElim, mul_assoc, mul_comm (radiusWeight s b)]

end

variable [SeminormedCommRing R]

@[simp]
lemma norm_sumAlgEquiv (p : MvPolynomial (σ ⊕ τ) R) :
    ‖sumAlgEquiv R σ τ p‖ = ‖p‖ := by
  have h := l1_sumAlgEquiv (SeminormedRing.toRingSeminorm R) 1 1 p
  have : Sum.elim (1 : σ → ℝ≥0) (1 : τ → ℝ≥0) = 1 := by ext (_ | _) <;> rfl
  rw [this] at h
  exact h

@[simp]
lemma norm_sumAlgEquiv_symm (q : MvPolynomial σ (MvPolynomial τ R)) :
    ‖(sumAlgEquiv R σ τ).symm q‖ = ‖q‖ := by
  rw [← norm_sumAlgEquiv, AlgEquiv.apply_symm_apply]

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Dual_Spec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.At.lift_coord _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.coord_eq_iff _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.legEquivOn_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.legEquiv_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_atom _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_id _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_pi _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_prod _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_map _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The tensor-price multiplicity obstruction

For arithmetic applications we want high-multiplicity vanishing with
controlled coefficient height. We obtain this at any fixed layout and
format, in all sufficiently high degrees.

The coefficients are indexed by words; they describe a homogeneous
polynomial, obtained by pairing against a tensor power. `PairVanishes`
asserts vanishing to order strictly greater than `θ*n` at an atom of
discount `g`, along a direction of price within `d` of the benchmark.
Even when the overhead `h` for pricing arbitrary tensors is very large,
the multiplicity ratio can be taken independent of `h`. It is the
*coefficient height bound* which grows with `h`.

This is a dual form of the meshes/truncations used in the arithmetic
transfer arguments in the target papers. The multiplicity obstruction
serves all six papers, in conjunction with product-formula iteration
for sensor certificates or the direct transfer criterion of
`TransferSpec` here.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual

variable {I X : Type}

theorem Multiplicity.exists_sep [Multiplicity] [Finite X] {L : Layout Plane X}
    {Y : X → ℤ} {w : ℝ}
    (hY : IsTarget L (fun x => Y x) w)
    (hwidth : Width L.supp 100)
    {B h g d θ : ℝ} (hB : 100 ≤ B)
    (hX : (Nat.card X : ℝ) ≤ (2 : ℝ) ^ B)
    (hg : 0 < g) (hgd : g ≤ d) (hd : 1 ≤ d) (hdh : d ≤ h)
    (hexpensive : ∀ T, TP L T (w + h))
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
    (hrate : 2 * d * θ + 400 * √θ ≤ g / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ f : (Fin n → X) → ℤ,
      (∀ i, |(f i : ℝ)| ≤ (2 : ℝ) ^ (10^6 * B * h/g * n)) ∧
      splitDot f 0 Y Y ≠ 0 ∧
      ∀ a b : X → qbar, Atom (TP L) B (w-g) a →
        Atom (TP L) B (w+d) b → PairVanishes f θ a b := by
  let E : EntryLift X X := ⟨id, fun _ => 1, by simp⟩
  have act (T) : E.act T = T := by funext; simp [E, EntryLift.act]
  simpa only [act] using
    Multiplicity.lift (E := E) (Y := Y) (w := w) (by rwa [act]) hwidth hB hX hX
      hg hgd hd hdh (fun _ => hexpensive _) hθ hθ' hrate

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Descent_Engine
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.IntermediateField.instIsAlgClosedSubtypeMemAcl _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descent engine

Assuming the input of the key obstruction and an abstract descent
engine (motivated by §i11–12), we use the arithmetic multiplicity
obstruction to select a probe and the boost to touch off a contradictory
walk.

We also include lemmas for tracking size and integrality of polynomial
constructions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Descent

open Pace MvPolynomial Tensor.Dual
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp)

variable {L : ℕ} {p : Pace L} {P : Type}

/-! ## Tiny objects -/

export Whole (whole)

namespace Tiny

variable {R : Type} [SeminormedCommRing R] [Whole R]
  {x y : R} {a b c : ℝ} {Q : Type}

theorem mono (hx : Tiny x a) (h : a ≤ b) : Tiny x b :=
  ⟨hx.norm.trans (Real.exp_le_exp.mpr h), hx.int⟩

theorem zero : Tiny (0 : R) a :=
  ⟨by simpa using (Real.exp_pos a).le, zero_mem _⟩

theorem add (hx : Tiny x a) (hy : Tiny y b)
    (ha : a + 1 ≤ c) (hb : b + 1 ≤ c) : Tiny (x + y) c := by
  refine ⟨(norm_add_le ..).trans ?_, add_mem hx.int hy.int⟩
  have bound {d} (h : d + 1 ≤ c) : exp d * 2 ≤ exp c := by
    refine le_trans ?_ (Real.exp_le_exp.mpr h)
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1)
      (Real.exp_pos _).le
  linarith only [bound ha, bound hb, hx.norm, hy.norm]

theorem mul (hx : Tiny x a) (hy : Tiny y b) : Tiny (x * y) (a + b) := by
  refine ⟨(norm_mul_le ..).trans ?_, mul_mem hx.int hy.int⟩
  rw [Real.exp_add]
  exact mul_le_mul hx.norm hy.norm (norm_nonneg _) (Real.exp_pos _).le

theorem mul_free (hx : Tiny x 0) (hy : Tiny y b) : Tiny (x * y) b :=
  (hx.mul hy).mono (by simp)

theorem sum {I : Type} [Fintype I] {f : I → R}
    (hi : (Fintype.card I : ℝ) ≤ exp a) (h : ∀ i, Tiny (f i) b) :
    Tiny (∑ i, f i) (a + b) := by
  refine ⟨(norm_sum_le_of_le _ (fun i _ => (h i).norm)).trans ?_,
    sum_mem fun i _ => (h i).int⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le

theorem var [NormOneClass R] (i : P) : Tiny (X i : MvPolynomial P R) 0 :=
  ⟨by rw [norm_X, Real.exp_zero], X_mem_coeffsSubring _⟩

theorem const (hx : Tiny x a) : Tiny (C x : MvPolynomial P R) a :=
  ⟨by rw [norm_C]; exact hx.norm, C_mem_coeffsSubring.mpr hx.int⟩

variable {f : MvPolynomial P R}

theorem relabel (hf : Tiny f a) (i : P → Q) : Tiny (rename i f) a := by
  refine ⟨(norm_rename_le ..).trans hf.norm, ?_⟩
  rw [show rename i = bind₁ (X (R := R) ∘ i) by ext; simp]
  exact bind₁_mem_coeffsSubring (x := X ∘ i) hf.int (fun _ => X_mem_coeffsSubring _)

theorem map_C (hf : Tiny f a) :
    Tiny (map C f : MvPolynomial P (MvPolynomial Q R)) a :=
  ⟨by rw [MvPolynomial.norm_map norm_C]; exact hf.norm,
    map_mem_coeffsSubring hf.int (fun _ => C_mem_coeffsSubring.mpr)⟩

theorem flat {f : MvPolynomial P (MvPolynomial Q R)} (hf : Tiny f a) :
    Tiny ((sumAlgEquiv R P Q).symm f) a :=
  ⟨by rw [norm_sumAlgEquiv_symm]; exact hf.norm,
    (sumAlgEquiv_symm_mem_coeffsSubring ..).mpr hf.int⟩

/-- Evaluate at roots of unity: an algebraic integer; its conjugates
are the evaluations at the conjugate roots. -/
theorem roots {g : MvPolynomial P ℂ} (hg : Tiny g a)
    {q : P → qbar} (hq : ∀ i, IsOfFinOrder (q i)) :
    ∃ z : qbar, IsIntegral ℤ z ∧
      (∀ σ : qbar →+* ℂ, σ z = eval (σ ∘ q) g) ∧
      (∀ σ : qbar →+* ℂ, ‖σ z‖ ≤ exp a) := by
  have hi : g ∈ coeffsSubring _ ⊥ := hg.int
  rw [coeffsSubring_bot] at hi
  obtain ⟨f, rfl⟩ := hi
  let z := eval q (map (Int.castRingHom qbar) f)
  have hz (σ : qbar →+* ℂ) :
      σ z = eval (σ ∘ q) (map (Int.castRingHom ℂ) f) := by
    unfold z
    rw [map_eval, map_map, Subsingleton.elim (σ.comp _) (Int.castRingHom ℂ)]
  refine ⟨z, eval_mem (s := integralClosure ℤ qbar) ?_ (fun _ => isIntegral_root (hq _)),
    hz, fun σ => ?_⟩
  · intro d _
    rw [coeff_map]
    exact intCast_mem _ _
  · rw [hz]
    exact (norm_eval_le (fun i => (σ.toMonoidHom.isOfFinOrder (hq i)).norm_eq_one.le) _).trans hg.norm

end Tiny

/-! ## Probe -/

open Shape (Fits Price Full)
variable {O : Shape}

theorem rate_pos : 0 < rate := by unfold rate; positivity

theorem cap_nonneg (p : Pace L) : 0 ≤ cap p := by
  have := p.light_pos
  unfold cap
  positivity

private theorem atom_grid {c : ℝ} {g : O.Idx → MvPolynomial P ℂ}
    (hg : ∀ i, Tiny (g i) (cap p)) (h : ∀ x, Price L (eval x ∘ g) c) (x : P → ℂ) :
    eval x ∘ g ∈ zcl (atomSet L O (2 * cap p) c) := by
  refine mem_zcl_of_grid g _ (fun _ =>
    (infinite_roots qbar).image (algebraMap qbar ℂ).injective.injOn) ?_ x
  intro y hy
  choose q hq hqy using hy
  choose t hi he hb using fun i => (hg i).roots hq
  have e (σ : qbar →+* ℂ) : σ ∘ t = eval (σ ∘ q) ∘ g :=
    funext fun i => he i σ
  refine ⟨t, ⟨hi, fun σ i => (hb i σ).trans ?_, fun σ => ?_⟩, ?_⟩
  · exact Shape.exp_le_two_rpow (by have := cap_nonneg p; positivity) le_rfl
  · rw [e]
    exact h _
  · rw [e, show algebraMap qbar ℂ ∘ q = y from funext hqy]

private theorem flat_eval (q : P → ℂ) (x : Vars L → ℂ)
    (g : Parametric L P) :
    eval (Sum.elim q x) ((sumAlgEquiv ℂ P (Vars L)).symm g) =
      eval x (eval (C ∘ q) g) := by
  unfold eval
  rw [← eval₂Hom_sumAlgEquiv, AlgEquiv.apply_symm_apply]
  change eval₂Hom (eval x) q g = eval x (eval (C ∘ q) g)
  rw [map_eval, show eval x ∘ (C ∘ q) = q from funext fun _ => eval_C _, eval_map]
  rfl

private theorem trim_zcl {B : O.Idx → Parametric L P} (h : Trim p B)
    (q : P → ℂ) (x : Vars L → ℂ) :
    eval x ∘ (eval (C ∘ q) ∘ B) ∈ zcl (atomSet L O (2 * cap p) (O.gather - 1)) := by
  let g := (sumAlgEquiv ℂ P (Vars L)).symm ∘ B
  have e a b : eval (Sum.elim a b) ∘ g = eval b ∘ (eval (C ∘ a) ∘ B) :=
    funext fun i => flat_eval a b (B i)
  rw [← e]
  refine atom_grid (g := g) (fun i => (h.tiny i).flat) (fun y => ?_) _
  rw [← Sum.elim_comp_inl_inr y, e]
  exact h.cheap _ _

private theorem all_zcl (p : Pace L) (y : O.Idx → ℂ) :
    y ∈ zcl (atomSet L O (2 * cap p) (O.gather + 1)) := by
  rw [← show eval y ∘ X = y from funext fun _ => eval_X _]
  exact atom_grid (g := X) (fun _ => (Tiny.var _).mono (cap_nonneg _)) (fun _ =>
    (Shape.price_gather _ _).mono (by simp)) _

theorem light_one (p : Pace L) : 1 ≤ p.light :=
  (show (1:ℝ) ≤ p.T by exact_mod_cast p.T_pos).trans p.T_le_light

private theorem ample (p : Pace L) (hL : 2 ≤ (L : ℝ)) :
    10^6 * (2 * cap p) ≤ Boost.budget p := by
  have := p.light_pos
  rw [← mul_assoc, cap, Boost.budget, ← mul_assoc, show 100 = 80 + 20 from rfl, pow_add]
  gcongr
  exact le_trans (by norm_num : (10:ℝ)^6 * 2 ≤ 2^80) (by gcongr)

theorem cap_le (p : Pace L) (hL : 2 ≤ (L : ℝ)) : cap p ≤ Boost.budget p := by
  linarith only [ample p hL, cap_nonneg p]

private theorem two_le_exp {x : ℝ} (hx : 0 ≤ x) : (2:ℝ)^x ≤ exp x := by
  nth_rw 2 [← one_mul x]
  rw [Real.exp_mul]
  exact Real.rpow_le_rpow (by norm_num) (by linarith [Real.add_one_le_exp 1]) hx

open Filter

/-- Tensor pricing makes testing probes. -/
theorem probe [Multiplicity] (hL : 2 ≤ (L : ℝ))
    {t : O.Idx → ℂ} (ht : Full L t) (hs : Fits O (cap p)) :
    ∃ k f, Probe p t (k := k) f := by
  classical
  obtain ⟨y, rfl⟩ : ∃ y : O.Idx → ℤ, t = (fun i => (y i : ℂ)) := by
    refine ⟨fun i => if t i = 0 then 0 else 1, funext fun i => ?_⟩
    rcases ht.target.zero_or_one i with e|e <;> simp [e]
  have := cap_nonneg p
  have hb : 100 ≤ 2 * cap p := by
    unfold cap
    refine le_trans (by norm_num : (100:ℝ) ≤ 2 * (2^20 * 1)) ?_
    gcongr
    exact light_one p
  have big (x) := (Shape.price_gather L x).mono (by simp : O.gather ≤ O.gather + 1)
  have hc : (Nat.card O.Idx : ℝ) ≤ (2:ℝ)^(2 * cap p) := by
    rw [Nat.card_eq_fintype_card]
    exact le_trans hs (Shape.exp_le_two_rpow (by positivity) le_rfl)
  have ev := Multiplicity.exists_sep ht.target (Shape.width_layout ..) hb hc
    zero_lt_one le_rfl le_rfl le_rfl big rate_pos.le (by norm_num [rate]) (by
      rw [show rate = (1/10000)^2 by norm_num [rate], Real.sqrt_sq (by positivity)]
      norm_num)
  obtain ⟨k, hk, f, hf, hn, hv⟩ := ((eventually_gt_atTop 0).and ev).exists
  refine ⟨k, f, ⟨hk, hs.mono (cap_le p hL), fun i => (hf i).trans ?_⟩, ?_, ?_⟩
  · rw [mul_one, div_one]
    exact (two_le_exp (by positivity)).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (ample p hL) (Nat.cast_nonneg _)))
  · change splitDot f 0 (Int.castRingHom ℂ ∘ y) (Int.castRingHom ℂ ∘ y) ≠ 0
    rw [← map_splitDot]
    exact Int.cast_ne_zero.mpr hn
  · intro P B h q x d
    apply PairVanishes.of_zcl_left (trim_zcl h q x)
    rintro _ ⟨a, ha, rfl⟩
    apply PairVanishes.of_zcl_right (all_zcl p d)
    rintro _ ⟨b, hb, rfl⟩
    exact (hv _ _ ha hb).map _

/-! ## The abstract engine -/

variable {n τ : Type} [Fintype n] [DecidableEq n]

theorem unwind (e : n ↪ Lane L) {m : Matrix n n ℂ} (h : IsUnit m) (f : Pol L) :
    wind e m⁻¹ (wind e m f) = f := by
  unfold wind
  rw [pump_pump, show (fun _ : Samples L => m) * (fun _ => m⁻¹) = 1 by
    funext i; exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h), pump_one]

open Arith NumberField

variable {K : Type} [Field K] [NumberField K] {i : RootI K}
  {cmp : Comparison K n} {S : Marks K}

private theorem toSmall {A : O.Idx → Parametric L P} (hL : 2 ≤ (L : ℝ))
    (h : ∀ z, Tiny (A z) (cap p)) : Boost.SmallFamily p A :=
  ⟨fun z => ((h z).mono (cap_le p hL)).norm, fun z => (h z).int⟩

/-- Engine impossible with sufficient boosting. -/
theorem no_runs [Multiplicity] (D : KeyData i cmp S) (h : ℕ) {l : ℕ} (hl : 0 < l) :
    ∀ᶠ L in atTop, ∀ p : Pace L,
      Boost.Works D h l p → ¬Runs p (chart D h hl) := by
  classical
  have : Nonempty n := ⟨D.k⟩
  filter_upwards [eventually_ge_atTop 2, Walk.obstruction D.κ_pos D.mean, slack rate_pos] with
    L hL hobs hslack p hb
  have hL' : 2 ≤ (L : ℝ) := by exact_mod_cast hL
  rintro ⟨O, pool, he⟩
  obtain ⟨t, ht, ht'⟩ := he.launch
  obtain ⟨k, f, hf⟩ := probe hL' ht he.fits
  apply hobs p k hf.small.pos (fun s α =>
    ∃ j T G, Within L k s j ∧ pool s T ∧ Signal f j T G α)
  constructor
  · have ho : IsOpen {y : O.Idx → ℂ | splitDot f 0 y y ≠ 0} :=
      isOpen_ne_fun (by simp only [splitDot_zero]; fun_prop) continuous_const
    obtain ⟨_, hne, T, hT, hlim, x, rfl⟩ := mem_closure_iff.mp ht' _ ho hf.ne
    obtain ⟨α, ha⟩ : ∃ α, Signal f 0 T T α := by
      by_contra! hn
      apply hne
      rw [← map_splitDot, show splitDot f 0 T T = 0 from MvPolynomial.ext _ _ fun α =>
        (not_not.mp (hn α)).trans (coeff_zero_apply α).symm, map_zero]
    exact ⟨_, ⟨_, _, _, Within.start, hT, ha⟩, ha.light hlim⟩
  · rintro s hs α ⟨j, T, G, hj, hT, ha⟩ hlight
    obtain ⟨P, A, E, q, rfl, rfl, hm, hE⟩ := he.step s hs _ hT G
    obtain ⟨β, hle, hβ⟩ := ha.detach
    refine ⟨_, hle, ?_, ?_⟩
    · by_contra! hcard
      obtain ⟨B, hB, hd⟩ := hm.trim _ hcard
      obtain ⟨q', hq⟩ := hβ.specialize
      exact hq.no_trim hslack hs.le hj (hf.vanish hB q') (hd q')
    · intro e he
      obtain ⟨u, X, E', j', γ, hpool, hγ, hj', hg, hbias⟩ :=
        hb.boost e hf.small (toSmall hL' hm.tiny) (toSmall hL' hE) _ (hm.deform e)
          he (hlight.mono hle) hβ
      refine ⟨_, _, ⟨_, X, _, hj.succ hj', ?_, hγ⟩, hg, hbias⟩
      exact (show wind e (D.Low l u)⁻¹ ∘ (wind e (D.Low l u) ∘ X) = X from
        funext fun j => unwind e (D.unit_Low hl u) (X j)) ▸ hpool

private theorem pace_freq {D : KeyData i cmp S} (h : D.Unbounded) (L : ℕ) :
    ∃ᶠ p in fast L, ∀ j, ∃ X, D.Sample (p.w j) X := by
  rw [fast, frequently_comap, frequently_atTop]
  intro b
  let T := b+1
  have ht : 0 < T := Nat.succ_pos _
  have ht' : T ≤ T^10 := Nat.le_self_pow (by decide) _
  obtain ⟨w, X, hX, hw, hsep⟩ := h.spaced (m L) (T^10)
  refine ⟨T, Nat.le_succ _, {
    T := T
    w := w
    D j := (∏ k ∈ Finset.univ.erase j, w k) * (T.factorial * T^10)
    N := (∏ k, w k) * (T.factorial * T^10)
    T_pos := ht
    N_eq := ?_
    w_lb j := by exact_mod_cast hw j
    D_lb := ?_
    sep := ?_
    div := ?_
  }, rfl, fun j => ⟨_, hX j⟩⟩
  · intro j
    rw [← mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
  · intro j
    rw [← mul_assoc]
    exact Nat.le_mul_of_pos_left _
      (mul_pos (Finset.prod_pos fun k _ => (hX k).pos) T.factorial_pos)
  · intro j k hjk
    refine le_trans (Nat.mul_le_mul_right _ ht') ?_
    exact_mod_cast hsep _ _ hjk
  · intro d hd hdt j
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (Nat.dvd_factorial (Nat.pos_of_ne_zero hd) hdt) _) _

theorem obstruction [Multiplicity] [Boost.Results] (D : KeyData i cmp S)
    {h l : ℕ} (hh : 0 < h) (hl : 0 < l)
    (heng : ∀ᶠ L in atTop, ∀ᶠ p in fast L, Runs p (chart D h hl)) :
    ¬D.Unbounded := by
  intro hu
  obtain ⟨L, hn, hb, he⟩ :=
    ((no_runs D h hl).and ((Boost.Results.works D hh hl).and heng)).exists
  obtain ⟨p, hp, hb, he⟩ := ((pace_freq hu L).and_eventually (hb.and he)).exists
  exact hn p (hb hp) he

end OAI.NumberTheory.Transcendence.CurvePeriods.Descent
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Descent_Harness
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External operations on a bridge

The elementary bridge has no spectators, and concerns the raw
tensor (no local restrictions). To use such a bridge to run the descent
engine we ask for the following external operations:

* Tensor product with a passive spectator;
* Local restrictions;
* Add a cashed-in part.

Here we handle the arithmetic and universality steps to do that.
The harness lemma `Harness.makes` reduces our task to checking
**purely geometric** postconditions on the low model, on doing
these operations, working always in the polynomial ring. This
in particular separates out the verification of cost bounds from
heights of universal polynomials.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Descent

open Pace MvPolynomial
open Shape hiding C
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp)

variable {L : ℕ} {p : Pace L}
variable {O I J : Shape} {P : Type}

/-! ## Cash -/

variable {h h' c c' : ℝ}

theorem Pot.relabel {Q : Type} {r : O.Idx → MvPolynomial P ℂ}
    (hr : Pot L r h c) (e : P → Q) : Pot L (rename e ∘ r) h c where
  tiny z := (hr.tiny z).relabel e
  price q := (hr.price (q ∘ e)).congr fun _ => (eval_rename ..).symm

private theorem tiny_kernel (e : I.Param O → P) (i z) :
    Tiny (Local.kernel (X (R := ℂ) ∘ e) i z) 0 :=
  (((Tiny.var _).mul_free (Tiny.var _)).mul_free (Tiny.var _)).mul_free (Tiny.var _)

theorem tiny_passive {F : I.Idx → ℂ} (hf : Passive L F h c) (i) :
    Tiny (F i) h :=
  ⟨hf.norm i, hf.integer i⟩

namespace Cash

variable {T U : O.Idx → Pol L}

theorem zero : Cash (0 : O.Idx → Pol L) h c :=
  ⟨Empty, 0, ⟨fun _ => .zero, fun _ => (Price.zero L O c).congr fun _ => (map_zero _).symm⟩,
    Empty.elim, funext fun _ => map_zero _⟩

theorem add (ht : Cash T h c) (hu : Cash U h' c')
    {d b : ℝ} (hh : h + 1 ≤ d) (hh' : h' + 1 ≤ d)
    (hc : max c c' + 100 ≤ b) : Cash (T + U) d b := by
  obtain ⟨P, r, hr, q, rfl⟩ := ht
  obtain ⟨P', r', hr', q', rfl⟩ := hu
  have a := hr.relabel (Q := P ⊕ P') Sum.inl
  have b' := hr'.relabel (Q := P ⊕ P') Sum.inr
  refine ⟨P ⊕ P', _, ⟨fun z => (a.tiny z).add (b'.tiny z) hh hh', fun x => ?_⟩, Sum.elim q q', ?_⟩
  · exact (((a.price x).add (b'.price x)).mono hc).congr fun _ => (map_add ..).symm
  · funext
    simp only [Function.comp_apply, map_add, Pi.add_apply, eval₂Hom_rename]
    rfl

/-- Cash in a passive resource. -/
theorem of_passive {F : I.Idx → ℂ} (hf : Passive L F h c) (ht : Res (C ∘ F) T) :
    Cash T (h + h) c := by
  obtain ⟨q, rfl⟩ := ht
  refine ⟨I.Param O, act X (C ∘ F), ⟨fun z => ?_, fun x => ?_⟩, q, ?_⟩
  · exact Tiny.sum hf.card fun i =>
      ((tiny_passive hf i).const.mul (tiny_kernel id i z)).mono (by simp)
  · apply hf.price.res
    refine ⟨x, funext fun _ => (map_act ..).trans ?_⟩
    simp [Function.comp_def]
  · funext z
    refine (map_act ..).trans ?_
    simp [Function.comp_def]

end Cash

/-! ## The harness lemma -/

variable {n τ : Type} [Fintype n] [DecidableEq n]

namespace Harness

variable {ch : Chart n τ} {next : (O.Idx → Pol L) → Prop}
    {X : I.Idx → Pol L} {F : J.Idx → ℂ} {f d : ℝ}

section
variable (F) (g : (I.prod J).Param O → P) (r : O.Idx → MvPolynomial P ℂ)

/-- Local form. -/
private theorem use_eq {S : Type} [CommRing S]
    (base : ℂ →+* S) (q : P → S) (Y : I.Idx → S) :
    useAt F g r base q Y = (eval₂Hom base q ∘ r) + act (q ∘ g) (tmul Y (base ∘ F)) := by
  funext z
  rw [useAt, Pi.add_apply, Function.comp_apply, act, sum_pair]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weight, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_kernel, eval₂Hom_C, tmul_pair, Function.comp_apply,
    show eval₂Hom base q ∘ (MvPolynomial.X ∘ g) = q ∘ g from
      funext fun _ => eval₂Hom_X' ..]
  ac_rfl

private theorem eval_dress (Y : I.Idx → Pol L) (q) :
    eval q ∘ dress F g r Y = useAt F g r C q Y := by
  funext
  simp only [Function.comp_apply, dress, map_add, map_sum, map_mul, eval_map, eval_C]
  rfl

private theorem use_const {S : Type} [CommRing S]
    (base : ℂ →+* S) (q : P → ℂ) (Y : I.Idx → S) :
    useAt F g r base (base ∘ q) Y = fun z =>
      base (eval q (r z)) + ∑ i, base (eval q (weight F g z i)) * Y i := by
  funext
  simp only [map_eval, eval_map]
  rfl

omit [DecidableEq n] in
private theorem wind_use (e : n ↪ Lane L) (m : Matrix n n ℂ) (q : P → ℂ)
    (Y : I.Idx → Pol L) :
    wind e m ∘ useAt F g r C (C ∘ q) Y = useAt F g r C (C ∘ q) (wind e m ∘ Y) := by
  rw [use_const, use_const]
  funext
  simp only [wind, Function.comp_apply, map_add, map_sum, map_mul, pump_C]

private theorem eval_use (x : Vars L → ℂ) (q : P → ℂ)
    (Y : I.Idx → Pol L) :
    eval x ∘ useAt F g r C (C ∘ q) Y = useAt F g r (RingHom.id ℂ) q (eval x ∘ Y) := by
  rw [use_const]
  funext
  simp only [Function.comp_apply, map_add, map_sum, map_mul, eval_C]
  rfl

end

variable (g : (I.prod J).Param O → P) (r : O.Idx → MvPolynomial P ℂ)
    (hs : Harness p ch next X F h c f d) (hr : Pot L r h c)
include hs

private theorem tiny_weight (z i) : Tiny (weight F g z i) (h+h) :=
  Tiny.sum hs.passive.card fun j =>
    (tiny_kernel ..).mul_free (tiny_passive hs.passive j).const

include hr

private theorem tiny_dress {Y : I.Idx → Pol L} (ht : ∀ i, Tiny (Y i) h) (z) :
    Tiny (dress F g r Y z) (cap p) := by
  refine (hr.tiny z).map_C.add (Tiny.sum hs.size fun i =>
    (tiny_weight g hs z i).map_C.mul (ht i).const) ?_ ?_
  all_goals linarith only [hs.room, hs.hpos]

private theorem cheap_dress {Y : I.Idx → Pol L} (hp : ∀ x, Price L (eval x ∘ Y) d)
    (q : P → ℂ) (x : Vars L → ℂ) :
    Price L (eval x ∘ (eval (C ∘ q) ∘ dress F g r Y)) (O.gather - 1) := by
  rw [eval_dress, eval_use, use_eq]
  exact ((hr.price q).add (((hp x).prod hs.passive.price).res ⟨_,rfl⟩)).mono hs.cost

private theorem deform (e : n ↪ Lane L) (q : P → qbar) (hq : ∀ a, IsOfFinOrder (q a)) :
    Boost.Deform ch.views (fun t Z => next (wind e (ch.low t)⁻¹ ∘ Z))
      (Boost.height p) (Boost.precision p)
      (wind e ch.high ∘
        (eval (C ∘ (algebraMap qbar ℂ ∘ q)) ∘ dress F g r X)) := by
  rw [eval_dress, wind_use]
  obtain ⟨model, bridge, post⟩ := hs.rule e
  choose a hai hae hab using fun z i => (tiny_weight g hs z i).roots hq
  choose b hbi hbe hbb using fun z => (hr.tiny z).roots hq
  have eu (σ : qbar →+* ℂ) (Y : I.Idx → Pol L) :
      useAt F g r C (C ∘ (σ ∘ q)) Y =
        fun z => C (σ (b z)) + ∑ i, C (σ (a z i)) * Y i := by
    rw [use_const]
    simp only [hae, hbe]
  rw [eu]
  rw [← sub_add_cancel (Boost.height p) (cap p), ← add_sub_cancel_right (Boost.precision p) (cap p)]
  refine bridge.affine a b (sub_nonneg.mpr hs.buffer) (cap_nonneg p) hai hbi ?_ ?_
  · intro σ z
    refine le_trans ?_ (Real.exp_le_exp.mpr hs.room)
    rw [Real.exp_add]
    have he : 2 ≤ exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
    rw [mul_two]
    refine add_le_add ((hbb z σ).trans (Real.exp_le_exp.mpr ?_))
      ((Finset.sum_le_sum fun i _ => hab z i σ).trans ?_)
    · linarith only [hs.hpos]
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hs.size (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [hs.hpos]
  · intro σ t _ Z hZ
    rw [← eu, wind_use, use_eq]
    exact post t Z hZ _ ⟨_, r, hr, _, rfl⟩ _ ⟨_, rfl⟩

private theorem maker : Maker p ch next (dress F g r X) where
  tiny := tiny_dress g r hs hr hs.tiny
  deform := deform g r hs hr
  trim t ht := by
    obtain ⟨Y, hY, hd, hp⟩ := hs.cut t ht
    refine ⟨_, ⟨tiny_dress g r hs hr hY, cheap_dress g r hs hr hp⟩, fun q z => ?_⟩
    change Discard p t ((eval (C ∘ q) ∘ dress F g r X) z - (eval (C ∘ q) ∘ dress F g r Y) z)
    rw [eval_dress, eval_dress, useAt, useAt, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine High.sum fun i _ => ?_
    rw [← mul_sub]
    exact (hd i).any_mul _

omit hr

/-- Combining passive spectator, restrictions and cash with this
bridge gives the specialization and deformation conditions of a maker. -/
theorem makes {T U : O.Idx → Pol L} (ht : Cash T h c) (hu : Res (tmul X (C ∘ F)) U) :
    Makes p ch next (T + U) := by
  obtain ⟨P, r, hr, q, rfl⟩ := ht
  obtain ⟨m, rfl⟩ := hu
  intro G
  refine ⟨P ⊕ (I.prod J).Param O ⊕ O.Idx, _,
    fun z => MvPolynomial.X (.inr (.inr z)), Sum.elim q (Sum.elim m G), ?_, ?_,
    maker (Sum.inr ∘ Sum.inl) _ hs (hr.relabel Sum.inl),
    fun _ => (Tiny.var _).mono (cap_nonneg _)⟩
  · rw [eval_dress, use_eq]
    congr 1
    funext
    simp only [Function.comp_apply, eval₂Hom_rename]
    rfl
  · funext; simp

end Harness

end OAI.NumberTheory.Transcendence.CurvePeriods.Descent
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Seed_Spec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Seed interface

`Seed.Results` gathers the seed properties needed by the descent:

* Entry size and support bounds;
* an initial-stage copy-label degradation (§i9; here a true
  degeneration to the target, i.e., approximation as closely
  as desired, thanks to intervention in staging the clocks);
* price savings when polynomial dependence is trimmed to a few
  heavy lanes (§i10).

The assertions are for individual resources, before taking joint
products with other spectators, and before external local maps.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Seed

open Filter Pace Shape
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {L : ℕ}

theorem scalarShape_gather (p : Pace L) (s : ℕ) :
    (scalarShape p s).gather = (scalarShape p 0).gather :=
  rfl

theorem eval_scalar (p : Pace L) (s : ℕ) (x : Vars L → ℂ) (z) :
    MvPolynomial.eval x (scalar p s z) = scalarAt p s x z := by
  rw [scalar, map_scalarAt]
  simp [Function.comp_def]

end OAI.NumberTheory.Transcendence.CurvePeriods.Seed
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Descent_Main
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inl _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inr _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Engine construction and key obstruction given bridges

We inventory the resources in the game (`Pool`). One scalar register
remains active, with funded passive resources (they provide the bundle
needed for a bridge at each future step). Some branches of earlier
bridges have been retired, with a large saving.

We use seed degeneration on an initial inventory, attaching the
catalyst to the passive resources. The target gathering cost now
serves as the benchmark throughout the descent. The initial penalty
against this benchmark is about 0.60 units; the budget additionally
allows for regular branch fees over the entire depth of the game.
A trim saving 0.85 units, or retirement saving one unit, more than
pays for all of that.

To build the engine we need only verify harness conditions: notably,
for the geometric accounting there is *no* deformation or
approximation to keep track of, just the low models.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Descent

open Pace MvPolynomial
open Shape hiding C
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp)

variable {L : ℕ} {p : Pace L}

open Filter Seed Bridge

/-! ## Budgets; currency unit R -/

theorem ready : ∀ᶠ L in atTop, ∀ᶠ p in fast L, Ready p := by
  filter_upwards [eventually_ge_atTop 10, tendsto_lam.eventually (gt_mem_nhds zero_lt_one),
    tendsto_m.eventually (eventually_ge_atTop 2)] with L hL hlam hm
  have hc₁ : 0 < lam L ^ 3 - lam L ^ 4 :=
    sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ (lam_pos L) hlam (by decide))
  have hc₂ : 0 < (m L : ℝ)^20 - (m L : ℝ)^10 :=
    sub_pos.mpr (pow_lt_pow_right₀ (by exact_mod_cast hm) (by decide))
  have hc {t : ℝ} (ht : 0 < t) : ∀ᶠ p in fast L, cap p ≤ t * (p.N : ℝ) := by
    filter_upwards [((light_little L).const_mul_left ((L : ℝ)^20)).bound ht] with p hp
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at hp
    exact le_trans (le_abs_self _) hp
  filter_upwards [hc hc₁, hc hc₂] with p hb₁ hb₂
  have hL' : 10 ≤ (L : ℝ) := by exact_mod_cast hL
  have hd : 1 ≤ (depth L : ℝ) := by
    rw [depth, Nat.cast_pow]
    exact one_le_pow₀ (by linarith only [hL'])
  have hf : 100 ≤ fee L := by
    refine le_trans (by norm_num : (100:ℝ) ≤ 10^10) ?_
    unfold fee
    gcongr
  have hdf : depth L * fee L ≤ 0.01 * R L := by
    rw [R, depth, fee, Nat.cast_pow, Nat.cast_pow]
    have h2 : (10:ℝ)^2 ≤ (L : ℝ)^2 := by gcongr
    linear_combination 0.01 * (L:ℝ)^18 * h2
  have hr : 10000 * (depth L : ℝ) ≤ R L := by
    linear_combination 100 * hdf + 100 * (depth L : ℝ) * hf
  refine ⟨by linarith only [hd, hr], hf, hdf, ?_, ?_, ?_⟩
  · intro s hs
    have hl := light_one p
    rw [R, Nat.cast_pow] at hr
    unfold room store
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hr p.light_pos.le)
    have ha := le_mul_of_one_le_left p.light_pos.le hd
    have hb := le_mul_of_one_le_right (Nat.cast_nonneg (depth L)) hl
    linarith only [ha, hb, hl, Nat.cast_le (α := ℝ) |>.mpr hs]
  · unfold Boost.height
    linarith only [hb₁]
  · unfold Boost.precision
    linarith only [hb₂]

theorem store_lower (p : Pace L) : p.light ≤ store p := by
  have := p.light_pos
  exact le_add_of_nonneg_right (by positivity)

theorem room_lower (p : Pace L) (s) : store p + store p ≤ room p s := by
  rw [room, two_mul]
  exact le_add_of_nonneg_right (by positivity)

theorem goal_succ (O : Shape) (s : ℕ) : goal L O (s+1) = goal L O s + fee L := by
  simp [goal, add_mul, add_assoc]

/-! ## Funded passive resources -/

variable {n τ : Type} [Fintype n] [DecidableEq n] {Y : Type} [Fintype Y]
  {ch : Chart n τ} {s : ℕ} {I J O : Shape}

namespace Funded

variable {T : I.Idx → ℂ} {h c : ℝ}

theorem passive (hf : Funded p Y ch s T h c) : Passive L T h c := by
  cases hf <;> assumption

/-- Tensor in any passive resource. -/
theorem prod (hf : Funded p Y ch s T h c) {U : J.Idx → ℂ} {h' c' : ℝ}
    (hu : Passive L U h' c') :
    Funded p Y ch s (tmul T U) (h + h') (c + c') := by
  induction hf with
  | done ht => exact done (ht.prod hu)
  | cons ht hb hr hh hc _ ih =>
    exact cons (ht.prod hu) hb ((res_assoc' _ _ _).trans (hr.prod (res_refl _)))
      (by rw [← add_assoc]; exact add_le_add hh le_rfl)
      (by rw [← add_assoc]; exact add_le_add hc le_rfl) ih

theorem preload (w : Works p Y) (hg : ∀ s < depth L, ∃ b, Good p Y ch s b)
    (hs : s ≤ depth L) :
    ∃ (I : Shape) (T : I.Idx → ℂ),
      Funded p Y ch s T (((depth L : ℝ) - s) * p.light) I.gather ∧
      Starts L T (((depth L : ℝ) - s) * p.light) (((depth L : ℝ) - s) * fee L) := by
  induction hs using Nat.decreasingInduction with
  | self =>
    simp only [sub_self, zero_mul]
    exact ⟨unitFmt, one, by rw [gather_unit]; exact done (Passive.unit L), Starts.unit L⟩
  | of_succ s hs ih =>
    obtain ⟨I, F, hf, hi⟩ := ih
    obtain ⟨b, hb⟩ := hg s hs
    have pass := (w.bundle b hb.1).prod hf.passive
    have start : Starts L (b.tensor p Y) p.light (fee L) := w.bundleStart b hb.1
    have step (a : ℝ) :
        ((depth L : ℝ) - s) * a = a + ((depth L : ℝ) - (s+1 : ℕ)) * a := by
      push_cast
      ring
    refine ⟨_, tmul (b.tensor p Y) F, ?_, ?_⟩
    · rw [gather_prod start.nonempty hi.nonempty, step]
      exact cons pass hb (res_refl _) le_rfl le_rfl hf
    · rw [step p.light, step (fee L)]
      exact start.prod hi

end Funded

/-! ## Inventory -/

namespace Pool

variable (r : Ready p) (w : Works p Y)

include w in
theorem first_mem {t : I.Idx → ℂ} {h c : ℝ} (hf : Funded p Y ch 0 t h c)
    (hh : h ≤ store p) (hc : (scalarShape p 0).gather + c ≤ goal L O 0)
    {x} {v : O.Idx → ℂ} (hv : Res (tmul (eval x ∘ scalar p 0) t) v) :
    v ∈ first p Y ch O := by
  obtain ⟨q, rfl⟩ := hv
  let T := act (C ∘ q) (tmul (scalar p 0) (C ∘ t))
  have lim i : Limited p (scalar p 0 i) := fun d hd =>
    neg_le_neg ((w.controlled 0 (Nat.zero_le _)).mass i d hd)
  refine ⟨T, ⟨_, t, _, _, hf, hh, hc, 0, T, Cash.zero, ⟨_,rfl⟩, (zero_add _).symm⟩,
    fun z => ?_, x, funext fun z => ?_⟩
  · refine High.sum fun i _ => ?_
    rw [← map_kernel]
    exact ((lim _).mul_C _).mul_C _
  · refine (map_act ..).trans ?_
    rw [map_tmul]
    simp [Function.comp_def]

include r w in
theorem launch (hg : ∀ s < depth L, ∃ b, Good p Y ch s b) :
    ∃ (O : Shape), Fits O (cap p) ∧
      ∃ v : O.Idx → ℂ, Full L v ∧ v ∈ closure (first p Y ch O) := by
  obtain ⟨I,t,hf,hi⟩ := Funded.preload w hg (Nat.zero_le _)
  rw [Nat.cast_zero, sub_zero] at hf hi
  obtain ⟨x,hx⟩ := w.scalarStart
  obtain ⟨K,cat,c,hcat,O,v,hfit,hfull,hcost,hdeg⟩ := hx.prod hi
  refine ⟨O, Fits.mono hfit ?_, v, hfull, ?_⟩
  · have hb := r.space 0 (Nat.zero_le _)
    simp only [room, store, Nat.cast_zero] at hb
    linarith only [hb, p.light_pos, mul_nonneg (Nat.cast_nonneg (depth L)) p.light_pos.le]
  · refine closure_mono ?_ hdeg
    intro y hy
    refine first_mem w (hf.prod hcat) ?_ ?_ (x := x) ((res_assoc' _ _ _).trans hy)
    · exact le_of_eq (by unfold store; ring)
    · rw [gather_prod hx.nonempty hi.nonempty] at hcost
      rw [goal, Nat.cast_zero, zero_mul]
      linarith only [hcost, r.depthFee]

section

/-! ### Step with earmarked bundle -/

variable {F : J.Idx → ℂ} {h c : ℝ} {b : Bundle}
    (hf : Funded p Y ch (s+1) F h c)
    (hh : p.light + h ≤ store p)
    (hc : (scalarShape p 0).gather + ((b.shape p Y).gather + c) ≤ goal L O s)

include r hf hh hc

/-- Cash in the thin output, adding the regular output to the
ongoing resources. -/
theorem post {e : n ↪ Lane L} {v Z}
    (hm : LowModel p s Y b e (ch.low v) Z)
    {T U : O.Idx → Pol L}
    (ht : Cash T (room p s) (goal L O s - R L))
    (hu : Res (tmul (wind e (ch.low v)⁻¹ ∘ Z) (C ∘ F)) U) :
    Pool p Y ch (s+1) (T + U) := by
  obtain ⟨reg, thin, rfl, ⟨_, f, pf, reg_res⟩, ⟨_, g, pg, thin_res⟩⟩ := hm
  obtain ⟨q, rfl⟩ := hu
  let W := (wind e (ch.low v)⁻¹).toRingHom
  let send z := act q (tmul (W ∘ z) (C ∘ F))
  change Pool _ _ _ _ (T + send (reg + thin))
  rw [show send (reg + thin) = send thin + send reg by
    rw [add_comm (send _)]
    funext
    simp only [send, act, tmul, Function.comp_apply, Pi.add_apply, map_add, add_mul,
      Finset.sum_add_distrib], ← add_assoc]
  have WC {A : Type} (u : A → ℂ) : W ∘ (C ∘ u) = C ∘ u :=
    funext fun _ => pump_C ..
  have hsend z : Res (tmul (W ∘ z) (C ∘ F)) (send z) := ⟨q, rfl⟩
  -- Thin existential output
  have rt : Res (C ∘ tmul g F) (send thin) := by
    have ht := thin_res.map W
    rw [WC] at ht
    rw [map_tmul]
    exact (ht.prod (res_refl _)).trans (hsend _)
  have cash := Cash.of_passive (pg.prod hf.passive) rt
  -- Assemble
  refine ⟨_, _, _, _, hf.prod pf, by rwa [add_comm], ?_, _, _, ht.add cash ?_ ?_ ?_, ?_, rfl⟩
  · rw [goal_succ, fee, regularCost]
    linarith only [hc]
  · simp [room, add_assoc]
  · unfold room
    push_cast
    linarith only [hh, Nat.cast_nonneg (α := ℝ) s]
  · rw [goal_succ, ← le_sub_iff_add_le, thinCost, scalarShape_gather]
    exact max_le (by linarith only [r.feePays]) (by linarith only [r.feePays, hc])
  · have hr := reg_res.map W
    rw [map_tmul, WC, show W ∘ (pump e (fun _ => ch.low v) ∘ scalar p (s+1)) =
      scalar p (s+1) from funext fun x => unwind e (ch.unit v) (scalar p (s+1) x)] at hr
    rw [map_tmul]
    exact (((res_refl _).prod (res_comm _ _)).trans (res_assoc' _ _ _)).trans
      ((hr.prod (res_refl _)).trans (hsend _))

include w in
theorem harness (hs : s < depth L) (b_ok : Good p Y ch s b) :
    Harness p ch (Pool (O := O) p Y ch (s+1)) (stock p s Y b) F (room p s)
      (goal L O s - R L) c
      ((scalarShape p s).gather - 0.85 * R L + (b.shape p Y).gather) := by
  have pb := w.bundle b b_ok.1
  have hl := store_lower p
  have hs' := room_lower p s
  have := p.light_pos
  have hroom : p.light + p.light ≤ room p s := (add_le_add hl hl).trans hs'
  have tiny {t : (scalarShape p s).Idx → Pol L} (ht : Controlled p t) z :
      Tiny (tmul t (C ∘ b.tensor p Y) z) (room p s) := by
    have hb i : Tiny (t i) p.light :=
      ⟨ht.norm i, show t i ∈ coeffsSubring _ ⊥ by rw [coeffsSubring_bot]; exact ht.integer i⟩
    exact ((hb _).mul (tiny_passive pb _).const).mono hroom
  refine {
    hpos := (by positivity : 0 ≤ p.light + p.light).trans hroom
    room := r.space _ hs.le
    cost := ?_
    buffer := sub_nonneg.mp ((show 0 ≤ lam L ^ 4 * p.N by positivity).trans r.height)
    passive := hf.passive.mono (by linarith only [p.light_pos, hl, hs', hh]) le_rfl
    size := ((Fits.prod (w.card s hs.le)) pb.fits).mono hroom
    tiny := tiny (w.controlled s hs.le)
    cut := ?_
    rule := ?_
  }
  · have hc' : s * fee L ≤ 0.01 * R L :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs.le)
        (by unfold fee; positivity)).trans r.depthFee
    rw [scalarShape_gather, ← le_sub_iff_add_le]
    unfold goal at hc ⊢
    apply max_le <;> linarith only [hc', hc, r.currency]
  · intro t ht
    obtain ⟨trim, htrim, hd, hp⟩ := w.finish _ hs.le t ht
    refine ⟨_, tiny htrim, fun i => ?_, fun x => ?_⟩
    · rw [stock, tmul, tmul, ← sub_mul]
      apply High.mul_C
      exact hd _
    · rw [map_tmul, show eval x ∘ (C ∘ b.tensor p Y) = b.tensor p Y from funext fun _ => eval_C _]
      exact (hp x).prod pb.price
  · intro e
    exact ⟨_, Boost.Deform.weaken (b_ok.2 e) r.height r.precision,
      fun _ _ hm _ ht _ hu => post r hf hh hc hm ht hu⟩

end

include r w in
theorem runs (hg : ∀ s < depth L, ∃ b, Good p Y ch s b) :
    Runs p ch := by
  obtain ⟨O,hfit,hlaunch⟩ := launch r w hg
  refine ⟨O, Pool p Y ch, hfit, hlaunch, ?_⟩
  rintro s hs _ ⟨_, t, h, c, hf, hh, hc, T, U, ht, hu, rfl⟩
  cases hf with
  | done => exact (lt_irrefl _ hs).elim
  | cons _ b_ok hr hh' hc' hf =>
    apply (harness r w hf (hh'.trans hh) ((add_le_add le_rfl hc').trans hc) hs b_ok).makes ht
    have hpre := hr.map (C (σ := Vars L))
    rw [map_tmul] at hpre
    exact (res_assoc _ _ _).trans (((res_refl _).prod hpre).trans hu)

end Pool

theorem runs [Seed.Results]
    (hb : AdmitsBridge Y ch.views ch.high ch.low) :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, Runs p ch := by
  filter_upwards [hb, ready, Seed.Results.works Y] with L hb hr hw
  filter_upwards [hb, hr, hw] with p hb hr hw
  exact Pool.runs hr hw hb

end OAI.NumberTheory.Transcendence.CurvePeriods.Descent

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Descent

theorem KeyFromBridge.assemblyStep [Tensor.Dual.Multiplicity]
    [Boost.Results] [Seed.Results] : KeyFromBridge := by
  intro K _ _ n _ _ i cmp S D H L hH hL Y _ hb
  exact obstruction D hH hL (runs hb)

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Jets_SlabPeak
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # An integer-valued peak polynomial

Ingredient in multivariate slab interpolation for P6. We construct a low-degree
integer-valued polynomial on the interval `[-D,D]` which
* kills `0 < |z| ≤ cD`, and
* is exponentially small for `|z| ≥ αD`,
with controlled size everywhere.

Degree is used only for vanishing high-order finite differences, so we work
directly with functions and bound their degrees in that sense.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Slab

open Real (exp)
open fwdDiff

section degree

variable {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]

namespace Degree

variable {f g : G → ℤ} {h : G} {d e : ℝ}

lemma mono (hf : Degree f h d) (hle : d ≤ e) : Degree f h e :=
  fun n hn => hf n (hle.trans_lt hn)

lemma comp (hf : Degree f h d) (p : H → G) (k : H) (hk : ∀ x, p (x+k) = p x + h) :
    Degree (fun x => f (p x)) k d := by
  have t : Function.Semiconj (fun m : G → ℤ => fun x => m (p x)) Δ_[h] Δ_[k] := by
    intro m
    ext x
    simp [fwdDiff, hk]
  intro n hn
  rw [← t.iterate_right, hf n hn]
  rfl

lemma shift (hf : Degree f h d) (z : G) :
    Degree (fun x => f (x + z)) h d :=
  hf.comp _ _ fun _ => add_right_comm ..

lemma diff (hf : Degree f h d) : Degree (Δ_[h] f) h (d-1) := by
  intro n hn
  rw [← Function.iterate_succ_apply]
  apply hf
  push_cast
  linarith

lemma zero (h : G) (d : ℝ) : Degree (0 : G → ℤ) h d := by
  intro n _
  rw [← fwdDiff_aux.coe_fwdDiffₗ_pow, map_zero]

lemma invariant (f : G → ℤ) (h : G) (hf : ∀ x, f (x+h) = f x) : Degree f h 0 := by
  have e : Δ_[h] f = 0 := by ext; simp [fwdDiff, hf]
  rintro (_|n) hn
  · simp at hn
  · rw [Function.iterate_succ_apply, e]
    exact zero h (-1) n (by linarith)

lemma smul (hf : Degree f h d) (a : ℤ) : Degree (a • f) h d := by
  intro n hn
  rw [fwdDiff_iter_const_smul, hf n hn, smul_zero]

lemma sum {ι : Type*} (s : Finset ι) (a : ι → G → ℤ)
    (ha : ∀ i ∈ s, Degree (a i) h d) : Degree (∑ i ∈ s, a i) h d := by
  intro n hn
  rw [fwdDiff_iter_finsetSum]
  exact Finset.sum_eq_zero fun i hi => ha i hi n hn

lemma mul (hf : Degree f h d) (hg : Degree g h e) : Degree (f * g) h (d+e) := by
  intro n
  induction n generalizing d e f g with
  | zero =>
    intro hn
    push_cast at hn
    have : d < 0 ∨ e < 0 := by contrapose! hn; linarith
    rw [Function.iterate_zero_apply]
    rcases this with hd|he
    · rw [show f = 0 from hf 0 (by simpa), zero_mul]
    · rw [show g = 0 from hg 0 (by simpa), mul_zero]
  | succ n ih =>
    intro hn
    have : Δ_[h] (f * g) = (fun x => f (x+h)) * Δ_[h] g + Δ_[h] f * g := by
      ext
      simp only [fwdDiff, Pi.add_apply, Pi.mul_apply]
      ring
    push_cast at hn
    rw [Function.iterate_succ_apply, this, fwdDiff_iter_add,
      ih (hf.shift h) hg.diff (by linarith), ih hf.diff hg (by linarith), add_zero]

end Degree

end degree

private lemma degree_bump (a : ℤ) (k : ℕ) : Degree (bump a k) 1 (2*k) := by
  have h (k : ℕ) : Degree (fun z : ℤ => Ring.choose z k) 1 k := by
    induction k with
    | zero =>
      simp only [Ring.choose_zero_right, Nat.cast_zero]
      exact Degree.invariant _ _ fun _ => rfl
    | succ k ih =>
      rintro (_|n) hn
      · simp at hn <;> linarith
      · have e : Δ_[1] (fun z : ℤ => Ring.choose z (k+1)) =
            fun z => Ring.choose z k := by
          ext z
          simp [fwdDiff, Ring.choose_succ_succ]
        rw [Function.iterate_succ_apply, e]
        exact ih n (by simpa using hn)
  rw [two_mul]
  refine ((h k).shift a).mul ?_
  simp_rw [Ring.choose_neg, sub_eq_add_neg, add_assoc]
  exact ((h k).shift _).smul _


private lemma nat_choose_bound (n k : ℕ) {t : ℝ} (ht : 0 < t) :
    (n.choose k : ℝ) ≤ exp (t * n + (1/t) * k) := by
  by_cases h : n < k
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero]
    positivity
  have b : t ^ k * (n.choose k : ℝ) ≤ (t+1)^n := by
    rw [add_pow]
    simpa using Finset.single_le_sum (f := fun i => t ^ i * 1^(n-i) * (n.choose i : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (show k < n+1 by omega))
  calc
    _ = (t ^ k * (n.choose k : ℝ)) * (1/t)^k := by rw [div_pow, one_pow]; field_simp
    _ ≤ (exp t)^n * (exp (1/t))^k := by
      gcongr
      · exact b.trans (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _)
      · linarith [Real.add_one_le_exp (1/t)]
    _ = _ := by rw [Real.exp_add, mul_comm t, mul_comm (1/t), Real.exp_nat_mul, Real.exp_nat_mul]

private lemma choose_norm_of_nonneg (z : ℤ) (k : ℕ) (hz : 0 ≤ z) :
    ‖Ring.choose z k‖ = z.toNat.choose k := by
  nth_rw 1 [← Int.toNat_of_nonneg hz]
  rw [Ring.choose_natCast]
  simp

private lemma choose_bound (z : ℤ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖Ring.choose z k‖ ≤ exp (t * (‖z‖+k) + (1/t) * k) := by
  by_cases hz : 0 ≤ z
  · rw [choose_norm_of_nonneg z k hz]
    refine (nat_choose_bound _ _ ht).trans ?_
    gcongr
    have e := Int.toNat_of_nonneg hz
    rify at e
    rw [e, Int.norm_eq_abs]
    exact (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
  · have hu (u : ℤˣ) (x : ℤ) : ‖u • x‖ = ‖x‖ := by
      rcases Int.units_eq_one_or u with rfl|rfl <;> simp
    nth_rw 1 [← neg_neg z]
    have hz' : 0 ≤ -z + k - 1 := by omega
    rw [Ring.choose_neg, hu, choose_norm_of_nonneg _ _ hz']
    refine (nat_choose_bound _ _ ht).trans ?_
    gcongr
    have e := Int.toNat_of_nonneg hz'
    rify at e
    rw [e, Int.norm_eq_abs]
    linarith [neg_le_abs (z : ℝ)]

private lemma bump_bound (a : ℤ) (k : ℕ) (z : ℤ) {D t : ℝ} (ht : 0 < t)
    (ha : ‖a‖ ≤ 4*D) (hk : (k : ℝ) ≤ D) (hz : ‖z‖ ≤ D) :
    ‖bump a k z‖ ≤ exp (12*t*D + 2*(1/t)*k) := by
  unfold bump
  rw [norm_mul]
  refine (mul_le_mul (choose_bound _ _ ht) (choose_bound _ _ ht)
    (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, norm_neg]
  have hc : (‖z+a‖+k) + (‖z + -a‖+k) ≤ 12*D := by
    linarith [norm_add_le z a, norm_add_le z (-a), norm_neg a]
  linarith only [mul_le_mul_of_nonneg_left hc ht.le]

private lemma desc_prod (z : ℤ) (k : ℕ) (hz : (k : ℤ) ≤ z) :
    (k.factorial : ℝ) * ‖Ring.choose z k‖ =
      ∏ i ∈ Finset.range k, ((z : ℝ) - i) := by
  rw [choose_norm_of_nonneg z k (by omega), ← Nat.cast_mul,
    ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
    Nat.cast_prod]
  refine Finset.prod_congr rfl ?_
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Nat.cast_sub (by omega)]
  congr 1
  exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ z by omega)

private lemma bump_decay {a z : ℤ} {k : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (hle : ‖z‖ + k ≤ (a : ℝ)) (hz : s*a ≤ ‖z‖) :
    ‖bump a k z‖ ≤ ‖bump a k 0‖ * exp (k * (-(s^2))) := by
  rw [Int.norm_eq_abs] at hle hz
  have ha : (k : ℤ) ≤ a := by rify; linarith [abs_nonneg (z : ℝ)]
  have hp : (k : ℤ) ≤ z+a := by rify; linarith [neg_le_abs (z : ℝ)]
  have hm : (k : ℤ) ≤ -(z + -a) := by rify; linarith [le_abs_self (z : ℝ)]
  have hf : (0 : ℝ) < k.factorial := by positivity
  apply le_of_mul_le_mul_left _ (mul_pos hf hf)
  simp only [bump, norm_mul, zero_add, neg_neg]
  rw [← mul_assoc _ _ (exp _)]
  rw [mul_mul_mul_comm (k.factorial : ℝ), desc_prod _ k hp, desc_prod _ k hm]
  rw [mul_mul_mul_comm (k.factorial : ℝ), desc_prod _ k ha]
  rw [Real.exp_nat_mul, show exp (-(s^2)) ^ k =
    ∏ _i ∈ Finset.range k, exp (-(s^2)) by simp]
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show (i : ℤ) ≤ z+a by omega)))
      (sub_nonneg.mpr (by exact_mod_cast (show (i : ℤ) ≤ -(z + -a) by omega)))
  · intro i hi
    rw [Finset.mem_range] at hi
    have ia : (i : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show (i : ℤ) ≤ a by omega)
    have le : (s*(a-i))^2 ≤ |(z : ℝ)|^2 := by
      apply pow_le_pow_left₀ (mul_nonneg hs (sub_nonneg.mpr ia))
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hs).trans hz
    rw [sq_abs] at le
    push_cast
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
      (mul_self_nonneg _))
    linarith only [le]

private lemma bump_kill (k : ℕ) (z : ℤ) (hz : ‖z‖ ≤ k) (hne : z ≠ 0) :
    bump k k z = 0 := by
  have hz' : -(k : ℤ) ≤ z ∧ z ≤ k := by
    rw [← abs_le]
    rw [Int.norm_eq_abs] at hz
    exact_mod_cast hz
  have zero (a : ℤ) (ha : 0 ≤ a) (hl : a < k) : Ring.choose a k = 0 := by
    rw [← Int.toNat_of_nonneg ha, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  unfold bump
  rcases lt_or_gt_of_ne hne with h|h
  · exact mul_eq_zero_of_left (zero _ (by omega) (by omega)) _
  · exact mul_eq_zero_of_right _ (zero _ (by omega) (by omega))

private lemma bump_at_zero (a k : ℕ) :
    bump a k 0 = (a.choose k : ℤ)^2 := by
  simp [bump, Ring.choose_natCast, sq]

theorem peak {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ c > (0 : ℝ), ∃ e > (0 : ℝ), ∃ B : ℝ, ∀ D : ℝ, B ≤ D →
      ∃ f : ℤ → ℤ, f 0 ≠ 0 ∧ Degree f 1 (δ*D) ∧
        (∀ z, ‖z‖ ≤ D → ‖f z‖ ≤ exp (28*D)) ∧
        (∀ z, ‖z‖ ≤ c*D → z ≠ 0 → f z = 0) ∧
        (∀ z, ‖z‖ ≤ D → α*D ≤ ‖z‖ → ‖f z‖ ≤ ‖f 0‖ * exp (-e*D)) := by
  let s := α/4
  have hs : 0 < s := by positivity
  let e := s^2 * δ / 32
  have he : 0 < e := by positivity
  let t := e/24
  have ht : 0 < t := by positivity
  let c := min (δ/8) (e*t/4)
  have hc : 0 < c := by positivity
  refine ⟨c, hc, e, he, max 1 (16/δ), ?_⟩
  intro D hD
  obtain ⟨hD1, hDδ⟩ := max_le_iff.mp hD
  have hD0 : 0 < D := by linarith only [hD1]
  rw [div_le_iff₀ hδ] at hDδ
  let a := ⌈2*D⌉₊
  have ha₁ : 2*D ≤ (a : ℝ) := Nat.le_ceil _
  have ha₂ : (a : ℝ) ≤ 4*D := by
    calc (a : ℝ) ≤ 2*D+1 := (Nat.ceil_lt_add_one (by positivity)).le
         _ ≤ _ := by linarith only [hD1]
  let k := ⌈δ*D/16⌉₊
  have hk₁ : δ*D/16 ≤ (k : ℝ) := Nat.le_ceil _
  have hk₂ : (k : ℝ) ≤ δ/8*D := by
    calc (k : ℝ) ≤ δ*D/16+1 := (Nat.ceil_lt_add_one (by positivity)).le
         _ ≤ _ := by linarith only [hDδ]
  let j := ⌊c*D⌋₊
  have hj₁ : (j : ℝ) ≤ c*D := Nat.floor_le (by positivity)
  have hj₂ : (j : ℝ) ≤ δ/8*D := hj₁.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hD0.le)
  have hdD : δ/8*D ≤ D := mul_le_of_le_one_left hD0.le (by linarith only [hδ1])
  have hk := hk₂.trans hdD
  have hj := hj₂.trans hdD
  have ha' : ‖(a : ℤ)‖ ≤ 4*D := by simpa using ha₂
  have hj' : ‖(j : ℤ)‖ ≤ 4*D := by simp; linarith only [hj, hD0]
  have hj0 : bump j j 0 = 1 := by simp [bump_at_zero]
  refine ⟨bump a k * bump j j, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Pi.mul_apply, hj0, mul_one, bump_at_zero]
    exact pow_ne_zero _ (by exact_mod_cast (Nat.choose_pos (show k ≤ a by rify; linarith only [hk, ha₁, hD0])).ne')
  · exact ((degree_bump _ _).mul (degree_bump _ _)).mono (by linarith only [hk₂, hj₂, hDδ])
  · intro z hz
    rw [Pi.mul_apply, norm_mul]
    refine (mul_le_mul (bump_bound _ _ _ zero_lt_one ha' hk hz)
      (bump_bound _ _ _ zero_lt_one hj' hj hz) (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hk, hj]
  · intro z hz hne
    have hz' : ‖z‖ ≤ j := by
      have : z.natAbs ≤ j := Nat.le_floor (by simpa [Int.norm_eq_abs] using hz)
      simpa [Int.norm_eq_abs] using (Nat.cast_le (α := ℝ)).mpr this
    rw [Pi.mul_apply, bump_kill j z hz' hne, mul_zero]
  · intro z hz hzα
    have hzs : s * ((a : ℤ) : ℝ) ≤ ‖z‖ := by
      push_cast
      calc
        _ ≤ s * (4*D) := by gcongr
        _ = α*D := by dsimp [s] <;> ring
        _ ≤ _ := hzα
    rw [Pi.mul_apply, Pi.mul_apply, hj0, mul_one, norm_mul]
    refine (mul_le_mul (bump_decay hs.le (by push_cast; linarith only [hz, hk, ha₁]) hzs)
      (bump_bound _ _ _ ht hj' hj hz) (by positivity) (by positivity)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    have kj : (j : ℝ) ≤ e*t/4*D :=
      hj₁.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hD0.le)
    have jcost : 2*(1/t)*j ≤ e*D/2 := by
      rw [show 2*(1/t)*j = (2*j)/t by ring, div_le_iff₀ ht]
      linarith only [kj]
    dsimp [t,e] at jcost ⊢
    linarith only [jcost, mul_le_mul_of_nonneg_right hk₁ (sq_nonneg s)]

end OAI.NumberTheory.Transcendence.CurvePeriods.Slab
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Jets_SlabExact
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exactification on a slab

An approximate peak detector gives exact interpolation by diagonal dominance,
but we need an integer-valued exact detector of controlled size. Instead
of interpolating on the whole slab, use translates and Siegel's lemma to
annihilate a shell. At two lexicographic extremes in the core where the resulting
function doesn't vanish, multiply its translates to get the required detector.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Slab

open Real (exp)

variable {m : ℕ}

variable {D : Fin m → ℝ} {c r s : ℝ} {x y : Fin m → ℤ}

lemma mem_slab : x ∈ slab D c r ↔ InBox D r x ∧ |level D x| ≤ r*c := by
  unfold slab
  rw [Finset.mem_filter, Finset.mem_Icc]
  apply and_congr_left'
  rw [Pi.le_def, Pi.le_def, ← forall_and]
  refine forall_congr' fun i => ?_
  rw [Pi.neg_apply, ← abs_le, Int.le_floor, Int.cast_abs, Int.norm_eq_abs]

lemma InBox.add (hx : InBox D r x) (hy : InBox D s y) :
    InBox D (r+s) (x+y) := by
  intro i
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hx i) (hy i))

lemma add_slab (hx : x ∈ slab D c r) (hy : y ∈ slab D c s) :
    x + y ∈ slab D c (r+s) := by
  rw [mem_slab] at hx hy ⊢
  refine ⟨hx.1.add hy.1, ?_⟩
  have : level D (x+y) = level D x + level D y := by
    simp [level, add_div, Finset.sum_add_distrib]
  rw [this, add_mul]
  exact (abs_add_le _ _).trans (add_le_add hx.2 hy.2)

lemma neg_slab (hx : x ∈ slab D c r) : -x ∈ slab D c r := by
  simpa [mem_slab, InBox, level, neg_div] using hx

lemma zero_slab (hD : ∀ i, 0 < D i) (hc : 0 < c) (hr : 0 < r) :
    (0 : Fin m → ℤ) ∈ slab D c r := by
  rw [mem_slab]
  constructor
  · intro i; simpa using (mul_pos hr (hD i)).le
  · simpa [level] using (mul_pos hr hc).le

lemma slab_card_ratio (D : Fin m → ℝ) (c : ℝ) :
    (slab D c 2).card ≤ 4^m * (slab D c 1).card := by
  let f : (Fin m → ℤ) → Fin m → Fin 4 :=
    fun x i => ⟨(x i % 4).toNat, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  calc
    _ ≤ ∑ _z : Fin m → Fin 4, (slab D c 1).card := ?_
    _ = _ := by simp
  refine Finset.sum_le_sum fun z _ => ?_
  let S := (slab D c 2).filter (fun x => f x = z)
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with hp | ⟨y, hy⟩
  · simp [hp]
  obtain ⟨hy', fy⟩ := Finset.mem_filter.mp hy
  let g (x : Fin m → ℤ) (i) := (x i - y i) / 4
  have eq (x) (hx : x ∈ S) (i) : (x + -y) i = 4 * g x i := by
    have := congrArg Fin.val (congrFun ((Finset.mem_filter.mp hx).2.trans fy.symm) i)
    simp only [f] at this
    simp only [Pi.add_apply, Pi.neg_apply, g]
    omega
  apply Finset.card_le_card_of_injOn g
  · intro x hx
    have H := mem_slab.mp (add_slab (Finset.mem_filter.mp hx).1 (neg_slab hy'))
    apply mem_slab.mpr
    constructor
    · intro i
      have h := H.1 i
      rw [eq x hx, norm_mul] at h
      norm_num [Int.norm_eq_abs] at h ⊢
      linarith only [h]
    · have e : level D (x + -y) = 4 * level D (g x) := by
        unfold level
        simp_rw [eq x hx, Int.cast_mul, Int.cast_ofNat, mul_div_assoc, Finset.mul_sum]
      have h := H.2
      rw [e, abs_mul] at h
      norm_num at h
      linarith only [h]
  · intro x hx x' hx' he
    ext i
    have h := eq x hx i
    rw [he, ← eq x' hx'] at h
    exact add_right_cancel h

lemma slab_card_le (hD : ∀ i, 0 < D i) (c : ℝ)
    {T : ℝ} (hT : ∀ i, D i ≤ T) :
    ((slab D c 2).card : ℝ) ≤ (4*T+1)^m := by
  unfold slab
  refine (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans ?_
  rw [Pi.card_Icc, Nat.cast_prod]
  rw [show (4*T+1)^m = ∏ _i : Fin m, (4*T+1) by simp]
  apply Finset.prod_le_prod (by intros; positivity)
  intro i _
  rw [Pi.neg_apply]
  let b := ⌊2 * D i⌋
  have h : 0 ≤ b := Int.floor_nonneg.mpr (mul_pos (by norm_num) (hD i)).le
  have e := Int.card_Icc_of_le (-b) b (by omega)
  rify at e
  change ((Finset.Icc (-b) b).card : ℝ) ≤ _
  have : (b : ℝ) ≤ 2 * D i := Int.floor_le _
  linarith [hT i]

section siegel

attribute [local instance] Matrix.seminormedAddCommGroup

private lemma short_kernel {I J : Type} [Fintype I] [Fintype J] (A : Matrix I J ℤ)
    {H R : ℝ} (hH : 0 ≤ H) (hR : 0 ≤ R)
    (hlt : Fintype.card I < Fintype.card J)
    (hratio : (Fintype.card I : ℝ) ≤ R * (Fintype.card J - Fintype.card I : ℝ))
    (hsize : (Fintype.card J : ℝ) ≤ exp H)
    (hA : ∀ i j, ‖A i j‖ ≤ exp H) :
    ∃ t : J → ℤ, t ≠ 0 ∧ A.mulVec t = 0 ∧ ∀ j, ‖t j‖ ≤ exp (2*H*R) := by
  by_cases hI : 0 < Fintype.card I
  · obtain ⟨t, hne, ht, hb⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hlt hI
    refine ⟨t, hne, ht, (pi_norm_le_iff_of_nonneg (by positivity)).mp (hb.trans ?_)⟩
    have ha : max 1 ‖A‖ ≤ exp H :=
      max_le (Real.one_le_exp hH) ((Matrix.norm_le_iff (by positivity)).mpr hA)
    have d : 0 < (Fintype.card J - Fintype.card I : ℝ) :=
      sub_pos.mpr (by exact_mod_cast hlt)
    rw [Real.exp_mul, two_mul, Real.exp_add]
    refine (Real.rpow_le_rpow (by positivity) (mul_le_mul hsize ha
      (by positivity) (by positivity)) (div_nonneg (by positivity) d.le)).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp hH) (Real.one_le_exp hH)) ((div_le_iff₀ d).mpr hratio)
  · have : IsEmpty I := Fintype.card_eq_zero_iff.mp (by omega)
    have : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    exact ⟨1, one_ne_zero, Subsingleton.elim .., by simp [Real.one_le_exp_iff] <;> positivity⟩

end siegel

private lemma diagonal {I : Type} [Fintype I] {t : I → ℤ} (ht : t ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (hcard : (Fintype.card I : ℝ) * ε < 1)
    (a : I → I → ℤ) (ha : ∀ i, a i i ≠ 0)
    (hoff : ∀ i j, i ≠ j → ‖a i j‖ ≤ ε * ‖a i i‖) :
    ∃ i, ∑ j, a i j * t j ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ := Function.ne_iff.mp ht
  obtain ⟨i, hi, hm⟩ := Finset.exists_max_image Finset.univ (fun j => ‖t j‖)
    ⟨z, Finset.mem_univ _⟩
  have hj : 0 < ‖t i‖ := (norm_pos_iff.mpr hz).trans_le (hm z (Finset.mem_univ _))
  refine ⟨i, fun hh => ?_⟩
  rw [← Finset.sum_erase_add _ _ hi, add_eq_zero_iff_neg_eq] at hh
  have h := calc
    ‖a i i * t i‖ = ‖∑ j ∈ Finset.univ.erase i, a i j * t j‖ := by rw [← hh, norm_neg]
    _ ≤ ∑ _j ∈ Finset.univ.erase i, ε * ‖a i i‖ * ‖t i‖ := by
      apply norm_sum_le_of_le
      intro j hj'
      obtain ⟨hne, hj''⟩ := Finset.mem_erase.mp hj'
      rw [norm_mul]
      exact mul_le_mul (hoff i j hne.symm) (hm j hj'') (by positivity) (by positivity)
    _ ≤ ∑ _j : I, ε * ‖a i i‖ * ‖t i‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..)
        (by intros; positivity)
    _ < ‖a i i * t i‖ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, norm_mul,
        ← mul_assoc, ← mul_assoc, mul_assoc _ ‖a i i‖]
      exact mul_lt_of_lt_one_left (mul_pos (norm_pos_iff.mpr (ha i)) hj) hcard
  exact lt_irrefl _ h

private lemma finish {δ M : ℝ} {f : (Fin m → ℤ) → ℤ}
    (hne : ∃ x ∈ slab D c 2, f x ≠ 0)
    (hcore : ∀ x ∈ slab D c 2, f x ≠ 0 → x ∈ slab D c 1)
    (hdeg : ∀ i, Degree f (Pi.single i 1) (δ/2 * D i))
    (hb : ∀ x, InBox D 2 x → ‖f x‖ ≤ exp M) :
    ∃ g, Detects D c δ (M+M) g := by
  let support := (slab D c 2).filter (fun x => f x ≠ 0)
  have hs : support.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, Finset.mem_filter.mpr hx⟩
  obtain ⟨u, hu, hu'⟩ := Finset.exists_min_image support toLex hs
  obtain ⟨v, hv, hv'⟩ := Finset.exists_max_image support toLex hs
  obtain ⟨hu, hfu⟩ := Finset.mem_filter.mp hu
  obtain ⟨hv, hfv⟩ := Finset.mem_filter.mp hv
  have hu1 := hcore u hu hfu
  have hv1 := hcore v hv hfv
  refine ⟨fun x => f (x+u) * f (x+v), ?_, ?_, ?_, ?_⟩
  · simpa using mul_ne_zero hfu hfv
  · intro i
    rw [show δ * D i = δ/2 * D i + δ/2 * D i by ring]
    exact ((hdeg i).shift u).mul ((hdeg i).shift v)
  · intro x hx
    rw [norm_mul, Real.exp_add]
    exact mul_le_mul (hb _ (by simpa only [one_add_one_eq_two] using hx.add (mem_slab.mp hu1).1))
      (hb _ (by simpa only [one_add_one_eq_two] using hx.add (mem_slab.mp hv1).1))
      (by positivity) (by positivity)
  · intro x hx hx0
    rw [mul_eq_zero]
    by_contra! h
    have h₁ := hu' (x+u) (Finset.mem_filter.mpr ⟨by simpa only [one_add_one_eq_two] using add_slab hx hu1, h.1⟩)
    have h₂ := hv' (x+v) (Finset.mem_filter.mpr ⟨by simpa only [one_add_one_eq_two] using add_slab hx hv1, h.2⟩)
    rw [toLex_add, le_add_iff_nonneg_left] at h₁
    rw [toLex_add, add_le_iff_nonpos_left] at h₂
    exact hx0 (toLex.injective (h₂.antisymm h₁))

theorem exactify {δ H ε : ℝ} {p : (Fin m → ℤ) → ℤ}
    (hD : ∀ i, 0 < D i) (hc : 0 < c) (hH : 0 ≤ H) (hε : 0 < ε)
    (hsize : ((slab D c 2).card : ℝ) ≤ exp H)
    (hsmall : ((slab D c 2).card : ℝ) * ε < 1)
    (hne : p 0 ≠ 0)
    (hdeg : ∀ i, Degree p (Pi.single i 1) (δ/2 * D i))
    (hb : ∀ x, InBox D 4 x → ‖p x‖ ≤ exp H)
    (hoff : ∀ x ∈ slab D c 4, x ≠ 0 → ‖p x‖ ≤ ε * ‖p 0‖) :
    ∃ f, Detects D c δ ((4+4*4^m)*H) f := by
  let S := slab D c 2
  let T := slab D c 1
  have ht0 : 0 ∈ T := zero_slab hD hc (by norm_num)
  have hst : T ⊆ S := by
    intro x hx
    simpa only [add_zero, one_add_one_eq_two] using add_slab hx ht0
  let U := S \ T
  have card : Fintype.card U + T.card = Fintype.card S := by
    simp only [U, Fintype.card_coe]
    rw [Finset.card_sdiff_of_subset hst, Nat.sub_add_cancel (Finset.card_le_card hst)]
  have lt : Fintype.card U < Fintype.card S := by
    have : 0 < T.card := Finset.card_pos.mpr ⟨_, ht0⟩
    omega
  have ratio : (Fintype.card U : ℝ) ≤ 4^m * (Fintype.card S - Fintype.card U : ℝ) := by
    have e : (Fintype.card S - Fintype.card U : ℝ) = T.card := by
      rify at card
      linarith only [card]
    rw [e]
    exact_mod_cast lt.le.trans (by rw [Fintype.card_coe]; exact slab_card_ratio D c)
  have size : (Fintype.card S : ℝ) ≤ exp H := by rwa [Fintype.card_coe]
  let shift (y : S) (x : Fin m → ℤ) := p (x + -y.val)
  have sub {x y} (hx : x ∈ S) (hy : y ∈ S) : x + -y ∈ slab D c 4 := by
    simpa only [show (2 : ℝ)+2=4 by norm_num] using add_slab hx (neg_slab hy)
  obtain ⟨t, ht, ht0', htb⟩ := short_kernel
    (Matrix.of fun x : U => fun y : S => shift y x.val)
    hH (by positivity) lt ratio size
    (fun x y => hb _ (mem_slab.mp (sub (Finset.mem_sdiff.mp x.property).1 y.property)).1)
  let f := ∑ y : S, t y • shift y
  have hf (x) : f x = ∑ y : S, shift y x * t y := by
    simp [f, mul_comm]
  rw [show (4+4*4^m)*H = (2*H+2*H*4^m) + (2*H+2*H*4^m) by ring]
  apply finish (f := f)
  · obtain ⟨i, hi⟩ := diagonal ht hε (by rwa [Fintype.card_coe]) (fun i j => shift j i.val)
      (by intro i; simpa [shift]) (by
        intro i j hij
        have ne : i.val + -j.val ≠ 0 := fun e =>
          hij (Subtype.ext (sub_eq_zero.mp e))
        simpa [shift] using hoff _ (sub i.property j.property) ne)
    exact ⟨i.val, i.property, by rwa [hf]⟩
  · intro x hx hn
    by_contra h
    rw [hf] at hn
    exact hn (congrFun ht0' ⟨x, Finset.mem_sdiff.mpr ⟨hx, h⟩⟩)
  · intro i
    exact Degree.sum _ _ fun y _ => ((hdeg i).shift _).smul _
  · intro x hx
    rw [hf]
    calc
      _ ≤ ∑ _y : S, exp H * exp (2*H*4^m) := by
        apply norm_sum_le_of_le
        intro y _
        have hy := (mem_slab.mp (neg_slab y.property)).1
        rw [norm_mul]
        exact mul_le_mul (hb _ (by
          simpa only [show (2 : ℝ)+2=4 by norm_num] using hx.add hy))
          (htb _) (by positivity) (by positivity)
      _ ≤ exp H * (exp H * exp (2*H*4^m)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right size (by positivity)
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-! ## Induction on dimension -/

lemma Detects.mono {δ δ' M M' : ℝ} {f : (Fin m → ℤ) → ℤ}
    (hf : Detects D c δ M f) (hD : ∀ i, 0 < D i)
    (hδ : δ ≤ δ') (hM : M ≤ M') : Detects D c δ' M' f :=
  ⟨hf.1, fun i => (hf.2.1 i).mono (mul_le_mul_of_nonneg_right hδ (hD i).le),
    fun x hx => (hf.2.2.1 x hx).trans (Real.exp_le_exp.mpr hM), hf.2.2.2⟩

private lemma combine {δ e β γ : ℝ} (he : 0 < e)
    (hβ : 0 < β) (hγ : 0 < γ) (D : Fin (m+1) → ℝ)
    (hD : ∀ i, 0 < D i) (hmax : ∀ i, D i ≤ D 0)
    (hcard : (4*D 0+1)^(m+1) < exp (e * D 0))
    {q : (Fin m → ℤ) → ℤ}
    (hq : Detects (fun i => 4 * D i.succ) β (δ/8) (e * D 0) q)
    {p : ℤ → ℤ}
    (hp0 : p 0 ≠ 0) (hpdeg : Degree p 1 (δ/8 * (4*D 0)))
    (hpb : ∀ z, ‖z‖ ≤ 4*D 0 → ‖p z‖ ≤ exp (28*(4*D 0)))
    (hpkill : ∀ z, ‖z‖ ≤ γ*(4*D 0) → z ≠ 0 → p z = 0)
    (hpdecay : ∀ z, ‖z‖ ≤ 4*D 0 → β/2 * (4*D 0) ≤ ‖z‖ →
      ‖p z‖ ≤ ‖p 0‖ * exp (-e*(4*D 0))) :
    ∃ f, Detects D (min γ (β/2)) δ ((4+4*4^(m+1)) * ((112+e)*D 0)) f := by
  let tail (x : Fin (m+1) → ℤ) (i : Fin m) := x i.succ
  let c := min γ (β/2)
  have hc : 0 < c := by positivity
  have hD0 := hD 0
  have htb (x) (hx : InBox D 4 x) :
      InBox (fun i => 4 * D i.succ) 1 (tail x) := by
    intro i
    simpa using hx i.succ
  have hsmall := (slab_card_le hD c hmax).trans_lt hcard
  refine exactify (p := fun x => p (x 0) * q (tail x)) (ε := exp (-(e * D 0)))
    hD hc (by positivity) (by positivity)
    (hsmall.le.trans (Real.exp_le_exp.mpr (by linarith only [hD0])))
    ?_ (mul_ne_zero hp0 hq.1) ?_ ?_ ?_
  · rwa [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (by positivity)]
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [show δ/2 * D 0 = δ/8 * (4 * D 0) + 0 by ring]
      refine (hpdeg.comp (fun x : Fin (m+1) → ℤ => x 0) (Pi.single 0 1) (by simp)).mul
        (Degree.invariant _ _ ?_)
      intro x
      congr 1
      ext i
      simp [tail]
    · rw [show δ/2 * D j.succ = 0 + δ/8 * (4 * D j.succ) by ring]
      refine (Degree.invariant _ _ ?_).mul ((hq.2.1 j).comp tail _ ?_)
      · intro x
        simp
      · intro x
        ext i
        simp [tail, Pi.single_apply]
  · intro x hx
    rw [norm_mul]
    refine (mul_le_mul (hpb _ (hx 0)) (hq.2.2.1 _ (htb x hx))
      (by positivity) (by positivity)).trans ?_
    rw [← Real.exp_add]
    exact le_of_eq (by congr 1; ring)
  · intro x hx hx0
    obtain ⟨hxbox, hxl⟩ := mem_slab.mp hx
    rw [norm_mul, Pi.zero_apply, show tail 0 = 0 from rfl, norm_mul]
    by_cases hfar : β/2 * (4*D 0) ≤ ‖x 0‖
    · refine (mul_le_mul (hpdecay _ (hxbox 0) hfar) (hq.2.2.1 _ (htb x hxbox))
        (by positivity) (by positivity)).trans ?_
      rw [mul_assoc, ← Real.exp_add, mul_comm ‖p 0‖]
      apply mul_le_mul
      · apply Real.exp_le_exp.mpr
        linarith only [mul_pos he hD0]
      · apply le_mul_of_one_le_right (norm_nonneg _)
        rw [Int.norm_eq_abs]
        exact_mod_cast (show (1 : ℤ) ≤ |q 0| by have := abs_pos.mpr hq.1; omega)
      · positivity
      · positivity
    · have leq : level D x = (x 0 : ℝ) / D 0 +
          4 * level (fun i => 4 * D i.succ) (tail x) := by
        unfold level tail
        rw [Fin.sum_univ_succ, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        ring
      rw [leq] at hxl
      by_cases ht0 : tail x = 0
      · have hx00 : x 0 ≠ 0 := by
          intro he'
          apply hx0
          ext i
          exact Fin.cases he' (fun j => congrFun ht0 j) i
        have hz : ‖x 0‖ ≤ γ * (4*D 0) := by
          rw [ht0, show level _ 0 = 0 by simp [level], mul_zero, add_zero,
            abs_div, abs_of_pos hD0, div_le_iff₀ hD0] at hxl
          rw [Int.norm_eq_abs]
          exact hxl.trans (by
            rw [← mul_assoc γ, mul_comm γ]
            gcongr
            exact min_le_left ..)
        rw [hpkill _ hz hx00, norm_zero, zero_mul]
        positivity
      · have zle : |(x 0 : ℝ) / D 0| ≤ β/2*4 := by
          rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0, mul_assoc, ← Int.norm_eq_abs]
          exact (lt_of_not_ge hfar).le
        rw [abs_le] at zle hxl
        have hmem : tail x ∈ slab (fun i => 4 * D i.succ) β 1 := by
          refine mem_slab.mpr ⟨htb x hxbox, abs_le.mpr ?_⟩
          have : c ≤ β/2 := min_le_right _ _
          constructor <;> linarith only [this, hxl, zle]
        rw [hq.2.2.2 _ hmem ht0, norm_zero, mul_zero]
        positivity

open Filter in
lemma eventually_poly_lt_exp (m : ℕ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ x : ℝ in atTop, (4*x+1)^m < exp (e*x) := by
  have t : Tendsto (fun x => (5*x)^m * exp (-(e*x))) atTop (nhds 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
      (tendsto_id.const_mul_atTop he)).const_mul ((5/e)^m)
    rw [mul_zero] at h
    refine h.congr (fun x => ?_)
    change (5/e)^m * ((e*x)^m * _) = _
    rw [← mul_assoc, ← mul_pow, ← mul_assoc (5/e), div_mul_cancel₀ _ he.ne']
    rfl
  filter_upwards [t.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with x hx hx1
  change (5*x)^m * _ < 1 at hx
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (by positivity)] at hx
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by linarith) (by linarith) _) hx

/-- Exact integer-valued peak on a thin slab, for widely separated lengths. -/
theorem detector (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ B ≥ (1 : ℝ),
      ∀ (D : Fin m → ℝ) (T : ℝ), 0 ≤ T → (∀ i, B ≤ D i) →
        (∀ i j, i < j → B * D j ≤ D i) → (∀ i, D i ≤ T) →
        ∃ f, Detects D c δ (C*T) f := by
  induction m generalizing δ with
  | zero =>
    refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, le_rfl, ?_⟩
    intro D T hT _ _ _
    exact ⟨fun _ => 1, one_ne_zero, fun i => Fin.elim0 i,
      fun _ _ => by simpa using Real.one_le_exp hT,
      fun x _ hx => (hx (Subsingleton.elim ..)).elim⟩
  | succ m ih =>
    have hδ' : 0 < δ/8 := by positivity
    have hδ1' : δ/8 ≤ 1 := by linarith
    obtain ⟨β, hβ, C, hC, B, hB, ih⟩ := ih hδ' hδ1'
    obtain ⟨γ, hγ, e, he, B₁, hpeak⟩ := peak (half_pos hβ) hδ' hδ1'
    obtain ⟨B₂, hcard⟩ := Filter.eventually_atTop.1 (eventually_poly_lt_exp (m+1) he)
    let L := max (max B B₁) (max B₂ (4*C/e))
    have hLB : B ≤ L := le_max_of_le_left (le_max_left ..)
    have hLB₁ : B₁ ≤ L := le_max_of_le_left (le_max_right ..)
    have hLB₂ : B₂ ≤ L := le_max_of_le_right (le_max_left ..)
    have hLC : 4*C/e ≤ L := le_max_of_le_right (le_max_right ..)
    have hL := hB.trans hLB
    refine ⟨min γ (β/2), by positivity,
      (4+4*4^(m+1))*(112+e), by positivity, L, hL, ?_⟩
    intro D T _ hD hr hDT
    have hp (i) : 0 < D i := zero_lt_one.trans_le (hL.trans (hD i))
    have hp₀ := hp 0
    have hmax (i) : D i ≤ D 0 := by
      rcases (Fin.zero_le i).eq_or_lt with h|h
      · rw [← h]
      · exact (le_mul_of_one_le_left (hp i).le hL).trans (hr _ _ h)
    let tailD (i : Fin m) := 4 * D i.succ
    have hqr (i j : Fin m) (h : i < j) : B * tailD j ≤ tailD i := by
      have r := (mul_le_mul_of_nonneg_right hLB (hp j.succ).le).trans
        (hr i.succ j.succ (by simpa))
      unfold tailD
      linarith only [r]
    have hqt (i : Fin m) : tailD i ≤ e * D 0 / C := by
      have r := (mul_le_mul_of_nonneg_right hLC (hp i.succ).le).trans
        (hr _ _ i.succ_pos)
      rw [div_mul_eq_mul_div, div_le_iff₀ he] at r
      unfold tailD
      rw [le_div_iff₀ hC]
      linarith only [r]
    obtain ⟨q, hq⟩ := ih tailD (e * D 0 / C) (by positivity)
      (fun i => by unfold tailD; linarith only [hLB, hD i.succ, hp i.succ]) hqr hqt
    rw [mul_div_cancel₀ _ hC.ne'] at hq
    obtain ⟨p, hp0, hpdeg, hpb, hpk, hpd⟩ :=
      hpeak (4*D 0) (by linarith only [hp₀, hD 0, hLB₁])
    obtain ⟨f, hf⟩ := combine he hβ hγ D hp hmax
      (hcard _ (hLB₂.trans (hD 0))) hq hp0 hpdeg hpb hpk hpd
    exact ⟨f, hf.mono hp le_rfl (by rw [← mul_assoc]; gcongr; exact hDT 0)⟩

end OAI.NumberTheory.Transcendence.CurvePeriods.Slab
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Jets_RestrictedOperator
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A restricted operator for the jet estimate

The operator multiplies coefficients diagonally by a polynomial in one
exponent from each sample, then restricts to a product of hyperplanes.
A finite-difference identity shows the output only depends on low jets.
On the other hand one particular tail coefficient of the output is
an explicit short sum; later a slab detector leaves one dominant term.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Jets

open MvPolynomial fwdDiff
open scoped Classical

variable {n Λ K : Type} {m : ℕ}

namespace Slice

variable (S : Slice n Λ)

local notation "Pol" => MvPolynomial (Λ × Fin m) K
local notation "Deg" => (Λ × Fin m →₀ ℕ)
local notation "Lattice" => (Fin m → ℤ)

section algebra
variable [Field K]

lemma eq_of_tail_last [Fintype n] {d e : Deg}
    (hsum : ∀ i, ∑ j : n, d (S.lane j, i) = ∑ j : n, e (S.lane j, i))
    (ht : S.tail d = S.tail e) (hz : S.last d = S.last e) :
    d = e := by
  ext ⟨l, i⟩
  have eq (a : Λ) (ha : a ≠ S.lane S.y) : d (a,i) = e (a,i) := by
    by_cases h : a = S.lane S.z
    · subst a
      simpa [last] using congrFun hz i
    · simpa [tail, Finsupp.filter_apply, h, ha] using DFunLike.congr_fun ht (a, i)
  by_cases h : l = S.lane S.y
  · subst l
    specialize hsum i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ S.y),
      ← Finset.sum_erase_add Finset.univ (fun j => e (S.lane j,i)) (Finset.mem_univ S.y)]
      at hsum
    rw [Finset.sum_congr rfl (fun j hj => eq (S.lane j)
      (S.lane.injective.ne (Finset.mem_erase.mp hj).1))] at hsum
    exact add_left_cancel hsum
  · exact eq _ h

/-! ## Diagonal operator -/

lemma coeff_diag (q : Lattice → ℤ) (p : Pol) (d : Deg) :
    coeff d (S.diag q p) = coeff d p * (q (S.last d) : K) :=
  coeff_diagFun ..

lemma diag_X_mul (q : Lattice → ℤ) (p : Pol) (j : n) (i : Fin m) :
    S.diag q (X (S.lane j, i) * p) =
      X (S.lane j, i) * S.diag q p +
        (if j = S.z then X (S.lane j, i) * S.diag (Δ_[Pi.single i 1] q) p else 0) := by
  ext d
  change coeff d (S.diag q (X (S.lane j, i) * p)) =
    coeff d (X (S.lane j, i) * S.diag q p +
      (if j = S.z then X (S.lane j, i) * S.diag (Δ_[Pi.single i 1] q) p else 0))
  by_cases h : (S.lane j, i) ∈ d.support
  · obtain ⟨d, rfl⟩ : ∃ e : Deg, d = Finsupp.single (S.lane j, i) 1 + e :=
      exists_add_of_le (Finsupp.single_le_iff.mpr
        (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h)))
    have hx (f : Pol) :
        coeff (Finsupp.single (S.lane j, i) 1 + d) (X (S.lane j, i) * f) = coeff d f :=
      coeff_X_mul d _ f
    rw [coeff_diag, hx, coeff_add_apply, hx, coeff_diag]
    by_cases hj : j = S.z
    · rw [ite_eq_left hj, hx, coeff_diag]
      have e : S.last (Finsupp.single (S.lane j, i) 1 + d) = S.last d + Pi.single i 1 := by
        ext k
        by_cases hk : i = k
        · simp [last, hj, hk, add_comm]
        · simp [last, Ne.symm hk]
      rw [e, fwdDiff, Int.cast_sub]
      ring
    · have e : S.last (Finsupp.single (S.lane j, i) 1 + d) = S.last d := by
        ext k
        simp [last, hj]
      rw [ite_eq_right hj, coeff_zero_apply, add_zero, e]
  · split <;> simp only [coeff_diag, coeff_X_mul_apply, h, ite_false, if_false, zero_mul,
      coeff_add_apply, add_zero]

variable [Fintype n]

lemma diag_form_mul (q : Lattice → ℤ) (p : Pol) (i : Fin m) (a : n → K) :
    S.diag q (S.form i a * p) =
      S.form i a * S.diag q p +
      a S.z • X (S.lane S.z, i) * S.diag (Δ_[Pi.single i 1] q) p := by
  simp [form, Finset.sum_mul, diag_X_mul, smul_add, smul_ite,
    Finset.sum_add_distrib]

/-! ## Restricting to tilted hyperplanes -/

lemma liftZ_constantCoeff (i : Fin m) (a : n → K) :
    constantCoeff (S.liftZ i a) = S.slope a := by
  simp [liftZ, smul_eq_C_mul, slope, apply_ite constantCoeff, Ne.symm S.ne]

lemma restrict_form (a : Fin m → n → K) (i : Fin m) (ha : a i S.z ≠ 0) :
    S.restrict a (S.form i (a i)) = 0 := by
  unfold restrict form
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ S.z)]
  simp only [map_add, map_sum, map_smul, bind₁_X_right, subst, S.lane.injective.eq_iff,
    ite_true, if_true, liftZ, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [ite_eq_right (Finset.mem_erase.mp hj).1, smul_smul, mul_neg, mul_div_cancel₀ _ ha, neg_smul,
    add_neg_cancel]

lemma op_kills (a : Fin m → n → K) (q : Lattice → ℤ) (p : Pol)
    (i : Fin m) (ha : a i S.z ≠ 0)
    (d : ℕ) (hd : Δ_[Pi.single i 1] ^[d] q = 0)
    (hp : S.form i (a i) ^ d ∣ p) :
    S.op a q p = 0 := by
  change S.restrict a (S.diag q p) = 0
  induction d generalizing q p with
  | zero =>
    change q = 0 at hd
    have eq : S.diag q p = 0 := by ext; simp [hd, coeff_diag]
    rw [eq, map_zero]
  | succ d ih =>
    obtain ⟨f, rfl⟩ := hp
    rw [pow_succ', mul_assoc, diag_form_mul, map_add, map_mul, restrict_form _ _ _ ha,
      zero_mul, zero_add, map_mul, ih _ _ hd (dvd_mul_right _ _), mul_zero]

variable [Fintype Λ]

lemma restrict_monomial (a : Fin m → n → K) (d : Deg) (c : K) :
    S.restrict a (monomial d c) =
      monomial (S.tail d) c * ∏ i, S.liftZ i (a i) ^ d (S.lane S.z, i) := by
  rw [restrict, bind₁_monomial, ← Finsupp.prod, Finsupp.prod_fintype _ _ (by simp),
    monomial_eq, Finsupp.prod_fintype _ _ (by simp), mul_assoc,
    Fintype.prod_prod_type_right, Fintype.prod_prod_type_right,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (S.lane S.z))]
  apply congrArg₂ (· * ·)
  · symm
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (S.lane S.z))]
    have hz : S.tail d (S.lane S.z, i) = 0 := by simp [tail]
    rw [hz, pow_zero, mul_one]
    refine Finset.prod_congr rfl fun l hl => ?_
    by_cases h : l = S.lane S.y <;>
      simp only [tail, Finsupp.filter_apply, Ne, (Finset.mem_erase.mp hl).1, subst] <;>
      simp [h]
  · simp [subst]

lemma coeff_op_minimal (a : Fin m → n → K) (q : Lattice → ℤ) (p : Pol) (t : Deg)
    (hmin : ∀ d ∈ p.support, S.tail d ≤ t → S.tail d = t) :
    coeff t (S.op a q p) =
      ∑ d ∈ p.support.filter (fun d => S.tail d = t),
        (coeff d p * (q (S.last d) : K)) * ∏ i, S.slope (a i) ^ d (S.lane S.z, i) := by
  change coeff t (S.restrict a (S.diagFun q p)) = _
  rw [diagFun, map_sum, coeff_sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [restrict_monomial]
  have coeffMul (s : Deg) (r : K) (f : Pol) :
      coeff t (monomial s r * f) = if s ≤ t then r * coeff (t - s) f else 0 :=
    coeff_monomial_mul' t s r f
  rw [coeffMul]
  by_cases h : S.tail d ≤ t
  · have hc (f : Pol) : constantCoeff f = coeff 0 f := congrFun constantCoeff_eq f
    rw [ite_eq_left h, ite_eq_left (hmin d hd h), hmin d hd h, tsub_self, ← hc, map_prod]
    simp_rw [map_pow, liftZ_constantCoeff]
  · rw [ite_eq_right h, ite_eq_right (ne_of_not_ge h).symm]

end algebra

/-! ## Large restricted coefficient -/

open Real (exp)

lemma last_sub_inBox {D : Fin m → ℝ} (hD : ∀ i, 0 < D i) {d e : Deg}
    (hd : Slab.level D (S.last d) ≤ 1) (he : Slab.level D (S.last e) ≤ 1) :
    Slab.InBox D 1 (S.last d - S.last e) := by
  have pos (b : Deg) (i) : (0 : ℝ) ≤ S.last b i := by simp [last]
  have le (b : Deg) (h : Slab.level D (S.last b) ≤ 1) (i) :
      (S.last b i : ℝ) ≤ 1 * D i := by
    rw [← div_le_iff₀ (hD i)]
    exact (Finset.single_le_sum (f := fun j => (S.last b j : ℝ) / D j)
      (fun j _ => div_nonneg (pos b j) (hD j).le) (Finset.mem_univ i)).trans h
  intro i
  rw [Int.norm_eq_abs, Pi.sub_apply, Int.cast_sub, abs_le]
  constructor <;> linarith only [le d hd i, le e he i, pos d i, pos e i]

variable [NormedField K]

lemma norm_intCast_le (z : ℤ) : ‖(z : K)‖ ≤ ‖z‖ := by
  simpa using norm_zsmul_le z (1 : K)

lemma IntegerBound.exp_le_norm (h : IntegerBound K) {z : ℤ} (hz : z ≠ 0)
    {A : ℝ} (hb : ‖z‖ ≤ exp A) : exp (-A) ≤ ‖(z : K)‖ := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  exact (h z hz).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

private lemma sum_large {ι : Type} (s : Finset ι) (f : ι → K) {x : ι} (hx : x ∈ s)
    {A L : ℝ} (hA : 1 ≤ A) (hcard : (s.card : ℝ) ≤ exp A)
    (hmain : exp (-2*A + L) ≤ ‖f x‖)
    (hoff : ∀ y ∈ s, y ≠ x → ‖f y‖ ≤ exp (-4*A + L)) :
    exp (-3*A + L) ≤ ‖∑ y ∈ s, f y‖ := by
  have hrest : ‖∑ y ∈ s.erase x, f y‖ ≤ exp (-3*A + L) := by
    refine (norm_sum_le_of_le _ (fun y hy =>
      hoff y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, show -3*A + L = A + (-4*A + L) by ring,
      Real.exp_add A]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card
      (Finset.erase_subset ..))).trans hcard) (by positivity)
  have hbig : 2 * exp (-3*A + L) ≤ ‖f x‖ := by
    refine le_trans ?_ hmain
    rw [show -2*A + L = A + (-3*A + L) by ring, Real.exp_add A]
    gcongr
    linarith only [hA, Real.add_one_le_exp A]
  have h := norm_sub_le (∑ y ∈ s, f y) (∑ y ∈ s.erase x, f y)
  have e := Finset.sum_erase_add s f hx
  rw [← e, add_sub_cancel_left] at h
  rw [e] at h
  linarith only [hrest, hbig, h]

lemma op_large [Fintype n] [Fintype Λ]
    (hint : IntegerBound K) {D : Fin m → ℝ} (hD : ∀ i, 0 < D i)
    {A L c δ : ℝ} (hA : 1 ≤ A) (hL : 0 ≤ L) (hsep : 6*A ≤ L*c)
    {r : Lattice → ℤ} (hr : Slab.Detects D c δ A r)
    (a : Fin m → n → K) (hslope : ∀ i, ‖S.slope (a i)‖ = exp (-L / D i))
    (p : Pol) (hne : p ≠ 0)
    (hsum : ∀ d ∈ p.support, ∀ e ∈ p.support,
      ∀ i, ∑ j, d (S.lane j, i) = ∑ j, e (S.lane j, i))
    (hlevel : ∀ d ∈ p.support, Slab.level D (S.last d) ≤ 1)
    (hcard : (p.support.card : ℝ) ≤ exp A)
    (hb : ∀ d, ∃ z : ℤ, coeff d p = z ∧ ‖z‖ ≤ exp A) :
    ∃ q : Lattice → ℤ, (∀ i, Slab.Degree q (Pi.single i 1) (δ * D i)) ∧
      (∀ d : Deg, Slab.level D (S.last d) ≤ 1 → ‖q (S.last d)‖ ≤ exp A) ∧
      ∃ t : Deg, exp (-3*A-L) ≤ ‖coeff t (S.op a q p)‖ := by
  -- A componentwise minimal tail. At this tail only exponents with
  -- exactly the same tail can contribute.
  obtain ⟨b, hbmem, hbt⟩ := p.support.exists_minimalFor S.tail
    (support_nonempty.mpr hne)
  let t := S.tail b
  let s := p.support.filter (fun d => S.tail d = t)
  let w (d : Deg) := Slab.level D (S.last d)
  obtain ⟨x, hx, hxmin⟩ := Finset.exists_min_image s w
    ⟨b, Finset.mem_filter.mpr ⟨hbmem, rfl⟩⟩
  obtain ⟨hxp, hxt⟩ := Finset.mem_filter.mp hx
  -- Center the detector at x; it kills terms of similar level.
  let q (z : Lattice) := r (z - S.last x)
  have hqb (d : Deg) (hd : w d ≤ 1) : ‖q (S.last d)‖ ≤ exp A :=
    hr.2.2.1 _ (S.last_sub_inBox hD hd (hlevel x hxp))
  refine ⟨q, fun i => (hr.2.1 i).shift (-S.last x), hqb, t, ?_⟩
  have wt (d : Deg) :
      ‖∏ i, S.slope (a i) ^ d (S.lane S.z, i)‖ = exp (-L * w d) := by
    simp only [norm_prod, norm_pow, hslope, ← Real.exp_nat_mul, ← Real.exp_sum]
    unfold w last Slab.level
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  rw [S.coeff_op_minimal a q p t (fun _ hd h => h.antisymm (hbt hd h))]
  refine (le_trans ?_ (sum_large s _ hx hA ((Nat.cast_le.mpr
    (Finset.card_filter_le ..)).trans hcard) (L := -L * w x) ?_ ?_))
  · have h : w x ≤ 1 := hlevel x hxp
    rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left h hL]
  · -- Nonzero integer coefficients, giving the lower bound.
    obtain ⟨z, hz, hzb⟩ := hb x
    rw [norm_mul, wt, norm_mul, hz, Real.exp_add (-2*A), show -2*A = -A + -A by ring,
      Real.exp_add (-A)]
    have hz0 : z ≠ 0 := by
      intro e
      rw [e, Int.cast_zero] at hz
      exact mem_support_iff.mp hxp hz
    have hq0 : q (S.last x) ≠ 0 := by simpa [q] using hr.1
    gcongr
    · exact hint.exp_le_norm hz0 hzb
    · exact hint.exp_le_norm hq0 (hqb x (hlevel x hxp))
  · intro y hy hyx
    obtain ⟨hyp, hyt⟩ := Finset.mem_filter.mp hy
    have hylevel := hlevel y hyp
    by_cases hclose : w y - w x ≤ c
    · have hk : q (S.last y) = 0 := by
        apply hr.2.2.2
        · refine Slab.mem_slab.mpr ⟨S.last_sub_inBox hD hylevel (hlevel x hxp), ?_⟩
          rw [show Slab.level D (S.last y - S.last x) = w y - w x by
            simp [Slab.level, w, sub_div, Finset.sum_sub_distrib]]
          rwa [abs_of_nonneg (sub_nonneg.mpr (hxmin y hy)), one_mul]
        · exact fun h => hyx (S.eq_of_tail_last (hsum y hyp x hxp)
            (hyt.trans hxt.symm) (sub_eq_zero.mp h))
      rw [hk, Int.cast_zero, mul_zero, zero_mul, norm_zero]
      positivity
    · -- Terms beyond the thin slab are tiny because of the tilt.
      obtain ⟨z, hz, hzb⟩ := hb y
      rw [norm_mul, wt, norm_mul, hz]
      calc
        _ ≤ exp A * exp A * exp (-L * w y) := by
          gcongr
          · exact (norm_intCast_le z).trans hzb
          · exact (norm_intCast_le _).trans (hqb y hylevel)
        _ ≤ _ := by
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          linarith only [hsep, mul_le_mul_of_nonneg_left (lt_of_not_ge hclose).le hL]

open Real (log)

/-- Quantifiers for convenience. `w` are sample scales, `G` is the total
degree budget after weighting by those scales. `u` and `v` are the lower
and upper tilt rates. The output exponent does not deteriorate as the
number of samples grows or `δ` shrinks. This uniformity is important for
boosting. -/
theorem large_restriction (hint : IntegerBound K) (m : ℕ)
    {u v δ : ℝ} (hu : 0 < u) (hv : 0 < v) (hδ : 0 < δ) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ ∃ B ≥ (1 : ℝ),
      ∀ (w : Fin m → ℝ) (G : ℝ), (∀ i, B ≤ w i) →
      (∀ i j, i < j → B * w i ≤ w j) → (∀ i, B * w i ≤ G) → B ≤ G →
      ∀ {n Λ : Type} [Fintype n] [Fintype Λ] (S : Slice n Λ) (a : Fin m → n → K),
      (∀ i, exp (-v * w i) ≤ ‖S.slope (a i)‖ ∧ ‖S.slope (a i)‖ ≤ exp (-u * w i)) →
      ∀ p : MvPolynomial (Λ × Fin m) K, p ≠ 0 →
      (∀ d ∈ p.support, ∀ e ∈ p.support,
        ∀ i, ∑ j, d (S.lane j, i) = ∑ j, e (S.lane j, i)) →
      (∀ d ∈ p.support, ∑ i, w i * d (S.lane S.z, i) ≤ G) →
      (p.support.card : ℝ) ≤ exp (b*G) →
      (∀ d, ∃ z : ℤ, coeff d p = z ∧ ‖z‖ ≤ exp (b*G)) →
      ∃ q : (Fin m → ℤ) → ℤ,
        (∀ i, Slab.Degree q (Pi.single i 1) (δ*G / w i)) ∧
        (∀ d : Λ × Fin m →₀ ℕ, ∑ i, w i * d (S.lane S.z, i) ≤ G →
          ‖q (S.last d)‖ ≤ exp (b*G)) ∧
        ∃ t, exp (-(3+v)*G) ≤ ‖coeff t (S.op a q p)‖ := by
  let ρ := min 1 (δ*u/v)
  have hρ : 0 < ρ := by positivity
  have hρ' : ρ*v ≤ δ*u := (le_div_iff₀ hv).mp (min_le_right ..)
  obtain ⟨c, hc, C, hC, R, hR, hdet⟩ := Slab.detector m hρ (min_le_left ..)
  let b := min 1 (v*c/6)
  have hb : 0 < b := by positivity
  have hb1 : b ≤ 1 := min_le_left ..
  have hb' : 6*b ≤ v*c := (le_div_iff₀' (by norm_num)).mp (min_le_right ..)
  let B := max (max R (R*v/u)) (max (1/b) (C*v/(b*u)))
  have BR : R ≤ B := le_max_of_le_left (le_max_left ..)
  have BR' : R*v ≤ B*u :=
    (div_le_iff₀ hu).mp (le_max_of_le_left (le_max_right ..))
  have Bb : 1/b ≤ B := le_max_of_le_right (le_max_left ..)
  have BC : C*v ≤ B * (b*u) :=
    (div_le_iff₀ (by positivity)).mp (le_max_of_le_right (le_max_right ..))
  have B1 := hR.trans BR
  refine ⟨b, hb, hb1, B, B1, ?_⟩
  intro w G hw hr hgw hg n Λ _ _ S a hs p hp hsum hd hcard hcoeff
  have wp (i) : 0 < w i := zero_lt_one.trans_le (B1.trans (hw i))
  have gp : 0 < G := zero_lt_one.trans_le (B1.trans hg)
  have hA : 1 ≤ b*G := (div_le_iff₀' hb).mp (Bb.trans hg)
  let s (i : Fin m) := -log ‖S.slope (a i)‖
  have es (i) : ‖S.slope (a i)‖ = exp (- s i) := by
    rw [show - s i = log ‖S.slope (a i)‖ from neg_neg _,
      Real.exp_log ((Real.exp_pos _).trans_le (hs i).1)]
  have slo (i) : u*w i ≤ s i := by
    have := (hs i).2
    rwa [es i, Real.exp_le_exp, neg_mul, neg_le_neg_iff] at this
  have shi (i) : s i ≤ v*w i := by
    have := (hs i).1
    rwa [es i, Real.exp_le_exp, neg_mul, neg_le_neg_iff] at this
  have sp (i) : 0 < s i := (mul_pos hu (wp i)).trans_le (slo i)
  let L := v*G
  have hL : 0 < L := by positivity
  let D (i : Fin m) := L / s i
  have hD (i) : R ≤ D i := by
    rw [show D i = L/s i from rfl, le_div_iff₀ (sp i)]
    calc
      _ ≤ B * (v*w i) := by
        have := sp i
        gcongr
        exact shi i
      _ = v * (B*w i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hgw i) hv.le
  have dp (i) : 0 < D i := div_pos hL (sp i)
  have hDr (i j) (hij : i < j) : R * D j ≤ D i := by
    unfold D
    rw [← mul_div_assoc, div_le_div_iff₀ (sp j) (sp i),
      mul_comm R L, mul_assoc, mul_le_mul_iff_right₀ hL]
    calc
      _ ≤ R * (v*w i) := mul_le_mul_of_nonneg_left (shi i) (by positivity)
      _ ≤ u * (B*w i) := by
        linarith only [mul_le_mul_of_nonneg_right BR' (wp i).le]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hr i j hij) hu.le).trans (slo j)
  have hDT (i) : D i ≤ (b*G)/C := by
    rw [show D i = v*G / s i from rfl, div_le_div_iff₀ (sp i) hC]
    have : u*B ≤ s i := (mul_le_mul_of_nonneg_left (hw i) hu.le).trans (slo i)
    linarith only [mul_le_mul_of_nonneg_right BC gp.le,
      mul_le_mul_of_nonneg_left this (mul_pos hb gp).le]
  obtain ⟨r, hr⟩ := hdet D _ (by positivity) hD hDr hDT
  rw [mul_div_cancel₀ _ hC.ne'] at hr
  have hlev (d : Λ × Fin m →₀ ℕ)
      (h : ∑ i, w i * d (S.lane S.z, i) ≤ G) :
      Slab.level D (S.last d) ≤ 1 := by
    rw [← mul_le_mul_iff_right₀ hL, mul_one, Slab.level, Finset.mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h hv.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [last, Int.cast_natCast, D]
    rw [div_div_eq_mul_div, mul_div_cancel₀ _ hL.ne', ← mul_assoc,
      mul_comm _ (s i)]
    exact mul_le_mul_of_nonneg_right (shi i) (by positivity)
  have sep : 6 * (b*G) ≤ L*c := by
    unfold L
    linarith only [mul_le_mul_of_nonneg_right hb' gp.le]
  have slope (i) : ‖S.slope (a i)‖ = exp (-L / D i) := by
    unfold D
    rw [neg_div, div_div_cancel₀ hL.ne', ← es]
  obtain ⟨q, hqd, hqb, t, ht⟩ := S.op_large hint dp hA hL.le sep hr a slope p hp hsum
    (fun d hd' => hlev d (hd d hd')) hcard hcoeff
  refine ⟨q, fun i => (hqd i).mono ?_, fun d h => hqb d (hlev d h), t,
    le_trans (Real.exp_le_exp.mpr ?_) ht⟩
  · unfold D L
    rw [← mul_div_assoc, div_le_div_iff₀ (sp i) (wp i)]
    linarith only [mul_le_mul_of_nonneg_right hρ' (mul_pos gp (wp i)).le,
      mul_le_mul_of_nonneg_left (slo i) (mul_pos hδ gp).le]
  · unfold L
    linarith only [mul_le_mul_of_nonneg_right hb1 gp.le]

end Slice

end OAI.NumberTheory.Transcendence.CurvePeriods.Jets
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Jets_Local
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.norm_sumAlgEquiv _root_.MvPolynomial.norm_sumAlgEquiv_symm _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local jet estimate

Here all absolute values are taken at the **tilted place**, which could
be archimedean or finite. The input polynomial has integer coefficients.
Pumping makes lane `k` a hyperplane degree: its variables (one per
sample) represent linear forms cutting out a product of hyperplanes.
We detect a substantial jet coefficient of low *weighted* degree in
this lane.
-/

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Jets
open MvPolynomial
open Real (exp)
open scoped Classical MvPolynomialNorm

variable {K n ℓ : Type} [NormedField K] [Fintype n] {m : ℕ}

local notation "Pol" => MvPolynomial (ℓ × Fin m) K
local notation "Deg" => (ℓ × Fin m →₀ ℕ)
local notation "Lat" => (Fin m → ℤ)
local notation "N" => (Fintype.card n : ℝ)

private lemma component (e : n ↪ ℓ) (β : Deg) (f : Pol) (hf : coeff β f ≠ 0)
    (M : Fin m → Matrix n n K) :
    ∃ p : Pol, p ≠ 0 ∧ (∀ d ∈ p.support, SameGrade e d β) ∧
      (∀ d, coeff d p = 0 ∨ coeff d p = coeff d f) ∧
      ∀ d, SameGrade e d β → coeff d (pump e M p) = coeff d (pump e M f) := by
  let p : Pol := ∑ d ∈ f.support.filter (fun d ↦ SameGrade e d β), monomial d (coeff d f)
  have hp (d) : coeff d p = if SameGrade e d β then coeff d f else 0 := by
    by_cases h : coeff d f = 0 <;> simp [p, coeff_sum, coeff_monomial, h]
  refine ⟨p, fun h ↦ hf ?_, fun d hd ↦ ?_, fun d ↦ ?_, fun d hd ↦ ?_⟩
  · simpa [SameGrade.refl, h] using (hp β).symm
  · by_contra h
    exact mem_support_iff.mp hd ((hp d).trans (ite_eq_right h))
  · rw [hp]; split <;> simp
  · rw [← sub_eq_zero, ← coeff_sub, ← map_sub]
    by_contra h
    obtain ⟨d', hd', hgr⟩ := mem_support_pump (mem_support_iff.mpr h)
    apply mem_support_iff.mp hd'
    exact (coeff_sub_apply d' p f).trans (sub_eq_zero.mpr ((hp d').trans (ite_eq_left (hgr.trans hd))))

namespace Slice

variable (S : Slice n ℓ)

private lemma exponent_le {M : Fin m → Matrix n n K} {k : n}
    {q : Lat → ℤ} {d : Deg} {c : K}
    (hn : S.op (fun i ↦ M i k) q (pump S.lane M (monomial d c)) ≠ 0)
    (i : Fin m) (hz : M i k S.z ≠ 0) {x : ℝ}
    (hdeg : Slab.Degree q (Pi.single i 1) x) :
    (d (S.lane k, i) : ℝ) ≤ x := by
  by_contra! hd
  apply hn
  apply S.op_kills (i := i) (ha := hz) (hd := hdeg _ hd)
  obtain ⟨b, hb⟩ := exists_add_of_le
    (Finsupp.single_le_iff.mpr (le_refl (d (S.lane k, i))))
  conv_rhs => rw [hb, add_comm, monomial_add_single]
  rw [map_mul, map_pow, pump_X, form]
  simp_rw [smul_eq_C_mul]
  exact dvd_mul_left ..

private lemma liftZ_le (a : n → K)
    (hm : ∀ j, ‖a j‖ ≤ ‖a S.z‖) (i : Fin m) :
    ‖S.liftZ i a‖ ≤ exp N := by
  calc
    _ ≤ ∑ _j ∈ Finset.univ.erase S.z, (1 : ℝ) := by
      apply norm_sum_le_of_le
      intro j _
      rw [norm_smul, norm_neg, norm_div]
      split <;> simpa using div_le_one_of_le₀ (hm j) (norm_nonneg _)
    _ ≤ N := by simp
    _ ≤ _ := by linarith only [Real.add_one_le_exp N]

variable [Fintype ℓ]

private lemma restrict_monomial_le (a : Fin m → n → K)
    (hm : ∀ i j, ‖a i j‖ ≤ ‖a i S.z‖) (d : Deg) (c : K) :
    ‖S.restrict a (monomial d c)‖ ≤ ‖c‖ * exp (N * selectedDegree S.lane d) := by
  rw [restrict_monomial]
  refine (norm_mul_le ..).trans ?_
  rw [norm_monomial]
  refine mul_le_mul_of_nonneg_left ((Finset.norm_prod_le ..).trans ?_) (norm_nonneg _)
  rw [selectedDegree, Nat.cast_sum, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  rw [mul_comm, Real.exp_nat_mul]
  refine (norm_pow_le ..).trans ((pow_le_pow_left₀ (norm_nonneg _)
    (S.liftZ_le _ (hm i) i) _).trans (pow_le_pow_right₀ (Real.one_le_exp (by positivity)) ?_))
  exact Finset.single_le_sum (f := fun j ↦ d (S.lane j, i))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ S.z)

private lemma op_pump_monomial_le {w : Fin m → ℕ} {M : Fin m → Matrix n n K}
    {A G : ℝ} (hM : ∀ i j k, ‖M i j k‖ ≤ exp (A * w i))
    (a : Fin m → n → K) (hm : ∀ i j, ‖a i j‖ ≤ ‖a i S.z‖)
    (d : Deg) (hG : blockMass S.lane w d = G)
    (hd : N * selectedDegree S.lane d ≤ G) (c : K)
    (q : Lat → ℤ)
    (hq : ∀ b, SameGrade S.lane b d → ‖q (S.last b)‖ ≤ exp G) :
    ‖S.op a q (pump S.lane M (monomial d c))‖ ≤ ‖c‖ * exp ((A + 4) * G) := by
  rw [show monomial d c = c • monomial d (1 : K) by rw [smul_eq_C_mul, C_mul_monomial, mul_one],
      map_smul, map_smul, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  let p := pump S.lane M (monomial d (1 : K))
  change ‖S.restrict a (S.diagFun q p)‖ ≤ _
  have grade b (hb : b ∈ p.support) : SameGrade S.lane b d :=
    (sameGrade_of_pump_monomial (mem_support_iff.mp hb)).symm
  have hcard := (card_le_exp_of_sameGrade _ grade).trans (Real.exp_le_exp.mpr hd)
  rw [show (A + 4) * G = G + ((G + A*G) + G + G) by ring, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le)
  rw [diagFun, map_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  refine norm_sum_le_of_le _ fun b hb ↦ ?_
  refine (S.restrict_monomial_le a hm _ _).trans ?_
  have g := grade b hb
  rw [norm_mul, g.selectedDegree_eq, Real.exp_add _ G, Real.exp_add (G + A*G) G]
  gcongr
  · refine (abv_coeff_pump_monomial S.lane (NormedField.toAbsoluteValue K)
      (M := M) (R₀ := 0) w (fun _ ↦ 0) (fun _ ↦ A) ?_ d b).trans ?_
    · simp only [sub_zero, zero_add]
      exact hM
    rw [charge_const, charge_const, g.blockMass_eq, hG, zero_mul, sub_zero, zero_add]
    gcongr
  · exact (norm_intCast_le _).trans (hq b g)


private lemma extract {w : Fin m → ℕ} {M : Fin m → Matrix n n K}
    (hw : ∀ i, 0 < (w i : ℝ))
    {A G L δ : ℝ} (hM : ∀ i j k, ‖M i j k‖ ≤ exp (A * w i))
    (k : n) (hm : ∀ i j, ‖M i k j‖ ≤ ‖M i k S.z‖)
    (hz : ∀ i, M i k S.z ≠ 0)
    (β : Deg) (hG : blockMass S.lane w β = G)
    (hd : N * selectedDegree S.lane β ≤ G)
    (p : Pol) (hgr : ∀ d ∈ p.support, SameGrade S.lane d β)
    (q : Lat → ℤ) (hδ : 0 ≤ δ * G)
    (hdeg : ∀ i, Slab.Degree q (Pi.single i 1) (δ/(m+1)*G / w i))
    (hq : ∀ d, SameGrade S.lane d β → ‖q (S.last d)‖ ≤ exp G)
    (hl : exp (-L * G) ≤ ‖S.op (fun i ↦ M i k) q (pump S.lane M p)‖) :
    ∃ d, SameGrade S.lane d β ∧ laneMass w d (S.lane k) ≤ δ * G ∧
      exp (-(L+A+5)*G) ≤ ‖coeff d p‖ := by
  let a i := M i k
  let T d := S.op a q (pump S.lane M (monomial d (coeff d p)))
  have hs : exp (-L * G) ≤ ∑ d ∈ p.support, ‖T d‖ := by
    rw [p.as_sum, map_sum, map_sum] at hl
    exact hl.trans (norm_sum_le ..)
  have hs' : ∑ _d ∈ p.support, exp (-(L+1)*G) ≤ ∑ d ∈ p.support, ‖T d‖ := by
    refine le_trans ?_ hs
    rw [Finset.sum_const, nsmul_eq_mul, show -L*G = G + (-(L+1)*G) by ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_right
      ((card_le_exp_of_sameGrade _ hgr).trans (Real.exp_le_exp.mpr hd)) (by positivity)
  obtain ⟨d, hd', hdT⟩ := Finset.exists_le_of_sum_le
    (Finset.nonempty_of_sum_ne_zero ((Real.exp_pos _).trans_le hs).ne') hs'
  have g := hgr d hd'
  refine ⟨d, g, ?_, ?_⟩
  · have hn := norm_pos_iff.mp ((Real.exp_pos _).trans_le hdT)
    calc
      _ ≤ ∑ _i : Fin m, δ/(m+1)*G :=
        Finset.sum_le_sum fun i _ ↦
          (le_div_iff₀' (hw i)).mp (S.exponent_le hn i (hz i) (hdeg i))
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        linarith only [hδ]
  · rw [← mul_le_mul_iff_left₀ (Real.exp_pos ((A + 4) * G)), ← Real.exp_add,
      show -(L+A+5)*G + (A+4)*G = -(L+1)*G by ring]
    exact hdT.trans (S.op_pump_monomial_le hM a hm _ ((g.blockMass_eq w).trans hG)
      (by rwa [g.selectedDegree_eq]) _ q (fun _ h ↦ hq _ (h.trans g)))

/-- Coherent jet detection at a tilted place. `M` is a right inverse
to the high-view matrix family `H`. Its `k`-th rows are normals to the
hyperplanes spanned (in this chart) by the sample vectors outside slot `k`.
-/
theorem detect (hint : IntegerBound K) (n : Type) [Fintype n] [DecidableEq n]
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (A : ℝ)
    (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∃ B : ℝ, 1 ≤ B ∧
    ∀ (w : Fin m → ℕ),
      (∀ j, B ≤ w j) →
      (∀ j k, j < k → B * w j ≤ (w k : ℝ)) →
    ∀ {ℓ : Type} [Fintype ℓ] (S : Slice n ℓ) (k : n) (H M : Fin m → Matrix n n K),
      (∀ i, H i * M i = 1) →
      (∀ i j k, ‖M i j k‖ ≤ exp (A * w i)) →
      (∀ i j, ‖M i k j‖ ≤ ‖M i k S.z‖) →
      (∀ i, exp (-v * w i) ≤ ‖M i k S.y‖ / ‖M i k S.z‖ ∧
        ‖M i k S.y‖ / ‖M i k S.z‖ ≤ exp (-u * w i)) →
    ∀ (β : ℓ × Fin m →₀ ℕ) (G : ℝ),
      G = blockMass S.lane w β →
      B ≤ G →
      (∀ i, B * w i ≤ G) →
    ∀ f : MvPolynomial (ℓ × Fin m) K,
      coeff β f ≠ 0 →
      (∀ d, ∃ z : ℤ, coeff d f = z ∧ ‖z‖ ≤ exp (c * G)) →
    ∃ d, SameGrade S.lane β d ∧ laneMass w d (S.lane k) ≤ δ * G ∧
      exp (-(3+v+A+5) * G) ≤ ‖coeff d (pump S.lane H f)‖ := by
  obtain ⟨c, hc, hc1, B, hB, h⟩ := large_restriction hint m hu hv (δ := δ/(m+1))
    (by positivity)
  refine ⟨c, hc, hc1, max B (Fintype.card n / c), le_max_of_le_left hB, ?_⟩
  intro w hw hr ℓ _ S k H M hinv hM hm ht β G hG hg hgw f hβ hf
  have wb i := (le_max_left ..).trans (hw i)
  have wp i := zero_lt_one.trans_le (hB.trans (wb i))
  have gb := (le_max_left ..).trans hg
  have gp := zero_lt_one.trans_le (hB.trans gb)
  have dc : Fintype.card n * (selectedDegree S.lane β : ℝ) ≤ c * G := by
    rw [← div_le_iff₀' hc, ← div_mul_eq_mul_div, hG]
    exact selectedDegree_mul_le_blockMass _ _ (fun i ↦ (le_max_right ..).trans (hw i)) _
  have cl : c * G ≤ G := mul_le_of_le_one_left gp.le hc1
  obtain ⟨p, hp, hgr, hcoeff, hjet⟩ := component S.lane β f hβ H
  have lane d (hd : SameGrade S.lane d β) : laneMass w d (S.lane S.z) ≤ G := by
    rw [hG, ← hd.blockMass_eq]
    exact laneMass_le_blockMass ..
  have hb d : ∃ z : ℤ, coeff d p = z ∧ ‖z‖ ≤ exp (c * G) := by
    rcases hcoeff d with h' | h' <;> rw [h']
    · exact ⟨0, by simp, by simpa using (Real.exp_pos _).le⟩
    · exact hf d
  obtain ⟨q, hd, hq, t, hl⟩ := h (fun i ↦ w i) G wb
    (fun i j hij ↦ (mul_le_mul_of_nonneg_right (le_max_left ..) (wp i).le).trans (hr i j hij))
    (fun i ↦ (mul_le_mul_of_nonneg_right (le_max_left ..) (wp i).le).trans (hgw i)) gb
    S (fun i ↦ M i k) (fun i ↦ by simpa only [slope, norm_neg, norm_div] using ht i)
    p hp (fun d hd d' hd' ↦ congrFun ((hgr d hd).block.trans (hgr d' hd').symm.block))
    (fun d hd ↦ lane d (hgr d hd))
    ((card_le_exp_of_sameGrade _ hgr).trans (Real.exp_le_exp.mpr dc)) hb
  obtain ⟨d, g, hd', hc'⟩ := S.extract wp hM k hm (by
      intro i hi
      have := (Real.exp_pos _).trans_le (ht i).1
      simp [hi] at this) β hG.symm (dc.trans cl)
    (pump S.lane H p) (fun b hb ↦ by
      obtain ⟨a, ha, g⟩ := mem_support_pump hb
      exact g.symm.trans (hgr a ha)) q (mul_pos hδ gp).le hd
    (fun d g ↦ (hq d (lane d g)).trans (Real.exp_le_exp.mpr cl))
    (L := 3+v) (by
      rw [pump_pump, show H * M = 1 from funext hinv, pump_one]
      exact hl.trans (norm_coeff_le ..))
  exact ⟨d, g.symm, hd', (hjet d g) ▸ hc'⟩

end Slice

end OAI.NumberTheory.Transcendence.CurvePeriods.Jets
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Jets_Global
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_emb _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_emb _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.compound_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.mat_compound _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.mat_reindex _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.fill_val _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_arch _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.elim_fin _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_archEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.qMarks.norm_finEquiv _root_.OAI.NumberTheory.Transcendence.CurvePeriods.supNormAt_zero _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Global jet estimate

We detect jets over the completion at the tilted place. If that place
is finite, we are in the trivial-comparison case; here detection is
needed only for nonvanishing. We have to transfer it to the high
chart at the distinguished archimedean place with a lower bound,
which comes from the product formula.
-/

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith NumberField MvPolynomial
open Real (exp)

namespace KeyData
open Jets

noncomputable section

variable {K : Type} [Field K] [NumberField K] {n : Type} [Fintype n] [DecidableEq n]
    {i : RootI K} {cmp : Comparison K n} {S : Marks K} (D : KeyData i cmp S)

omit [DecidableEq n] in
private lemma abv_left {F : Type} [Field F] (v : AbsoluteValue F ℝ)
    (P : Matrix n n F) {A : ℝ} (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ (z : ℝ), 1 ≤ z → ∀ X : Matrix n n F,
      (∀ j k, v (X j k) ≤ exp (A * z)) → ∀ j k,
      v ((P * X) j k) ≤ exp (B * z) := by
  obtain ⟨b, hb⟩ := Finite.exists_le fun j ↦ ∑ k, v (P j k)
  refine ⟨max 0 b + A, by positivity, ?_⟩
  intro z hz X hX j k
  have h : ∑ t, v (P j t) ≤ exp (max 0 b * z) :=
    (hb j).trans <| (le_max_right ..).trans <|
      (le_mul_of_one_le_right (le_max_left ..) hz).trans <|
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [add_mul, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  rw [Matrix.mul_apply, Finset.sum_mul]
  exact (v.sum_le ..).trans (Finset.sum_le_sum fun t _ ↦
    (map_mul v _ _).le.trans (mul_le_mul_of_nonneg_left (hX t k) (v.nonneg _)))

private lemma normalHigh_bound (H : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {w X}, D.Sample w X → ∀ j k,
      ‖D.normalHigh H X j k‖ ≤ exp (A * w) := by
  let P := (H : D.tilt.val.Completion)⁻¹ • (D.test i D.tilt)⁻¹
  obtain ⟨A, hA, h⟩ := abv_left (NormedField.toAbsoluteValue _) P.transpose D.A_pos
  refine ⟨A, hA, fun {w X} hX j k ↦ ?_⟩
  rw [normalHigh, Betti.eval, Matrix.mul_inv_rev, ← mul_smul_comm, ← map_matrix_inv]
  change ‖Matrix.transpose _ k j‖ ≤ _
  rw [Matrix.transpose_mul]
  refine h w (by exact_mod_cast hX.pos) _ ?_ _ _
  intro j k
  rw [Matrix.transpose_apply, Matrix.map_apply]
  change ‖(_ : D.tilt.val.Completion)‖ ≤ _
  rw [Place.norm_algebraMap]
  exact hX.bound_inv _ _ _

private lemma high_mul {H : ℕ} (hH : 0 < H)
    {w X} (hX : D.Sample w X) :
    D.localHigh H D.tilt X * D.normalHigh H X = 1 := by
  have h0 : (H : D.tilt.val.Completion) ≠ 0 := by exact_mod_cast hH.ne'
  rw [localHigh, normalHigh, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ h0, one_smul, Matrix.mul_nonsing_inv]
  exact (Matrix.isUnit_iff_isUnit_det _).mp (D.unit_eval i _ hX.unit)

private lemma normalHigh_norm (H : ℕ) (X : Matrix n n K) (j : n) :
    ‖D.normalHigh H X D.k j‖ =
      ‖(H : D.tilt.val.Completion)‖⁻¹ * D.tiltAbs X j := by
  simp [normalHigh, tiltAbs]

/-! ## Product formula in the algebraic case -/

open Filter

-- Polynomial coefficients after a pump by P times sample matrices.
private lemma exists_lower (P : Matrix n n K) (v : Place K) :
    ∃ A : ℝ, ∀ {ℓ : Type} [Fintype ℓ] (e : n ↪ ℓ)
      (m : ℕ) (w : Fin m → ℕ) (X : Fin m → Matrix n n K),
      (∀ j, D.Sample (w j) (X j)) →
    ∀ d G, G = blockMass e w d →
    ∀ f : MvPolynomial (ℓ × Fin m) K,
      (∀ d, ∃ z : ℤ, coeff d f = z ∧ ‖z‖ ≤ exp G) →
      coeff d (pump e (fun j ↦ P * X j) f) ≠ 0 →
      exp (-A * G) ≤ v.abv (coeff d (pump e (fun j ↦ P * X j) f)) := by
  let R (u : Place K) (C : ℝ) := ∀ {ℓ : Type} [Fintype ℓ] (e : n ↪ ℓ)
    (m : ℕ) (w : Fin m → ℕ) (X : Fin m → Matrix n n K),
    (∀ j, D.Sample (w j) (X j)) →
    ∀ d G, G = blockMass e w d →
    ∀ f : MvPolynomial (ℓ × Fin m) K,
    (∀ d, ∃ z : ℤ, coeff d f = z ∧ ‖z‖ ≤ exp G) →
    u.abv (coeff d (pump e (fun j ↦ P * X j) f)) ≤ exp (G * C)
  have hall (u) : ∃ C, R u C := by
    obtain ⟨A, -, hA⟩ := abv_left u.abv P D.A_pos
    refine ⟨1 + A + 2*Fintype.card n, ?_⟩
    intro ℓ _ e m w X hX d G hG f hf
    have wp (j) : (1 : ℝ) ≤ w j := by exact_mod_cast (hX j).pos
    refine (abv_coeff_pump (A := A) (R₀ := 0) (B := G) e u.abv w ?_ ?_).trans ?_
    · intro j a b
      rw [zero_add]
      apply hA _ (wp j)
      by_cases hu : u ∈ S
      · exact (hX j).bound ⟨_, hu⟩
      · intro a b
        exact ((hX j).integral hu a b).trans
          (Real.one_le_exp (mul_nonneg D.A_pos.le (Nat.cast_nonneg _)))
    · intro a _ _ _
      obtain ⟨z, hz, h⟩ := hf a
      rw [hz]
      exact (u.abv_intCast_le z).trans h
    · have hd := selectedDegree_mul_le_blockMass e _ wp d
      rw [one_mul, ← hG] at hd
      rw [← hG, zero_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) (Fintype.card n))]
  have he : ∀ᶠ u in cofinite, R u 0 := by
    have ns : ∀ᶠ u in cofinite, u ∉ S := by simpa [eventually_cofinite] using S.finite_set
    have hp : ∀ᶠ u : Place K in cofinite, ∀ j k, u.abv (P j k) ≤ 1 := by
      simp only [eventually_all]
      exact fun j k ↦ Place.eventually_le_one _
    filter_upwards [ns, hp] with u hu hpu
    intro ℓ _ e m w X hX d G hG f hf
    have hn := u.isNonarchimedean (mt S.mem_of_isInf hu)
    let s : Subring K :=
      { carrier := {x | u.abv x ≤ 1}
        one_mem' := (map_one u.abv).le
        mul_mem' := fun {x y} h g ↦ (map_mul u.abv x y).le.trans
          ((mul_le_of_le_one_left (u.abv.nonneg _) h).trans g)
        zero_mem' := (map_zero u.abv).le.trans zero_le_one
        add_mem' := fun h g ↦ (hn _ _).trans (max_le h g)
        neg_mem' := fun h ↦ (u.abv.map_neg _).le.trans h }
    rw [mul_zero, Real.exp_zero]
    refine pump_mem_coeffsSubring e _ (s := s) ?_ ?_ d
    · intro j a b
      rw [Matrix.mul_apply]
      exact sum_mem (fun t _ ↦ mul_mem (hpu a t) ((hX j).integral hu t b))
    · intro a
      obtain ⟨z, hz, -⟩ := hf a
      rw [hz]; exact intCast_mem s z
  obtain ⟨E, hE, h⟩ := Gauge.exists_light_of_eventually hall he
  refine ⟨Gauge.mean E / v.weight - E v, ?_⟩
  intro ℓ _ e m w X hX d G hG f hf hne
  refine le_trans ?_ ((hE.hasMean.const_mul G).lower_bound
    (fun u ↦ h u e m w X hX d G hG f hf) hne v)
  exact (congrArg exp (by ring)).le

omit [Fintype n] [DecidableEq n] in
private lemma map_scale {F L : Type} [Field F] [Field L]
    (g : F →+* L) (H : ℕ) (P : Matrix n n F) :
    ((H : F) • P).map g = (H : L) • P.map g := by
  ext; simp

private lemma transfer (H : ℕ) (C : ℝ) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧
    ∀ {ℓ : Type} [Fintype ℓ] (e : n ↪ ℓ) (m : ℕ) (w : Fin m → ℕ)
      (X : Fin m → Matrix n n K),
      (∀ j, D.Sample (w j) (X j)) →
    ∀ d G, G = blockMass e w d →
    ∀ f : MvPolynomial (ℓ × Fin m) K,
      (∀ d, ∃ z : ℤ, coeff d f = z ∧ ‖z‖ ≤ exp G) →
      exp (-C * G) ≤
        ‖coeff d (pump e (fun j ↦ D.localHigh H D.tilt (X j)) (map (algebraMap K _) f))‖ →
      exp (-A * G) ≤
        ‖coeff d (pump e (fun j ↦ D.HighX H (X j)) (map (i.embedding D.star) f))‖ := by
  rcases D.tilt_case with ht | ⟨hcmp, p, ht⟩
  · refine ⟨C, hC, ?_⟩
    intro ℓ _ e m w X _ d G _ f _ h
    let g := (i.equiv D.star).toRingHom
    have eq : (fun j ↦ D.HighX H (X j)) =
        (fun j ↦ (D.localHigh H (S.inf D.star) (X j)).map g) := by
      funext j
      rw [HighX, High, ht, smul_mul_assoc, localHigh, map_scale, ← D.eval_inf]
      rfl
    rw [eq,
        show i.embedding D.star = g.comp (algebraMap K _) from rfl, ← MvPolynomial.map_map,
        ← map_pump, coeff_map_apply]
    rw [ht] at h
    exact h.trans_eq (i.norm_equiv D.star _).symm
  · let P := (H : K) • D.finiteTest p
    obtain ⟨A, hA⟩ := D.exists_lower P (.inf D.star)
    refine ⟨max C A, hC.trans_le (le_max_left ..), ?_⟩
    intro ℓ _ e m w X hX d G hG f hf h
    have el : (fun j ↦ D.localHigh H (S.fin p) (X j)) =
        (fun j ↦ (P * X j).map (algebraMap K _)) := by
      funext j
      rw [localHigh, D.eval_fin]
      unfold P
      rw [smul_mul_assoc, map_scale]
    have ec : (fun j ↦ D.HighX H (X j)) =
        (fun j ↦ (P * X j).map (i.embedding D.star)) := by
      have cm : cmp.mat D.star = 1 := by rw [congrArg Comparison.mat hcmp, Comparison.mat_one]

      funext j
      unfold P
      rw [HighX, High, ht, Betti.chart, cm, Matrix.transpose_one, mul_one,
        Matrix.map_mul, map_scale, D.map_finiteTest]
    rw [ht, el, ← map_pump, coeff_map_apply] at h
    rw [ec, ← map_pump, coeff_map_apply, i.norm_embedding]
    refine le_trans ?_ (hA e m w X hX d G hG f hf ?_)
    · have h0 : 0 ≤ G := hG ▸ blockMass_nonneg ..
      gcongr
      exact le_max_right ..
    · intro hz
      rw [hz, map_zero, norm_zero] at h
      exact (Real.exp_pos _).not_ge h

end

end KeyData

/-! ## Assembly -/

open Jets

theorem JetEstimate.assemblyStep : JetEstimate where
  detect := by
    intro K _ _ n _ _ i cmp S D H hH
    obtain ⟨A, hA, hb⟩ := D.normalHigh_bound H
    obtain ⟨C, hC, ht⟩ := D.transfer H (3+D.A+A+5) (by have := D.A_pos; positivity)
    refine ⟨C, hC, ?_⟩
    intro m δ hδ
    have hint : Slice.IntegerBound D.tilt.val.Completion := by
      intro z hz
      simpa only [← Place.norm_algebraMap, map_intCast]
        using D.tilt.val.one_le_abv_intCast_mul hz
    obtain ⟨c, hc, hc1, B, hB, h⟩ :=
      Slice.detect hint n D.a_pos D.A_pos A m hδ
    refine ⟨c, hc, hc1, B, hB, ?_⟩
    intro w X hX hw hr ℓ _ e β G hG hg hgw f hβ hf hf'
    obtain ⟨f, rfl⟩ : f ∈ (map (i.embedding D.star)).range := by
      rw [range_map_eq_coeffsSubring]
      intro d
      obtain ⟨z, hz⟩ := hf d
      rw [hz]
      exact ⟨(z : K), map_intCast _ _⟩
    have hcoeff d : ∃ z : ℤ, coeff d f = z ∧ ‖z‖ ≤ exp (c*G) := by
      obtain ⟨z, hz⟩ := hf d
      refine ⟨z, (i.embedding D.star).injective ?_, ?_⟩
      · rw [← coeff_map_apply, hz, map_intCast]
      · simpa [hz, Int.norm_eq_abs] using hf' d
    let g := map (algebraMap K D.tilt.val.Completion) f
    have hgcoeff d : ∃ z : ℤ, coeff d g = z ∧ ‖z‖ ≤ exp (c*G) := by
      obtain ⟨z, hz, hz'⟩ := hcoeff d
      exact ⟨z, by rw [show g = map _ f from rfl, coeff_map_apply, hz, map_intCast], hz'⟩
    have hgβ : coeff β g ≠ 0 := by
      simpa [g, coeff_map_apply] using hβ
    obtain ⟨d, hd, hlane, hloc⟩ := h w hw hr ⟨e, D.y, D.z, D.yz⟩ D.k
      _ _ (fun j ↦ D.high_mul hH (hX j)) (fun j ↦ hb (hX j))
      (fun j a ↦ by
        rw [D.normalHigh_norm, D.normalHigh_norm]
        exact mul_le_mul_of_nonneg_left ((hX j).tilt_max a) (by positivity))
      (fun j ↦ by
        have h0 : (H : D.tilt.val.Completion) ≠ 0 := by exact_mod_cast hH.ne'
        rw [D.normalHigh_norm, D.normalHigh_norm, mul_div_mul_left _ _ (by simp [h0])]
        exact ⟨(hX j).tilt_lo, (hX j).tilt_hi⟩)
      β G hG hg hgw g hgβ hgcoeff
    refine ⟨d, hd, hlane, ht e m w X hX d G (hG.trans (hd.blockMass_eq w)) f ?_ hloc⟩
    intro a
    obtain ⟨z, hz, hm⟩ := hcoeff a
    exact ⟨z, hz, hm.trans (Real.exp_le_exp.mpr (mul_le_of_le_one_left (by linarith) hc1))⟩

end OAI.NumberTheory.Transcendence.CurvePeriods
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Seed_Block
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cutting derivative clocks

A tropical approach to extracting copy labels, for the seed's
initial-stage degeneration (P6 §i9).

A shifted divided derivative here is
`u^e ∂^[h+e]`; the argument is applied after the seed has been shown
to simulate a family of such operators. On a long clock the operator is
supported on a single diagonal. Put convex quadratic weights on the
input/output legs (one negated) so the total weight peaks near a chosen
diagonal entry. Using a few consecutive orders e, isolate that entry
from all its higher-weight competitors by a binomial identity.

Ultimately, via a degeneration to a face, this gives **blocks**:
inside a block any matrix unit can be selected. We target a tensor with three labels:
the block repeated at A,B,C; and two within-block indices (the column
sent from A to B, the row sent from B to C).

The isolation here is only used to certify degenerations.
There is no need for the choices to respect height, parametric
complexity or rationality bounds. We'll exploit these choices by
price *obstruction*, without ever storing them for later use.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Seed

open Shape

/-! ## The cutting identity -/

/-- A linear combination on diagonal h that singles out row k among
it and the next d rows. -/
theorem cut_identity (h k d : ℕ) :
    ∃ w : Fin (d+1) → ℂ, ∀ y : ℕ, k ≤ y → y ≤ k+d →
    (∑ e : Fin (d+1), w e * op (0 : ℂ) (h+e) e y (y+h)) =
      if y = k then 1 else 0 := by
  let r := -(k : ℂ) - 1
  let v : ℂ := ↑((k+h).choose h) * Ring.choose (-1 : ℂ) d
  refine ⟨fun e => v⁻¹ * ↑((h+e.val).choose h) * Ring.choose r (d-e), ?_⟩
  intro y hy hyd
  have cut : Ring.choose (y+r) d = if y = k then Ring.choose (-1 : ℂ) d else 0 := by
    split
    next h => rw [h, show (k : ℂ) + r = -1 by dsimp [r]; ring]
    next h =>
      have hr : (y : ℂ) + r = ↑(y-k-1) := by
        rw [Nat.cast_sub (by omega : 1 ≤ y-k), Nat.cast_sub hy]
        dsimp [r]
        push_cast
        ring
      rw [hr, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have hv : v ≠ 0 := by
    refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne') ?_
    rw [Ring.choose_neg, show 1 + (d:ℂ) - 1 = d by ring, Ring.choose_natCast]
    simp [smul_eq_zero_iff_eq]
  calc
    _ = v⁻¹ * (↑((y+h).choose h) * Ring.choose (y+r) d) := by
      rw [Ring.add_choose_eq _ (Commute.all ..),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
      simp only [Ring.choose_natCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hn := Nat.choose_mul (n := y+h) (Nat.le_add_right h e.val)
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left] at hn
      have hc := congrArg (Nat.cast (R := ℂ)) hn
      rw [Nat.cast_mul, Nat.cast_mul] at hc
      rw [op_zero, ite_eq_left (by omega), ← mul_assoc (↑((y+h).choose h) : ℂ), ← hc]
      ring
    _ = _ := by
      rw [cut]
      split
      next he =>
        subst y
        exact inv_mul_cancel₀ hv
      next => simp

/-! ## Blocks -/

namespace Cut

variable {s t b j l : ℕ}

theorem input_lt (hj : j < s*t) : input s t b j < (b+2) * ((s+1)*t) := by
  rw [input, show b+2 = (b+1)+1 by omega, Nat.succ_mul (b+1)]
  exact Nat.add_lt_add_left (hj.trans_le (Nat.mul_le_mul_right t (Nat.le_succ _))) _

theorem output_lt (hj : j < s*t) : output s t b j < (b+1)*(s*t) := by
  rw [output, Nat.succ_mul b]
  omega

theorem preceding (hl : l < s*t) : output s t b l < input s t b j :=
  (output_lt hl).trans_le (by unfold input; rw [Nat.succ_mul s, mul_add]; omega)

theorem add_offset (hl : l < s*t) :
    output s t b l + offset s t b j l = input s t b j :=
  Nat.add_sub_cancel' (preceding hl).le

theorem offset_le (hj : j < s*t) : offset s t b j l ≤ b*t + 2*(s+1)*t := by
  rw [offset, output]
  refine Nat.sub_le_iff_le_add.mpr ((input_lt hj).le.trans ?_)
  rw [← add_assoc _ (b * _) l]
  change _ ≤ b*t + 2*(s+1)*t + b*(s*t) + l
  apply le_trans _ (Nat.le_add_right _ l)
  exact le_of_eq (by ring)

private theorem pair_inj {b' j' n : ℕ} (hj : j < n) (hj' : j' < n)
    (e : b*n + j = b'*n + j') : b = b' ∧ j = j' := by
  rcases lt_trichotomy b b' with h|h|h
  · have := Nat.mul_le_mul_right n h; rw [Nat.succ_mul] at this; omega
  · subst b'; omega
  · have := Nat.mul_le_mul_right n h; rw [Nat.succ_mul] at this; omega

theorem input_inj {b' j' : ℕ} (hj : j < s*t) (hj' : j' < s*t)
    (e : input s t b j = input s t b' j') : b = b' ∧ j = j' := by
  have hm := Nat.mul_le_mul_right t (Nat.le_succ s)
  obtain ⟨h, k⟩ := pair_inj (hj.trans_le hm) (hj'.trans_le hm) e
  exact ⟨Nat.succ.inj h, k⟩

theorem output_inj {b' j' : ℕ} (hj : j < s*t) (hj' : j' < s*t)
    (e : output s t b j = output s t b' j') : b = b' ∧ j = j' :=
  pair_inj hj hj' e

/-- Along a diagonal, the score is a concave quadratic. Its superlevel
set at our selected entry lies within the cutting window. -/
theorem score_window (hj : j < s*t) (hl : l < s*t) {x y : ℕ}
    (he : x = y + offset s t b j l)
    (hscore : score s (input s t b j) (output s t b l) ≤ score s x y) :
    output s t b l ≤ y ∧ y ≤ output s t b l + budget s t := by
  let i := input s t b j
  let k := output s t b l
  let gap : ℝ := (s:ℝ)*i - ((s:ℝ)+1)*k
  have bounds : 0 ≤ gap ∧ 2*gap ≤ budget s t := by
    have hj' : (j:ℝ) ≤ (s:ℝ)*t := by exact_mod_cast hj.le
    have hl' : (l:ℝ) ≤ (s:ℝ)*t := by exact_mod_cast hl.le
    dsimp only [gap, i, k, input, output, budget]
    push_cast
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hl' (by positivity : (0:ℝ) ≤ s+1),
        show (0:ℝ) ≤ (s:ℝ)*j by positivity]
    · linarith only [mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg (α := ℝ) s),
        show (0:ℝ) ≤ ((s:ℝ)+1)*l by positivity,
        show (0:ℝ) ≤ (s:ℝ)*t by positivity, Nat.cast_nonneg (α := ℝ) t]
  have he' : (x:ℝ) = i + ((y:ℝ)-k) := by
    have he0 : k + offset s t b j l = i := add_offset hl
    rw [he, ← he0]
    push_cast
    ring
  have pow : ((y:ℝ)-k-gap)^2 ≤ gap^2 := by
    change score s i k ≤ _ at hscore
    unfold score inWeight outWeight at hscore
    rw [he'] at hscore
    dsimp only [gap]
    linarith only [hscore]
  obtain ⟨lo, hi⟩ := abs_le.mp ((sq_le_sq.mp pow).trans_eq (abs_of_nonneg bounds.1))
  have hlo : (k:ℝ) ≤ y := by linarith only [lo]
  have hhi : (y:ℝ) ≤ (k:ℝ) + budget s t := by linarith only [hi, bounds.2]
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- Single-entry selection among all entries at least as heavy. -/
theorem isolate (b : ℕ) (hj : j < s*t) (hl : l < s*t) :
    ∃ w : Choices s t → ℂ, ∀ x y,
    score s (input s t b j) (output s t b l) ≤ score s x y →
    (∑ e, w e * op (0 : ℂ) (offset s t b j l + e) e y x) =
      if x = input s t b j ∧ y = output s t b l then 1 else 0 := by
  obtain ⟨w, hw⟩ := cut_identity (offset s t b j l) (output s t b l) (budget s t)
  refine ⟨w, fun x y hxy => ?_⟩
  have eq : output s t b l + offset s t b j l = input s t b j := add_offset hl
  by_cases h : x = y + offset s t b j l
  · obtain ⟨lo, hi⟩ := score_window hj hl h hxy
    rw [h, hw y lo hi]
    split
    · rw [ite_eq_left (by constructor <;> omega)]
    · rw [ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega)]
    exact Finset.sum_eq_zero (fun _ _ => by rw [op_zero, ite_eq_right (by omega), mul_zero])

end Cut

/-! ## Simultaneous cuts -/

namespace Cuts

variable {ι M J : Type} (D : Cuts ι M J)

theorem offset_le (m : M) (j l : J) (u : ι) :
    D.offset m j l u ≤ D.name m u * D.t u + 2*(D.s+1)*D.t u :=
  Cut.offset_le (D.inner_lt ..)

theorem input_inj : Function.Injective D.input := by
  intro x y h
  have hp (u) := Cut.input_inj (D.inner_lt x.2 u) (D.inner_lt y.2 u) (congrFun h u)
  exact Prod.ext (D.name_inj (funext fun u => (hp u).1))
    (D.inner_inj (funext fun u => (hp u).2))

theorem output_inj : Function.Injective D.output := by
  intro x y h
  have hp (u) := Cut.output_inj (D.inner_lt x.2 u) (D.inner_lt y.2 u) (congrFun h u)
  exact Prod.ext (D.name_inj (funext fun u => (hp u).1))
    (D.inner_inj (funext fun u => (hp u).2))

variable [Fintype ι]

open Classical in
theorem isolate [DecidableEq ι] (m : M) (j l : J) :
    ∃ w : D.Choices → ℂ, ∀ x y,
    D.score (m,j) (m,l) ≤ D.score x y →
    ∑ e, w e * D.matrix m j l e x y = if x = (m,j) ∧ y = (m,l) then 1 else 0 := by
  choose w hw using fun u => Cut.isolate (D.name m u) (D.inner_lt j u) (D.inner_lt l u)
  refine ⟨fun e => ∏ u, w u (e u), fun x y h => ?_⟩
  let v (u) := ∑ e, w u e *
    op (0 : ℂ) (D.offset m j l u + e) e (D.output y u) (D.input x u)
  have hv (u) (hu :
      Cut.score D.s (D.input (m,j) u) (D.output (m,l) u) ≤
        Cut.score D.s (D.input x u) (D.output y u)) :
      v u = if D.input x u = D.input (m,j) u ∧ D.output y u = D.output (m,l) u then 1 else 0 :=
    hw u _ _ hu
  have total : (∑ e, (∏ u, w u (e u)) * D.matrix m j l e x y) = ∏ u, v u := by
    simp only [matrix, v, Fintype.prod_sum, Finset.prod_mul_distrib]
  dsimp only
  rw [total]
  split
  next e =>
    obtain ⟨rfl, rfl⟩ := e
    exact Finset.prod_eq_one (fun u _ => (hv u le_rfl).trans (ite_eq_left ⟨rfl, rfl⟩))
  next e =>
    by_contra hn
    have hn' (u) := Finset.prod_ne_zero_iff.mp hn u (Finset.mem_univ _)
    have tight (u : ι) (hu :
        Cut.score D.s (D.input (m,j) u) (D.output (m,l) u) ≤
          Cut.score D.s (D.input x u) (D.output y u)) :
        D.input x u = D.input (m,j) u ∧ D.output y u = D.output (m,l) u := by
      by_contra he
      exact hn' u ((hv u hu).trans (ite_eq_right he))
    have all_le : ∀ u ∈ Finset.univ,
        Cut.score D.s (D.input x u) (D.output y u) ≤
          Cut.score D.s (D.input (m,j) u) (D.output (m,l) u) := by
      intro u _
      by_cases hu :
          Cut.score D.s (D.input (m,j) u) (D.output (m,l) u) ≤
            Cut.score D.s (D.input x u) (D.output y u)
      · obtain ⟨h1,h2⟩ := tight u hu
        rw [h1,h2]
      · exact (lt_of_not_ge hu).le
    have all_eq := (Finset.sum_eq_sum_iff_of_le all_le).mp ((Finset.sum_le_sum all_le).antisymm h)
    have hall (u) := tight u (all_eq u (Finset.mem_univ _)).ge
    exact e ⟨D.input_inj (funext fun u => (hall u).1), D.output_inj (funext fun u => (hall u).2)⟩

variable [Fintype M] [Fintype J]

theorem deg_block {X : Shape} {T : X.Idx → ℂ} (w : X.W)
    (inlet : M × J → X.A) (outlet : M × J → X.C)
    (simulate : ∀ m j l e, ∃ a : X.B → ℂ, ∀ x y,
      ∑ b, a b * T (w, inlet x, b, outlet y) = D.matrix m j l e x y) :
    Deg T (block M J) := by
  classical
  choose a ha using simulate
  choose c hc using fun m j l => D.isolate m j l
  let h : (blockShape M J).B → X.B → ℂ :=
    fun p b => ∑ e, c p.1 p.2.1 p.2.2 e * a p.1 p.2.1 p.2.2 e b
  let V (z : (blockShape M J).Idx) :=
    ∑ b, h z.2.2.1 b * T (w, inlet z.2.1, b, outlet z.2.2.2)
  have hr : Res T V := res_combine_B (fun _ => w) inlet h outlet (fun _ => rfl)
  let wa (x : M × J) := ∑ u, Cut.inWeight D.s (D.input x u)
  let wc (y : M × J) := ∑ u, Cut.outWeight D.s (D.output y u)
  have val (x y : M × J) : wa x + wc y = D.score x y := by
    rw [score]
    exact Finset.sum_add_distrib.symm
  let limit (p : M × J × J) := D.score (p.1, p.2.1) (p.1, p.2.2)
  have reach (z : (blockShape M J).Idx) (hz : limit z.2.2.1 ≤ wa z.2.1 + wc z.2.2.2) :
      V z = block M J z := by
    rw [val] at hz
    simp only [V, h, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ha]
    exact hc z.2.2.1.1 z.2.2.1.2.1 z.2.2.1.2.2 _ _ hz
  apply hr.deg.trans
  refine deg_face wa wc limit ?_ ?_
  · intro z hn
    have hz : wa z.2.1 + wc z.2.2.2 = limit z.2.2.1 := by
      unfold block at hn
      dsimp only at hn
      split at hn
      next hz => rw [val, hz.1, hz.2]
      next => contradiction
    exact ⟨hz, reach z hz.ge⟩
  · intro z hz hn
    exact lt_of_not_ge fun hge => hn ((reach z hge).trans hz)

end Cuts

/-! ## Passing a triple label through a triple label

A catalyst inequality connecting three-way and two-way labels. Here
we use the term catalyst simply for a resource spent in obtaining a
clean target; it need not be restored.
-/

namespace Triple

variable (M K : Type) [Fintype M] [Fintype K]

open OAI.NumberTheory.Transcendence.Tensor (bits)

theorem gather_eq : (shape M).gather = 21 * bits M := by
  change 20 * bits Unit + bits M + 20 * bits M = _
  rw [Tensor.bits_subsingleton]
  ring

private theorem joint_sum
    (f : ((shape M).prod (catalystShape K)).Idx → ℂ) :
    ∑ z, tmul (tensor M) (catalyst K) z * f z =
      ∑ i : M, ∑ j : K, f (((), j), (i, j), (i, j), (i, ())) := by
  classical
  rw [Shape.sum_pair]
  simp only [tmul_pair, tensor, catalyst, Fintype.sum_prod_type, ite_and]
  simp [ite_mul]
  rfl

variable {M K}

private theorem res_flow {n : ℕ} (g : Fin n → ℂ)
    (addend : M → Fin n → K) (hinj : ∀ i, Function.Injective (addend i))
    (enc : Fin n → M → ℂ) (dec : Fin n → K → ℂ)
    (h : ∀ a b c : Fin n, ∑ i, enc a i * dec b (addend i c) = pascal (g c) a b) :
    Res (tmul (tensor M) (catalyst K)) (flow g) := by
  classical
  refine ⟨Local.mk (fun x w => dec w x.2)
    (fun x a => if x.2 = addend x.1 a then 1 else 0)
    (fun x b => if x.2 = addend x.1 b.1 then 1 else 0)
    (fun x c => enc c.2 x.1), ?_⟩
  funext x
  rw [act, joint_sum]
  simp only [Local.kernel, Local.w_mk, Local.a_mk, Local.b_mk, Local.c_mk]
  by_cases e : x.2.1 = x.2.2.1.1
  · simp [flow, e, mul_ite, ite_mul]
    rw [← h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  · simp [flow, e, mul_ite, ite_mul, (hinj _).eq_iff, Ne.symm e]

open Filter Topology

private theorem deg_of_flow {n : ℕ}
    (h : ∀ z : ℂ, z ≠ 0 → Res (tmul (tensor M) (catalyst K))
      (flow (fun a : Fin n => z * (a.val : ℂ)))) :
    Deg (tmul (tensor M) (catalyst K)) (freight (Fin n) Unit (Fin n)) := by
  let f (z : ℂ) := flow (fun a : Fin n => z * (a.val : ℂ))
  have hc : Continuous f := by
    refine continuous_pi fun x => ?_
    dsimp only [f, flow]
    split
    · unfold pascal; fun_prop
    · exact continuous_const
  have he : freight (Fin n) Unit (Fin n) = f 0 := by
    funext x
    simp [freight, f, flow, pascal_zero, Fin.ext_iff, ite_and, eq_comm]
  rw [he]
  exact mem_closure_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) (b := 𝓝[≠] (0 : ℂ))
    (mem_of_superset self_mem_nhdsWithin fun z hz => h z hz)

open Moment in
/-- ABC label plus WAB label can produce two wires, AB and WC.

On the label sets 0,...,n−1 and 0,...,2n−1, impose at A and B that
the latter label is the former plus an offset 0,...,n−1. The offset
is shared at A and B, giving one wire.

At C and W we see a position and its translation, so we can again
use the moment-code degeneration (as in the bridge). This yields a
second wire, WC.
-/
theorem deg_catalyst (M : Type) [Fintype M] :
    Deg (tmul (tensor M) (catalyst (Fin (2 * Fintype.card M))))
      (freight (Fin (Fintype.card M)) Unit (Fin (Fintype.card M))) := by
  let n := Fintype.card M
  let e : M ≃ Fin n := Fintype.equivFin M
  let r (x : M) := ((e x).val : ℂ)
  let t (y : Fin (2*n)) := (y.val : ℂ)
  let addend (x : M) (c : Fin n) : Fin (2*n) := ⟨(e x).val + c.val, by omega⟩
  have rinj : Function.Injective r :=
    fun _ _ he => e.injective (Fin.ext (Nat.cast_inj.mp he))
  have hinj (x) : Function.Injective (addend x) :=
    fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  refine deg_of_flow fun z hz =>
    res_flow _ addend hinj (fun a i => encoder n r z i a) (fun b j => decoder n t z b j) ?_
  intro a b c
  have hg (x : M) : t (addend x c) = r x + (c.val : ℂ) := Nat.cast_add ..
  have mv := via_send (n := n) (dest := fun x => addend x c) le_rfl rinj hg hz
  rw [mul_send] at mv
  have h := Matrix.ext_iff.mpr mv b a
  rw [Matrix.transpose_apply, translateMat_eq_pascal, Matrix.mul_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

end Triple

open OAI.NumberTheory.Transcendence.Tensor (bits bits_congr bits_prod)

namespace Triple

variable (M : Type) [Fintype M]

private theorem bits_double [Nonempty M] :
    bits (Fin (2 * Fintype.card M)) = bits M + 1 := by
  have e : Fintype.card (Fin (2 * Fintype.card M)) = Fintype.card (M × Bool) := by
    simp [mul_comm]
  rw [bits_congr (Fintype.equivOfCardEq e), bits_prod, Tensor.bits_bool]

theorem starts (L : ℕ) [Nonempty M] {size : ℝ}
    (hs : (2 * (Fintype.card M : ℝ)) ^ 4 ≤ Real.exp size) :
    Starts L (tensor M) size (catalystFee L M) := by
  have hM : 1 ≤ 2 * (Fintype.card M : ℝ) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast Fintype.card_pos (α := M))
  have hs0 : 0 ≤ size := Real.exp_le_exp.mp (by rw [Real.exp_zero]; exact (one_le_pow₀ hM).trans hs)
  have : Nonempty (Fin (Fintype.card M)) := ⟨⟨0, Fintype.card_pos⟩⟩
  refine ⟨_, _, _, passive_catalyst _ _ hs0 ?_, _, _, ?_, full_freight .., ?_, deg_catalyst M⟩
  · rw [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    exact (pow_le_pow_right₀ hM (by decide : 3 ≤ 4)).trans hs
  · apply fits_freight
    rw [Fintype.card_fin, Fintype.card_unit, Nat.cast_one, mul_one, ← sq, ← pow_mul]
    apply le_trans _ hs
    exact pow_le_pow_left₀ (by positivity)
      (le_mul_of_one_le_left (by positivity) (by norm_num)) 4
  · rw [gather_eq, gather_freight, Tensor.bits_subsingleton Unit,
      ← bits_congr (Fintype.equivFin M), bits_double, catalystFee]
    exact le_of_eq (by ring)

end Triple

/-! ## Block valuation -/

section
variable (M J : Type) [Fintype M] [Fintype J]

theorem gather_block :
    (blockShape M J).gather = 21 * bits (M × J) := by
  change 20 * bits Unit + bits (M × J) + 20 * bits (M × J) = _
  rw [Tensor.bits_subsingleton]
  ring

theorem res_unblock :
    Res (block M J) (tmul (Triple.tensor M) (freight J J Unit)) := by
  refine res_pull (fun _ => ()) id (fun b => b) (fun c => (c.1, c.2.1)) ?_
  rintro ⟨⟨⟨⟩, ⟨⟩⟩, ⟨a,i⟩, ⟨b,j,k⟩, c,l, ⟨⟩⟩
  simp [tmul, Triple.tensor, Shape.split, freight, block]
  split_ifs <;> grind

theorem starts_block [Nonempty M] [Nonempty J] (L : ℕ) {size : ℝ}
    (hs : (2 * (Fintype.card (M × J) : ℝ)) ^ 4 ≤ Real.exp size) :
    Starts L (block M J) (2 * size) (catalystFee L M) := by
  rw [Fintype.card_prod, Nat.cast_mul] at hs
  have hm : 1 ≤ (Fintype.card M : ℝ) := by exact_mod_cast Fintype.card_pos (α := M)
  have hj : 1 ≤ (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos (α := J)
  have hsJ : (Fintype.card J : ℝ)^4 ≤ Real.exp size := by
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) hs
    exact (le_mul_of_one_le_left (by positivity) hm).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hs0 : 0 ≤ size := Real.exp_le_exp.mp (by rw [Real.exp_zero]; exact (one_le_pow₀ hj).trans hsJ)
  have st : Starts L (Triple.tensor M) size (catalystFee L M) := by
    refine Triple.starts M L (le_trans ?_ hs)
    gcongr
    exact le_mul_of_one_le_right (by positivity) hj
  have sj : Starts L (freight J J Unit) size 0 :=
    Starts.of_full (full_freight ..) hs0 (fits_freight _ _ _ (by
      rw [Fintype.card_unit, Nat.cast_one, mul_one, ← sq, ← pow_mul]; exact hsJ))
  rw [two_mul]
  refine (st.prod sj).of_deg (res_unblock ..).deg ?_
  rw [gather_block, gather_prod st.nonempty sj.nonempty, Triple.gather_eq, gather_freight,
    Tensor.bits_subsingleton Unit, bits_prod]
  exact le_of_eq (by ring)

end

namespace Cuts

variable {ι M J : Type} [Fintype ι] [Fintype M] [Fintype J] [Nonempty M] [Nonempty J]
    (D : Cuts ι M J)

/-- Cutting criterion for a clock tensor to be a good starting
resource, given

* that the selected input and output blocks fit among the indices,
* simulation of an operator family,
* height-budget room for a polynomial in the input dimension,
* a loss allowance covering the catalyst fee and the bits lost in
  trimming to the selected block rows and columns.
-/
theorem starts (L : ℕ) {X : Shape} {T : X.Idx → ℂ} (w : X.W)
    (inCode : X.A → ι → ℕ) (outCode : X.C → ι → ℕ)
    (hin : ∀ x, ∃ a, inCode a = D.input x)
    (hout : ∀ y, ∃ c, outCode c = D.output y)
    (sim : ∀ m j l (e : D.Choices), ∃ f : X.B → ℂ, ∀ a c,
      ∑ b, f b * T (w, a, b, c) =
        ∏ u, op 0 (D.offset m j l u + e u) (e u) (outCode c u) (inCode a u))
    {size loss : ℝ}
    (hs : (2 * (Fintype.card X.A : ℝ)) ^ 4 ≤ Real.exp (size / 2))
    (hl : X.gather - loss ≤ 21 * bits (M × J) - catalystFee L M) :
    Starts L T size loss := by
  choose inlet hi using hin
  choose outlet ho using hout
  have card := Fintype.card_le_of_injective inlet
    (fun x y h => D.input_inj (by rw [← hi x, ← hi y, h]))
  have st := starts_block M J L (le_trans (by gcongr) hs)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at st
  refine st.of_deg (D.deg_block w inlet outlet ?_) (by rwa [gather_block])
  intro m j l e
  obtain ⟨f, hf⟩ := sim m j l e
  exact ⟨f, fun x y => by rw [hf, hi, ho]; rfl⟩

end Cuts

/-! ## Unpacking a bundle

Relating the beginning obligation for a bundle to the one for
its slow clocks. -/

section

variable {L : ℕ} (p : Pace L) (d : Type) [Fintype d]

set_option backward.isDefEq.respectTransparency false in
theorem Bundle.unpack (b : Bundle) :
    Res (b.tensor p d) (tmul (slowTensor p d) (freight b.A b.A b.W)) := by
  refine res_pull Prod.snd id id id ?_
  intro y
  simp [tensor, tensorOver, tmul, split, freight, slowTensor]

theorem Bundle.gather_unpack (b : Bundle) :
    (b.shape p d).gather = ((slowShape p d).prod (freightShape b.A b.A b.W)).gather := by
  change _ = 20 * bits (Unit × b.W) +
    bits (SlowMono p d × b.A) + 20 * bits (SlowMono p d × b.A × b.W)
  rw [bits_prod Unit, Tensor.bits_subsingleton Unit, zero_add]
  rfl

theorem Bundle.starts (b : Bundle) (hb : b.Small p)
    {loss : ℝ} (h : Starts L (slowTensor p d) (p.light / 2) loss) :
    Starts L (b.tensor p d) p.light loss := by
  have hs : 0 ≤ p.light := by unfold Pace.light; positivity
  have hf : Fits (freightShape b.A b.A b.W) (p.light / 2) := by
    apply fits_freight
    have hw : 1 ≤ (Fintype.card b.W : ℝ) := by exact_mod_cast Fintype.card_pos (α := b.W)
    have ha : (Fintype.card b.A : ℝ) ≤ Real.exp (p.light / 100) :=
      le_trans (le_mul_of_one_le_right (by positivity) hw) hb
    rw [mul_assoc]
    calc
      _ ≤ (Real.exp (p.light / 100) * Real.exp (p.light / 100))^2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul ha hb (by positivity) (by positivity)) _
      _ ≤ _ := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        push_cast
        linarith
  have hs := h.prod (Starts.of_full (full_freight ..) (by positivity) hf)
  rw [add_halves, add_zero] at hs
  exact hs.of_deg (b.unpack p d).deg (by rw [gather_unpack])

end
end OAI.NumberTheory.Transcendence.CurvePeriods.Seed
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Seed_Interpolation
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interpolation at the diagonal

Integers on the diagonal of an m-box, with rectangular jets.
With well-separated side lengths D_i, p^m such points will see every
polynomial in the box already at depths only slightly above D_i/p.

This supplies the separation/spanning step in P6 §i9 without an
intersection estimate. We work at an auxiliary small prime p. Reading
one base-p digit at a time, we can distinguish the polynomial in the
first variable mod p from jets at the p residues. The slop in depth
there gives enough p-adic precision to run recursively in the other
variables.

The application is to characteristic zero: `Diagonal.interpolate`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Seed

namespace Diagonal

/-! ## Univariate via all residues -/

section
open Polynomial

private theorem finite_jets {F : Type} [Field F] [Fintype F] (f : F[X])
    (b : ℕ) (small : f.natDegree < Fintype.card F * b)
    (h : ∀ x : F, ∀ j < b, (taylor x f).coeff j = 0) :
    f = 0 := by
  have dvd (x : F) : (X - C x)^b ∣ f := by
    have := map_dvd (taylorAlgHom (-x)) (X_pow_dvd_iff.mpr (h x))
    simpa [taylor_taylor, sub_eq_add_neg] using this
  have prod : (∏ x : F, (X-C x)^b) ∣ f := by
    refine Finset.prod_dvd_of_coprime (fun x _ y _ hxy => ?_) (fun x _ => dvd x)
    exact (pairwise_coprime_X_sub_C Function.injective_id hxy).pow
  by_contra hne
  have large := natDegree_le_of_dvd prod hne
  rw [natDegree_prod_of_monic _ _ (fun x _ => (monic_X_sub_C x).pow b)] at large
  apply small.not_ge
  simpa [natDegree_pow] using large

private theorem digits {p d b : ℕ} (hp : p.Prime) (hd : d ≤ p*b)
    (f : Fin d → ℤ)
    (h : ∀ r : ℕ, r < p → ∀ j < b,
      (p : ℤ) ∣ ∑ i, pascal (r : ℤ) j i.val * f i)
    (i : Fin d) : (p : ℤ) ∣ f i := by
  have : Fact p.Prime := ⟨hp⟩
  let c := Int.castRingHom (ZMod p)
  let g := polyOfCoeffs (c ∘ f)
  have hg : g.natDegree < d := polyOfCoeffs_natDegree _ (by have := i.isLt; omega)
  have eq : g = 0 := by
    apply finite_jets g b
    · rw [ZMod.card]
      exact hg.trans_le hd
    intro x j hj
    have hw : c (∑ i, pascal (x.val : ℤ) j i.val * f i) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (h x.val x.val_lt j hj)
    simp only [map_sum, map_mul, map_pascal, map_natCast, ZMod.natCast_zmod_val] at hw
    rw [pascal_apply _ _ _ hg]
    simpa only [g, polyOfCoeffs_coeff, Function.comp_apply] using hw
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  have hc : g.coeff i = c (f i) := polyOfCoeffs_coeff (c ∘ f) i
  rw [eq, coeff_zero] at hc
  exact hc.symm
end

/-!
## Recursive argument

We prove a quantitative form of injectivity over ℤ (`Bound`). From high
divisibility of the data for a box polynomial f, we must recover at
least one digit (mod p); repeating gives the estimate.

By univariate interpolation mod p on the first variable, it suffices
to detect mod p a slice (a jet in that variable alone at an integer
residue r). For t ≡ r mod p, shift first-coordinate jets from t back
to r; although we do not have the whole derivative list, we have
enough slack to approximate p-adically, and now the slice's
remaining-coordinate jets at these centers t are highly divisible.

On the renormalized box with first variable omitted and translated
and scaled remaining variables, t is a good full set of centers
again, so induction supplies the claim for the slice.
-/
variable {p m : ℕ}

section
variable {D : Fin (m+1) → ℕ}

private theorem jet_sliceAt (r t : ℤ) (d : ℕ) (j : Fin m → ℕ)
    (f : Monos D → ℤ) :
    boxJet (fun _ => t) j (sliceAt r d f) =
      ∑ e : Fin (D 0), pascal (r-t) d e.val *
        boxJet (fun _ => t) (Fin.cons e.val j) f := by
  simp only [boxJet, sliceAt, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_comm,
      ← (Fin.consEquiv (fun i => Fin (D i))).sum_comp,
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [show pascal r d i.val = _ from
      (congrArg (fun x => pascal x d i.val) (sub_add_cancel r t).symm).trans
        (pascal_add _ _ d i),
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [jetRow, Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  ring!
end

variable {D J : Fin m → ℕ}

/-- It suffices to detect the input modulo p. -/
private theorem bound_of_one (hp : p.Prime)
    (h : ∀ f : Monos D → ℤ, vanish p J f ((∑ i, D i) + 1) → ∀ a, (p : ℤ) ∣ f a) :
    Bound p D J := by
  have p0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro f hf a
    have hf1 : vanish p J f ((∑ i, D i)+1) :=
      fun t ht j hj => dvd_trans (pow_dvd_pow _ (by omega)) (hf t ht j hj)
    choose g hg using h f hf1
    rw [pow_succ', hg a, mul_dvd_mul_iff_left p0]
    refine ih g ?_ a
    intro t ht j hj
    specialize hf t ht j hj
    have lin : boxJet (fun _ => (t : ℤ)) j f = p * boxJet (fun _ => (t : ℤ)) j g := by
      unfold boxJet
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [hg, mul_left_comm]
    rwa [lin, ← Nat.add_assoc, pow_succ', mul_dvd_mul_iff_left p0] at hf

/-- From the bound, work on a residue class of centers by rescaling. -/
private theorem Bound.on_residue (hp : p.Prime) (h : Bound p D J)
    (r : ℤ) (f : Monos D → ℤ)
    (hf : ∀ u : ℕ, u < p^m → ∀ j, (∀ i, j i < J i) →
      (p : ℤ)^(2*(∑ i, D i)+1) ∣ boxJet (fun _ => (p : ℤ)*u + r) j f)
    (a : Monos D) : (p : ℤ) ∣ f a := by
  let g (b : Monos D) :=
    (p : ℤ)^(∑ i, inds b i) * boxJet (fun _ => r) (inds b) f
  have vg : vanish p J g ((∑ i, D i) + ((∑ i, D i)+1)) := by
    intro u hu j hj
    unfold g
    rw [boxJet_scale, ← boxJet_add, ← Nat.add_assoc, ← two_mul]
    exact dvd_mul_of_dvd_right (hf u hu j hj) _
  have v (b : Monos D) : (p : ℤ) ∣ boxJet (fun _ => r) (inds b) f := by
    have le : (∑ i, inds b i) ≤ ∑ i, D i :=
      Finset.sum_le_sum fun i _ => (b i).isLt.le
    have p0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply (mul_dvd_mul_iff_left (pow_ne_zero (∑ i, inds b i) p0)).mp
    rw [← pow_succ]
    exact dvd_trans (pow_dvd_pow _ (Nat.succ_le_succ le)) (h _ _ vg b)
  rw [← boxJet_zero a f, ← neg_add_cancel (fun _ => r), boxJet_add]
  exact Finset.dvd_sum fun b _ => dvd_mul_of_dvd_right (v b) _

private theorem Room.tail {D J : Fin (m+1) → ℕ}
    (h : Room p D J) :
    Room p (fun i => D i.succ) (fun i => J i.succ) := by
  intro i
  simpa [Fin.sum_univ_succ] using h i.succ

private theorem bound (hp : p.Prime) (room : Room p D J) : Bound p D J := by
  induction m with
  | zero =>
    intro n f hf a
    have h := hf 0 (by simp) (inds a) (by intro i; exact Fin.elim0 i)
    simpa only [Nat.cast_zero, ← Pi.zero_def, boxJet_zero, Finset.univ_eq_empty,
      Finset.sum_empty, zero_add] using h
  | succ m ih =>
    obtain ⟨b, cover, loss⟩ := room 0
    simp [Fin.sum_univ_succ] at loss
    apply bound_of_one hp
    intro f hf a
    obtain ⟨⟨i,a'⟩, rfl⟩ := (Fin.consEquiv (fun k => Fin (D k))).surjective a
    refine digits hp cover (fun x => f (Fin.cons x a')) ?_ i
    intro r hr d hd
    change (p : ℤ) ∣ sliceAt r d f a'
    apply (ih room.tail).on_residue hp r
    intro u hu j hj
    rw [jet_sliceAt]
    apply Finset.dvd_sum
    intro e _
    by_cases low : e.val < J 0
    · -- Low jets known at the nearby center.
      have ht : p*u+r < p^(m+1) := calc
        _ < p*u+p := Nat.add_lt_add_left hr _
        _ ≤ _ := by rw [← Nat.mul_succ, pow_succ']; exact Nat.mul_le_mul_left _ hu
      have ok : ∀ k : Fin (m+1), Fin.cons (α := fun _ => ℕ) e.val j k < J k := by
        intro k
        cases k using Fin.cases with
        | zero => simpa using low
        | succ k => simpa using hj k
      have near := hf _ ht _ ok
      rw [Nat.cast_add, Nat.cast_mul, Fin.sum_univ_succ] at near
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (by omega)) near) _
    · -- For high ones we can afford the shift error.
      refine dvd_mul_of_dvd_left ?_ _
      rw [pascal, show (r:ℤ)-(p*u+r) = p*(-(u:ℤ)) by ring, mul_pow]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _

end Diagonal

/-! ## Interpolation over ℂ -/
section
variable {I S R : Type} [Fintype I] (D J : I → ℕ)

variable [DecidableEq I]

theorem Reads.decoder [Fintype S] {D J : I → ℕ} {center : S → I → ℂ}
    (h : Reads D J center) :
    ∃ dec : Monos D → S × Monos J → ℂ, ∀ a b : Monos D,
      ∑ w, dec a w * jetRow (center w.1) (inds w.2) b = if a = b then 1 else 0 := by
  classical
  let A := jetMatrix D J center
  have hinj : Function.Injective (Matrix.toLin' A) := h
  obtain ⟨g,hg⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let B := LinearMap.toMatrix' g
  have he : B * A = 1 := by
    apply Matrix.toLin'.injective
    simpa [Matrix.toLin'_mul, B]
  exact ⟨fun a w => B a w, fun a b => by
    simpa [Matrix.mul_apply, A, jetMatrix, Matrix.one_apply]
      using congrArg (fun M => M a b) he⟩

end

namespace Diagonal

variable {p m : ℕ} {D J : Fin m → ℕ}

private theorem diagonal (hp : p.Prime) (room : Room p D J) :
    Reads D J (fun (t : Fin (p^m)) _ => (t.val : ℂ)) := by
  let A := jetMatrix D J (fun (t : Fin (p^m)) _ => (t.val : ℤ))
  have int : Function.Injective A.mulVec := by
    apply (injective_iff_map_eq_zero A.mulVecLin).mpr
    intro f hf
    funext a
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (f a).natAbs hp.one_lt
    have dvd : (p : ℤ)^n ∣ f a := by
      refine bound hp room n f ?_ a
      intro t ht j hj
      rw [show boxJet (fun _ => (t : ℤ)) j f = 0 from
        congrFun hf (⟨t, ht⟩, fun i => ⟨j i, hj i⟩)]
      exact dvd_zero _
    change f a = 0
    by_contra he
    exact hn.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero dvd he)
  rw [Reads, Matrix.mulVec_injective_iff]
  rw [Matrix.mulVec_injective_iff] at int
  convert linearIndependent_algebraMap_comp_iff (S := ℂ) |>.mpr int using 1
  all_goals try with_reducible_and_instances rfl
  ext a ⟨t,j⟩
  simp only [A, jetMatrix, Matrix.col_apply, Matrix.of_apply, Function.comp_apply, map_jetRow]
  simp [Function.comp_def]

/-- If the centers include the first p^m naturals on the diagonal, then
jets determine every polynomial in the box, given separation and depth. -/
theorem interpolate (hp : p.Prime) (room : Room p D J)
    {S : Type} (center : S → Fin m → ℂ)
    (hc : ∀ t : ℕ, t < p^m → ∃ s, center s = fun _ => (t : ℂ)) :
    Reads D J center := by
  intro f g he
  apply diagonal hp room
  funext w
  obtain ⟨s, hs⟩ := hc w.1.val w.1.isLt
  have hs' : boxJet (center s) (inds w.2) f = boxJet (center s) (inds w.2) g :=
    congrFun he (s, w.2)
  rw [hs] at hs'
  exact hs'

end Diagonal

theorem isOpen_reads {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (D J : I → ℕ) :
    IsOpen {center : S → I → ℂ | Reads D J center} := by
  simp only [Reads, Matrix.mulVec_injective_iff]
  have cont : Continuous (fun center : S → I → ℂ => (jetMatrix D J center).col) := by
    refine continuous_pi fun a => continuous_pi fun w => ?_
    simp only [Matrix.col_apply, jetMatrix, Matrix.of_apply, jetRow, pascal]
    fun_prop
  have h : IsOpen {f : Monos D → (S × Monos J → ℂ) | LinearIndependent ℂ f} :=
    isOpen_setOfPred_linearIndependent
  exact h.preimage cont

section

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] {D J : I → ℕ}
  {center : S → I → ℂ}

theorem Reads.row (h : Reads D J center) (f : Monos D → ℂ) :
    ∃ c : S × Monos J → ℂ, ∀ b : Monos D,
      ∑ w, c w * jetRow (center w.1) (inds w.2) b = f b := by
  obtain ⟨dec, hd⟩ := h.decoder
  refine ⟨fun w => ∑ a, f a * dec a w, fun b => ?_⟩
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hd]
  simp

/-- Express any translated differential operator of specified orders
using the list of centers & jets that interpolates. -/
theorem Reads.expand_op (h : Reads D J center) (x : I → ℂ) (a : I → ℕ) :
    ∃ c : S × Monos J → ℂ, ∀ (b k : I → ℕ) (u : Monos D),
      ∏ i, op (x i) (a i) (b i) (k i) (u i).val =
      ∑ w, c w * ∏ i, op (center w.1 i) (w.2 i).val (b i) (k i) (u i).val := by
  obtain ⟨c,hc⟩ := h.row (jetRow x a)
  refine ⟨c, fun b k u => ?_⟩
  let v : Monos D := fun i =>
    ⟨(u i).val - (k i - b i), lt_of_le_of_lt (Nat.sub_le ..) (u i).isLt⟩
  simp only [op_flat, Finset.prod_mul_distrib]
  change _ * jetRow x a v = _
  rw [← hc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end

end OAI.NumberTheory.Transcendence.CurvePeriods.Seed
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Seed_Start
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inl _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inr _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Seed startup

Build good starting resources following §i9; we combine

* the tropical cutting criterion to pick up labels on every clock,
* interpolation on the scalar register so we can simulate enough
  operators for cutting at the desired resolution,
* quantitative estimates on bit yields.

The tightest loss comes from scalar cutting. The budget is 0.60R,
the catalyst fee roughly 0.555R. We have to minimize other losses;
even one bit per clock would be enormous. This is why we can afford
to pay one extra catalyst bit for a **joint** label, not separately
for each clock. And it's why we do the bit calculations for cutting
very closely: per-clock trimming losses will be O(1/m²).

We can analyze slow clocks more generously. Still, there are
exponentially many samples, so we respect all combinatorics here
too (simplex vs. box).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Seed

open Filter Topology Pace Shape
open OAI.NumberTheory.Transcendence.Tensor (bits bits_eq bits_pi bits_fun bits_prod)

/-! ## Bits -/

theorem bits_on_fun (X Y : Type) [Fintype X] :
    bits (X → Y) = Fintype.card X * bits Y := by
  rw [bits_fun, Nat.card_eq_fintype_card]

theorem bits_compare {X Y : Type} [Fintype X] [Fintype Y] {δ : ℝ}
    (hδ : 0 ≤ δ)
    (h : (Fintype.card X : ℝ) ≤ Fintype.card Y * (1 + δ)) :
    bits X ≤ bits Y + 2 * δ := by
  rcases isEmpty_or_nonempty X with _|_
  · rw [Tensor.bits_subsingleton]
    exact add_nonneg (Tensor.bits_nonneg _) (by positivity)
  have hx : 0 < (Fintype.card X : ℝ) := by positivity
  have hy := pos_of_mul_pos_left (hx.trans_le h) (by positivity)
  rw [bits_eq, bits_eq]
  apply le_trans (Real.logb_le_logb_of_le (by norm_num) hx h)
  rw [Real.logb_mul hy.ne' (by positivity)]
  gcongr
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
  apply le_trans (Real.log_le_sub_one_of_pos (by positivity))
  linarith only [mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos
    (by norm_num : (0:ℝ) < 2)) hδ]

theorem bits_compare_nat {X Y : Type} [Fintype X] [Fintype Y]
    (h : Fintype.card X ≤ Fintype.card Y) : bits X ≤ bits Y := by
  simpa using bits_compare (X := X) (Y := Y) (le_refl 0) (by simpa)

theorem bits_pow2 (a : ℕ) :
    bits (Fin (2^a)) = (a : ℝ) := by
  rw [bits_eq, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow]
  norm_num

theorem bits_compare_fin {a b : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : (a : ℝ) ≤ b * (1 + δ)) : bits (Fin a) ≤ bits (Fin b) + 2*δ :=
  bits_compare hδ (by simpa)

theorem bits_block {s : ℕ} (hs : 0 < s) (t : ℕ) :
    bits (Fin ((s + 2)*t)) ≤ bits (Fin (s*t)) + 4 / s := by
  rw [show (4 : ℝ) / s = 2 * (2 / s) by ring]
  apply bits_compare_fin (by positivity)
  push_cast
  apply le_of_eq
  field_simp

theorem bits_simplex (d : Type) [Fintype d] (n : ℕ) :
    bits (Simplex d n) ≤ Fintype.card d * bits (Fin (n+1)) := by
  classical
  rw [← bits_on_fun]
  let enc (x : Simplex d n) (j : d) : Fin (n+1) := ⟨x.val j, Nat.lt_succ_of_le (x.le j)⟩
  exact bits_compare_nat (Fintype.card_le_of_injective enc
    (fun _ _ h => Simplex.ext (funext fun j => congrArg Fin.val (congrFun h j))))

/-- Splitting simplex coordinates into high part (simplex) and
low part (box): exact bit upper bound. -/
theorem bits_simplex_split (d : Type) [Fintype d] {n k q : ℕ} (hq : 0 < q) (hn : n ≤ k * q) :
    bits (Simplex d n) ≤ bits (Simplex d k) + Fintype.card d * bits (Fin q) := by
  classical
  have := Fin.pos_iff_nonempty.mp hq
  let enc (x : Simplex d n) : Simplex d k × (d → Fin q) :=
    (⟨fun j => x.val j / q, Nat.le_of_mul_le_mul_right (by
      rw [Finset.sum_mul]
      exact (Finset.sum_le_sum fun _ _ => Nat.div_mul_le_self _ _).trans (x.bound.trans hn)) hq⟩,
     fun j => ⟨_, Nat.mod_lt (x.val j) hq⟩)
  rw [← bits_on_fun, ← bits_prod]
  apply bits_compare_nat
  refine Fintype.card_le_of_injective enc fun x y h => Simplex.ext (funext fun j => ?_)
  simpa [enc, Nat.mod_add_div] using congrArg
    (fun z : Simplex d k × (d → Fin q) => (z.2 j).val + q * z.1.val j) h

variable {L : ℕ}

/-! ## Slow-clock cuts -/

namespace SlowCuts

theorem s_pos (L : ℕ) : 0 < s L := by unfold s; positivity
theorem k_pos (L : ℕ) : 0 < k L := pow_pos (s_pos _) _

variable (d : Type) [Fintype d]

variable {d} {p : Pace L} {t : Samples L → ℕ}

namespace FitsLen

variable (f : FitsLen d p t)
include f

theorem pos (i) : 0 < t i :=
  Nat.pos_of_ne_zero fun he =>
    (slowLen_pos p i).ne' (by rw [f.len, he, mul_zero, mul_zero])

theorem input_le (x : Blocks d L × Inner d t) (i) :
    ∑ z, (cuts d t).input x (i,z) ≤ slowLen p i := by
  rw [f.len]
  calc
    _ ≤ ∑ z : d, ((x.1 i).val z + 2) * ((s L + 1) * t i) :=
      Finset.sum_le_sum fun z _ => (Cut.input_lt (x.2 i z).isLt).le
    _ ≤ _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm _ 2]
      gcongr
      exact (x.1 i).bound

theorem output_le (x : Blocks d L × Inner d t) (i) :
    ∑ z, (cuts d t).output x (i,z) ≤ slowLen p i :=
  le_trans (Finset.sum_le_sum fun z _ => (Cut.preceding (x.2 i z).isLt).le) (f.input_le x i)

private theorem margin (i) :
    (1 + 20 * Fintype.card d) * k L * t i ≤ slowGrowth p i := by
  rw [slowGrowth, f.len, Nat.le_div_iff_mul_le (by positivity)]
  calc
    _ ≤ 2 ^ (L^2) * k L * t i * (2 ^ (L^2))^5 := by gcongr; exact f.big
    _ = k L * (s L * t i) := by rw [s]; ring
    _ ≤ _ := by gcongr <;> omega

omit [Fintype d] f in
private theorem bound (L : ℕ) :
    2 * (s L + 1) + 4 * (s L + 1)^2 ≤ 20 * k L := by
  rw [k]
  nlinarith [s_pos L]

theorem order (b : Blocks d L) (j l : Inner d t) (e : (cuts d t).Choices) (i) :
    ∑ z, ((cuts d t).offset b j l (i,z) + (e (i,z)).val) ≤ slowGrowth p i := by
  refine le_trans ?_ (f.margin i)
  calc
    _ ≤ ∑ z, ((b i).val z + 20 * k L) * t i := Finset.sum_le_sum fun z _ => by
      apply le_trans (Nat.add_le_add ((cuts d t).offset_le ..) (Nat.lt_succ_iff.mp (e (i,z)).isLt))
      rw [Cut.budget, ← add_mul, ← add_mul, add_assoc]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_left (bound L) _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      apply le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (b i).bound _))
      exact le_of_eq (by ring)

theorem simulate (b : Blocks d L) (j l : Inner d t) (e : (cuts d t).Choices) :
    ∃ w : (slowShape p d).B → ℂ, ∀ a c,
      ∑ o, w o * slowTensor p d ((), a, o, c) =
        ∏ u, op 0 ((cuts d t).offset b j l u + e u) (e u) (index d p c u) (index d p a u) := by
  classical
  let b' : (slowShape p d).B := fun i =>
    (⟨_, f.order b j l e i⟩, ⟨fun z => (e (i,z)).val,
      le_trans (Finset.sum_le_sum fun _ _ => Nat.le_add_left ..) (f.order b j l e i)⟩)
  refine ⟨fun o => if o = b' then 1 else 0, fun a c => ?_⟩
  rw [Fintype.prod_prod_type]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

private theorem len_le (i) :
    slowLen p i ≤ k L * ((s L + 2)*t i) := by
  have hd : 4 * Fintype.card d ≤ s L :=
    le_trans (by have := f.big; omega) (Nat.le_self_pow (by decide : 6 ≠ 0) (2 ^ (L^2)))
  rw [f.len, ← mul_assoc, ← mul_assoc _ (s L + 2)]
  apply Nat.mul_le_mul_right
  rw [k]
  nlinarith [s_pos L]

theorem nonempty_part (i) : Nonempty (Fin (s L * t i)) :=
  Fin.pos_iff_nonempty.mp (mul_pos (s_pos _) (f.pos _))

theorem bit_loss :
    bits (SlowMono p d) ≤ bits (Blocks d L × Inner d t) + 4 * Fintype.card d := by
  have := f.nonempty_part
  have sm : m L ≤ s L := by
    rw [s, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.le_self_pow (by decide : 2 ≠ 0) L).trans
      (Nat.le_mul_of_pos_right _ (by decide)))
  rw [bits_prod, SlowMono, Blocks, Inner, bits_pi, bits_pi, bits_pi]
  refine le_trans (Finset.sum_le_sum fun i _ =>
    bits_simplex_split d (mul_pos (by omega) (f.pos i)) (f.len_le i)) ?_
  rw [Finset.sum_add_distrib, add_assoc]
  gcongr
  simp only [bits_on_fun]
  refine le_trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (bits_block (s_pos L) (t i)) (Nat.cast_nonneg _)) ?_
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Samples,
    Fintype.card_fin, nsmul_eq_mul]
  gcongr 1
  have := s_pos L
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sm) (by positivity))
  exact le_of_eq (by ring)

theorem starts
    (hs : (2 * (Fintype.card (SlowMono p d) : ℝ))^4 ≤ Real.exp (p.light / 2 / 2))
    (hl : catalystFee L (Blocks d L) + 84 * Fintype.card d ≤ (L : ℝ)^10) :
    Starts L (slowTensor p d) (p.light / 2) ((L : ℝ)^10) := by
  classical
  have := f.nonempty_part
  refine (cuts d t).starts L () (index d p) (index d p) ?_ ?_ f.simulate hs ?_
  · exact fun x => ⟨fun i => ⟨_, f.input_le x i⟩, rfl⟩
  · exact fun x => ⟨fun i => ⟨_, f.output_le x i⟩, rfl⟩
  · rw [gather, slowShape]
    dsimp only
    rw [Tensor.bits_subsingleton]
    linarith only [f.bit_loss, hl]

end FitsLen

variable (d)

theorem block_bits (L : ℕ) :
    bits (Blocks d L) ≤ m L * (Fintype.card d * (12 * (L : ℝ)^2 + 1)) := by
  rw [Blocks, bits_on_fun, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ((bits_simplex d _).trans ?_) (by positivity)
  gcongr
  have h := bits_pow2 (12*L^2+1)
  push_cast at h
  rw [← h]
  refine bits_compare_nat ?_
  rw [Fintype.card_fin, Fintype.card_fin, pow_succ,
    show 12*L^2 = L^2*6*2 by ring, pow_mul, pow_mul 2]
  exact (Nat.add_le_add_left (k_pos L) _).trans_eq (mul_two (k L)).symm

theorem eventually_fee :
    ∀ᶠ L : ℕ in atTop,
      catalystFee L (Blocks d L) + 84 * Fintype.card d ≤ (L : ℝ)^10 := by
  filter_upwards [(bend_small 2).eventually (ge_mem_nhds zero_lt_one),
    (bend_small 0).eventually (ge_mem_nhds zero_lt_one),
    tendsto_bend.eventually (ge_mem_nhds zero_lt_one),
    (tendsto_pow_atTop (by decide : 10 ≠ 0)).eventually_ge_atTop (21+92*Fintype.card d)]
    with L h2 h0 hb hl
  have hL : 21 + 92 * Fintype.card d ≤ (L : ℝ)^10 := by exact_mod_cast hl
  unfold catalystFee
  have hd := Nat.cast_nonneg (α := ℝ) (Fintype.card d)
  linarith only [mul_le_mul_of_nonneg_left (block_bits d L) (bend_nonneg L),
    mul_le_mul_of_nonneg_right h2 hd, mul_le_mul_of_nonneg_right h0 hd, hd, hb, hL]

theorem eventually_starts :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L,
      Starts L (slowTensor p d) (p.light / 2) ((L : ℝ)^10) := by
  filter_upwards [eventually_fee d, tendsto_m.eventually_ge_atTop (1+20*Fintype.card d)] with L hl hb
  have := k_pos L
  filter_upwards [eventually_dvd L (d := (k L + 2*Fintype.card d) * (s L + 1)) (by positivity),
    (((Sublight.const 2).mul (slowMono_sublight d L)).pow 4).bound
      (by norm_num : (0:ℝ) < 1/4)] with p hd hs
  choose t ht using fun i => show _ ∣ slowLen p i from dvd_mul_of_dvd_right (hd i) _
  have f : FitsLen d p t :=
    ⟨fun i => (ht i).trans (mul_assoc ..), hb.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide : 2 ≠ 0) _))⟩
  exact f.starts (hs.trans_eq (congrArg Real.exp (by ring))) hl

end SlowCuts

/-! ## Bundle results -/

theorem bundle_starts (d : Type) [Fintype d] :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, ∀ b : Bundle, b.Small p →
      Starts L (b.tensor p d) p.light ((L : ℝ)^10) := by
  filter_upwards [SlowCuts.eventually_starts d] with L h
  filter_upwards [h] with p hp b hb
  exact b.starts p d hb hp

theorem bundle_passive (d : Type) [Fintype d] (L : ℕ) :
    ∀ᶠ p in fast L, ∀ b : Bundle, b.Small p →
      Passive L (b.tensor p d) p.light (b.shape p d).gather := by
  filter_upwards [eventually_bundle_card d L, (slowHeight_sublight d L).bound_one] with p hc hh b hb
  exact {
    card := (hc b hb).trans (Real.exp_le_exp.mpr (by linarith [p.light_pos]))
    norm z := (norm_bundle p d b z).trans hh
    integer z := Subring.mem_bot.mpr ⟨_, b.map_tensorOver p d (Int.castRingHom ℂ) z⟩
    price := price_gather L _
  }

/-! ## Reading the scalar clocks

To obtain startup operators, we use a large family of actual
shifts for diagonal interpolation. Our choice of variables
will realize every desired point on the diagonal, by radix
digits as lane-offsets.
-/

theorem radix {b n t : ℕ} (h : t < b^n) :
    ∃ z : Fin n → Fin b, (t : ℂ) = ∑ i, ((z i).val : ℂ) * (b : ℂ) ^ i.val := by
  obtain ⟨z,hz⟩ := finFunctionFinEquiv.surjective (⟨t,h⟩ : Fin (b^n))
  have he := (finFunctionFinEquiv_apply z)
  rw [hz] at he
  exact ⟨z, by exact_mod_cast he⟩

theorem eventually_tail (L : ℕ) :
    ∀ᶠ p in fast L, ∀ i, 4 * (∑ j, if i < j then p.D j else 0) ≤ extra p i := by
  filter_upwards [D_tail_le L (↑((2:ℕ) ^ (L^2) * 4) : ℝ)] with p hp i
  have h : 2 ^ (L^2) * 4 * ∑ j ∈ Finset.Ioi i, p.D j ≤ p.D i := by exact_mod_cast hp i
  rw [← Finset.sum_filter, show Finset.univ.filter (i < ·) = Finset.Ioi i by ext; simp,
    extra, Nat.le_div_iff_mul_le (by positivity), mul_comm, ← mul_assoc]
  exact h

theorem eventually_readable (hL : 0 < L) :
    ∀ᶠ p in fast L, ∃ x, Readable p x := by
  obtain ⟨q,hq,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * 2 ^ (L^2)) (by positivity)
  filter_upwards [eventually_tail L, eventually_dvd L hq.pos] with p ht hd
  let x : Vars L → ℂ := fun v => (K L 0 : ℂ) ^ v.1.val
  refine ⟨x, Diagonal.interpolate hq ?_ _ ?_⟩
  · intro i
    refine ⟨p.D i / q, (Nat.mul_div_cancel' (hd i)).ge, ?_⟩
    have h : 2 * (p.D i / q) ≤ extra p i := by
      rw [extra, Nat.le_div_iff_mul_le (by positivity), mul_right_comm]
      exact le_trans (Nat.mul_le_mul_right _ hlo.le) (Nat.mul_div_cancel' (hd i)).le
    have aux {a b c d : ℕ} : 2*a ≤ c → 4*b ≤ c → c ≤ d → a + 2*b ≤ min c d := by omega
    exact aux h (ht i) (extra_le p i)
  · intro t ht
    have hq' : q ≤ 2 ^ (3 * L^2) := by
      apply le_trans hhi
      rw [← pow_succ', ← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by have := pow_pos hL 2; omega)
    have h : t < K L 0 ^ r L := lt_of_lt_of_le ht (le_trans (Nat.pow_le_pow_left hq' _) (by
      rw [← pow_mul, mul_right_comm]; exact K_lower hL 0))
    obtain ⟨z,hz⟩ := radix h
    exact ⟨fun i => ⟨(z i).val, by constructor <;> omega⟩, funext fun _ => by simp [step, x, hz]⟩

theorem push_weights {A B : Type} [Fintype A] [Fintype B] (f : A → B) (w : A → ℂ) :
    ∃ v : B → ℂ, ∀ t : B → ℂ, ∑ b, v b * t b = ∑ a, w a * t (f a) := by
  classical
  refine ⟨fun b => ∑ a, if f a = b then w a else 0, fun t => ?_⟩
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem Readable.simulate {p : Pace L} {x : Vars L → ℂ}
    (h : Readable p x) (a e : Cells L → Samples L → ℕ)
    (he : ∀ c i, e c i ≤ extra p i) :
    ∃ w : (scalarShape p 0).B → ℂ, ∀ u v,
      ∑ b, w b * scalarAt p 0 x ((), u, b, v) =
        ∏ c, ∏ i, op 0 (a c i) (e c i) (v c i).val (u c i).val := by
  choose g hg using fun c => Reads.expand_op h (fun _ => 0) (a c)
  let f (j : Cells L → Offset L 0 × Monos (extra p)) : (scalarShape p 0).B :=
    fun c => ((j c).1, fun i =>
      ⟨((j c).2 i).val, e c i,
        ((j c).2 i).isLt.le.trans (extra_le_growth ..),
        (he c i).trans (Nat.le_add_left ..)⟩)
  obtain ⟨w,hw⟩ := push_weights f (fun j => ∏ c, g c (j c))
  refine ⟨w, fun u v => ?_⟩
  rw [hw]
  rw [Finset.prod_congr rfl (fun c _ => hg c (e c) (fun i => (v c i).val) (u c)), Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]
  rfl

/-! ## Scalar cutting -/

namespace ScalarCuts

theorem s_pos (L : ℕ) : 0 < s L := pow_pos (m_pos _) _

theorem k_pos (L : ℕ) : 0 < k L := by have := s_pos L; unfold k; positivity

variable {p : Pace L} {t : Samples L → ℕ}

namespace FitsLen

variable (f : FitsLen p t)
include f

theorem pos (i) : 0 < t i :=
  Nat.pos_of_ne_zero fun he => (p.D_pos i).ne' (by rw [f.len, he, mul_zero, mul_zero])

theorem nonempty_part (i) : Nonempty (Fin (s L * t i)) :=
  Fin.pos_iff_nonempty.mp (mul_pos (s_pos _) (f.pos _))

theorem input_lt (x : Blocks L × Inner t) (c : Cells L) (i : Samples L) :
    (cuts t).input x (c,i) < p.D i := by
  rw [f.len]
  exact (Cut.input_lt (x.2 c i).isLt).trans_le
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ (x.1 c i).isLt))

theorem output_lt (x : Blocks L × Inner t) (c : Cells L) (i : Samples L) :
    (cuts t).output x (c,i) < Dplus p i :=
  (Cut.preceding (x.2 c i).isLt).trans ((f.input_lt x c i).trans_le (D_le_Dplus ..))

theorem budget (i) : Cut.budget (s L) (t i) ≤ extra p i := by
  rw [extra, f.len, Nat.le_div_iff_mul_le (by positivity)]
  calc
    _ = 4 * (s L + 1) * 2 ^ (L^2) * ((s L + 1) * t i) := by rw [Cut.budget]; ring
    _ ≤ k L * ((s L + 1) * t i) := by
      rw [k]
      gcongr 2
      have := s_pos L; omega
    _ ≤ _ := by gcongr; omega

theorem coord_bit (i) :
    bits (Fin (p.D i)) ≤ bits (Fin (k L)) + (bits (Fin (s L*t i)) + 4 / (s L)) := by
  have h : s L + 1 ≤ k L :=
    le_trans (by have := s_pos L; omega) (Nat.le_mul_of_pos_right (8 * s L) (by positivity))
  have := Fin.pos_iff_nonempty.mp (k_pos L)
  have := Fin.pos_iff_nonempty.mp (mul_pos (by omega : 0 < s L + 2) (f.pos i))
  refine le_trans ?_ (add_le_add le_rfl (bits_block (s_pos L) (t i)))
  rw [← bits_prod]
  refine bits_compare_nat ?_
  simp only [Fintype.card_fin, Fintype.card_prod, f.len, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (by linarith only [h])

theorem input_bits :
    bits (scalarShape p 0).A ≤ bits (Blocks L × Inner t) + 4 := by
  have := f.nonempty_part
  have := Fin.pos_iff_nonempty.mp (k_pos L)
  have := fun i => Fin.pos_iff_nonempty.mp (p.D_pos i)
  rw [bits_prod]
  simp only [Blocks, Inner, bits_pi]
  apply le_trans (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i _ => f.coord_bit i)
  rw [add_assoc]
  simp only [Finset.sum_add_distrib]
  gcongr
  simp only [Finset.sum_const, Finset.card_univ, Cells, Samples, Fintype.card_fin, nsmul_eq_mul]
  rw [s, Nat.cast_pow]
  apply le_of_eq
  have := m_pos L
  field_simp

end FitsLen

theorem output_bits (hr : Rounded p) (hl : lam L * (m L : ℝ)^2 ≤ 1) :
    bits (scalarShape p 0).C ≤ bits (scalarShape p 0).A + 2 := by
  have := fun i => Fin.pos_iff_nonempty.mp (p.D_pos i)
  have := fun i => Fin.pos_iff_nonempty.mp (Dplus_pos p i)
  simp only [bits_pi]
  have h (i) := bits_compare_fin (a := Dplus p i) (b := p.D i) (lam_pos L).le
    (by rw [hr.Dplus_eq, mul_comm])
  apply le_trans (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun i _ => h i)
  simp only [Finset.sum_add_distrib]
  gcongr
  simp only [Finset.sum_const, Finset.card_univ, Cells, Samples, Fintype.card_fin, nsmul_eq_mul]
  linarith only [hl]

theorem block_bits (L : ℕ) :
    bits (Blocks L) = (m L : ℝ)^2 * (3 + 2 * L + (L : ℝ)^2) := by
  have hk : k L = 2 ^ (3 + L*2 + L^2) := by rw [pow_add, pow_add, pow_mul]; rfl
  rw [Blocks, bits_on_fun, bits_on_fun, hk, bits_pow2]
  simp only [Cells, Samples, Fintype.card_fin]
  push_cast
  ring

theorem eventually_fee :
    ∀ᶠ L in atTop, catalystFee L (Blocks L) + 124 ≤ 0.60 * R L := by
  filter_upwards [eventually_ge_atTop 100, tendsto_R.eventually_ge_atTop 10000,
    tendsto_bend.eventually (ge_mem_nhds zero_lt_one)] with L hL hR hb
  have h : 3 + 2 * L + (L : ℝ)^2 ≤ 1.03 * (L : ℝ)^2 := by
    have : (100:ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have h' : bits (Blocks L) ≤ 1.03 * H L := by
    rw [block_bits, H]
    apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
    push_cast
    exact le_of_eq (by ring)
  have hr : (10000 : ℝ) ≤ R L := by exact_mod_cast hR
  unfold catalystFee
  linarith only [mul_le_mul_of_nonneg_left h' (bend_nonneg L), bend_mul_H L, hb, hr]

theorem FitsLen.starts (f : FitsLen p t)
    {x : Vars L → ℂ} (hx : Readable p x) (hr : Rounded p)
    (hs : (2 * (Fintype.card (scalarShape p 0).A : ℝ))^4 ≤ Real.exp (p.light / 2))
    (hl : lam L * (m L : ℝ)^2 ≤ 1)
    (hf : catalystFee L (Blocks L) + 124 ≤ 0.60 * R L) :
    Starts L (scalarAt p 0 x) p.light (0.60 * R L) := by
  have := f.nonempty_part
  have := Fin.pos_iff_nonempty.mp (k_pos L)
  refine (cuts t).starts L () (fun a u => (a u.1 u.2).val) (fun c u => (c u.1 u.2).val)
    (fun x => ⟨fun c i => ⟨_, f.input_lt x c i⟩, rfl⟩)
    (fun x => ⟨fun c i => ⟨_, f.output_lt x c i⟩, rfl⟩)
    ?_ hs ?_
  · intro b j l e
    simp only [Fintype.prod_prod_type]
    exact hx.simulate _ _ fun c i =>
      (Nat.lt_succ_iff.mp (e (c,i)).isLt).trans (f.budget i)
  · have hw : bits (scalarShape p 0).W = 0 := Tensor.bits_subsingleton Unit
    rw [gather, hw]
    linarith only [f.input_bits, output_bits hr hl, hf]

end ScalarCuts

open ScalarCuts in
/-- The scalar register at stage zero admits strong startup:
its value together with a catalyst can degenerate to an
equality-label target at near full price. -/
theorem scalar_starts :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L,
      ∃ x, Starts L (scalarAt p 0 x) p.light (0.60 * R L) := by
  filter_upwards [eventually_gt_atTop 0, (lam_small 2).eventually (ge_mem_nhds zero_lt_one),
    eventually_fee] with L hL hl hf
  filter_upwards [eventually_readable hL, rounded L,
    eventually_dvd L (d := (k L + 1) * (s L + 1)) (by positivity),
    (((Sublight.const 2).mul (scalar_A_sublight L 0)).pow 4).bound
      (by norm_num : (0:ℝ) < 1/2)] with p hx hr hd hs
  obtain ⟨x,hx⟩ := hx
  choose t ht using hd
  have f : FitsLen p t := ⟨fun i => (ht i).trans (mul_assoc ..)⟩
  exact ⟨x, f.starts hx hr (hs.trans_eq (congrArg Real.exp (by ring))) hl hf⟩

end OAI.NumberTheory.Transcendence.CurvePeriods.Seed
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Seed_Trim
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.norm_sumAlgEquiv _root_.MvPolynomial.norm_sumAlgEquiv_symm _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inl _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inr _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trimming & bypass

The finishing price saving (§i10) concerns the scalar register when
we trim light lanes (truncate the corresponding variables by
weighted degree). This file gives the mechanism, including the parameters.

* Expand trimming in clock terms, and translate to an operator
  restriction: this requires only small derivative overhead.
* Packet bypass for the needed operators. Reconstruct a cell's output
  using jet centers made of active and passive addresses. Active
  addresses go through B; passive addresses ride the direct A–C wire.
  That's where the saving will come from.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Seed

open Pace Shape Filter Topology
open MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open OAI.NumberTheory.Transcendence.Tensor (bits)

variable {L : ℕ}

namespace Trimming

/-! ## Light-lane shift expansion -/

variable (p : Pace L) (s : ℕ) (Hvy : Finset (Lane L))
  {T : Type} [CommRing T]

theorem charge_le (e : Indices p) : charge p e ≤ (m L : ℝ)^2 * p.N := by
  have h (c i) : (p.w i : ℝ) * (e c i).val ≤ p.N := by
    rw [← p.wD i]
    gcongr
    exact (e c i).isLt.le
  calc
    charge p e ≤ ∑ _ : Cells L, ∑ _ : Samples L, (p.N : ℝ) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => h _ _
    _ = _ := by simp [Cells, Samples, sq, mul_assoc]

theorem Low.le_extra {p : Pace L} {e : Indices p} (h : Low p e) (hr : Rounded p) (c i) :
    (e c i).val ≤ extra p i := by
  have lo : (p.w i : ℝ) * (e c i).val ≤ charge p e := by
    unfold charge
    apply le_trans _ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ c))
    exact Finset.single_le_sum (f := fun j => (p.w j : ℝ) * (e c j).val)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  have hw := p.w_pos i
  rw [← Nat.cast_le (α := ℝ), hr.extra_eq,
    ← mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < p.w i), mul_left_comm _ (lam L), p.wD]
  exact lo.trans (le_of_lt h)

theorem scalar_expand (x : Vars L → T) (z : (scalarShape p s).Idx) :
    scalarAt p s x z = ∑ e, termAt p s Hvy x e z := by
  have hs (off : Offset L s) (i) : step x off i = slicing Hvy x off i + slicing Hvyᶜ x off i :=
    (Finset.sum_add_sum_compl ..).symm
  simp only [scalarAt, hs, op_add _ _ _ _ _ _ (Fin.isLt _),
    ← Fin.sum_univ_eq_sum_range, Fintype.prod_sum]
  simp only [termAt, lightFactor, pascal, Nat.add_sub_cancel_left]

theorem map_trimAt {S : Type} [CommRing S] (f : T →+* S) (x : Vars L → T) (z) :
    f (trimAt p s Hvy x z) = trimAt p s Hvy (f ∘ x) z := by
  simp [trimAt, termAt, lightFactor, slicing, map_op, map_pascal]

theorem trim_integer (z) :
    trim p s Hvy z ∈ (MvPolynomial.map (Int.castRingHom ℂ)).range := by
  refine ⟨trimAt p s Hvy X z, ?_⟩
  rw [map_trimAt]
  simp [Function.comp_def, trim]

theorem eval_trim (x : Vars L → ℂ) (z) :
    eval x (trim p s Hvy z) = trimAt p s Hvy x z := by
  rw [trim, map_trimAt]
  simp [Function.comp_def]

/-! ## The expansion factors by light-lane charge -/

private theorem wt_mass (d : Vars L →₀ ℕ) :
    Finsupp.weight (wt p Hvy) d = lightMass p Hvy d := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_prod_type]
  simp only [wt, nsmul_eq_mul, mul_ite, mul_zero, mul_comm _ ((p.w _ : ℝ)),
    ← Finset.ite_sum_zero, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)

private theorem slicing_homog (S : Finset (Lane L)) (off : Offset L s) (i) (r : ℝ)
    (hw : ∀ l ∈ S, wt p Hvy (l, i) = r) :
    IsWeightedHomogeneous (R := ℂ) (wt p Hvy) (slicing S X off i) r := by
  apply IsWeightedHomogeneous.sum
  intro l hl
  rw [← hw l hl, ← map_intCast (MvPolynomial.C (R := ℂ))]
  exact (isWeightedHomogeneous_X ..).C_mul _

private theorem light_homog (co : CellOps p s) (i t) :
    IsWeightedHomogeneous (R := ℂ) (wt p Hvy) (lightFactor p s Hvy X co i t)
      ((p.w i : ℝ)*t) := by
  rw [lightFactor, pascal, Nat.add_sub_cancel_left,
    ← map_natCast (MvPolynomial.C (R := ℂ)),
    mul_comm (p.w i : ℝ), ← nsmul_eq_mul]
  apply IsWeightedHomogeneous.C_mul
  refine (slicing_homog p s Hvy Hvyᶜ _ i (p.w i) ?_).pow _
  exact fun _ h => ite_eq_left h

private theorem heavy_homog (off : Offset L s) (i a b k j) :
    IsWeightedHomogeneous (R := ℂ) (wt p Hvy) (op (slicing Hvy X off i) a b k j) 0 := by
  have h := slicing_homog p s Hvy Hvy off i 0
    (fun _ h => ite_eq_right (fun hn => Finset.mem_compl.mp hn h))
  rw [op]; split
  · rw [← map_natCast (MvPolynomial.C (R := ℂ))]
    apply IsWeightedHomogeneous.C_mul
    rw [pascal, ← map_natCast (MvPolynomial.C (R := ℂ))]
    apply IsWeightedHomogeneous.C_mul
    simpa only [smul_zero] using h.pow (j - (k-b+a))
  · exact isWeightedHomogeneous_zero ..

private theorem term_homog (e z) :
    IsWeightedHomogeneous (R := ℂ) (wt p Hvy) (termAt p s Hvy X e z) (charge p e) := by
  refine IsWeightedHomogeneous.prod _ _ _ (fun c _ =>
    IsWeightedHomogeneous.prod _ _ _ (fun i _ => ?_))
  rw [← add_zero ((p.w i : ℝ) * _)]
  exact (light_homog ..).mul (heavy_homog ..)

theorem mass_eq (e z d)
    (hd : coeff d (termAt (T := MvPolynomial _ ℂ) p s Hvy X e z) ≠ 0) :
    lightMass p Hvy d = charge p e :=
  (wt_mass ..).symm.trans (term_homog _ _ _ _ _ hd)

theorem coeff_trim (d z) :
    coeff d (trim p s Hvy z) = if lightMass p Hvy d < lam L * p.N
      then coeff d (scalar p s z) else 0 := by
  classical
  rw [trim, trimAt, coeff_sum_apply]
  split
  next h =>
    rw [scalar, scalar_expand p s Hvy, coeff_sum_apply,
      ← Fintype.sum_subtype_add_sum_subtype (Low p)]
    refine (add_eq_left.mpr (Finset.sum_eq_zero ?_)).symm
    intro e _
    by_contra hn
    rw [mass_eq _ _ _ _ _ _ hn] at h
    exact e.property h
  next h =>
    refine Finset.sum_eq_zero fun e _ => ?_
    by_contra hn
    rw [mass_eq _ _ _ _ _ _ hn] at h
    exact h e.property

theorem trim_difference (z d)
    (hd : d ∈ (scalar p s z - trim p s Hvy z).support) :
    lam L * p.N ≤ ∑ l ∈ Hvyᶜ, ∑ i, (p.w i : ℝ) * d (l, i) := by
  rw [mem_support_iff] at hd
  change coeff d (scalar p s z - trim p s Hvy z) ≠ 0 at hd
  rw [coeff_sub_apply, coeff_trim] at hd
  exact le_of_not_gt fun h => hd (by rw [lightMass, ite_eq_left h, sub_self])

theorem mass_scalar (z d) (hd : d ∈ (scalar p s z).support) :
    ∑ l, ∑ i, (p.w i : ℝ) * d (l, i) ≤ (m L : ℝ)^2 * p.N := by
  rw [scalar, scalar_expand p s ∅, mem_support_iff, coeff_sum] at hd
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  simpa [lightMass] using (mass_eq _ _ _ _ _ _ he).le.trans (charge_le p e)

theorem trim_controlled (h : Controlled p (scalar p s)) :
    Controlled p (trim p s Hvy) where
  norm z := by
    refine le_trans (norm_le_of_coeff_le ?_) (h.norm z)
    intro d
    rw [coeff_trim]; split
    · exact le_rfl
    · simp
  integer := trim_integer p s Hvy
  mass z d hd := by
    apply h.mass
    rw [mem_support_iff] at hd ⊢
    change coeff d (trim p s Hvy z) ≠ 0 at hd
    change coeff d (scalar p s z) ≠ 0
    rw [coeff_trim] at hd
    split at hd
    · exact hd
    · contradiction

theorem scalar_integer (z) :
    scalar p s z ∈ (MvPolynomial.map (Int.castRingHom ℂ)).range := by
  exact ⟨scalarAt p s X z, by simp [map_scalarAt, Function.comp_def, scalar]⟩

theorem eventually_scalar (L : ℕ) :
    ∀ᶠ p in fast L, ∀ s ≤ depth L,
      (Fintype.card (scalarShape p s).Idx : ℝ) ≤ Real.exp p.light ∧
      Controlled p (scalar p s) := by
  change ∀ᶠ p in fast L, ∀ s ∈ Set.Iic (depth L), _
  rw [eventually_all_finite (Set.finite_Iic _)]
  intro s _
  filter_upwards [(scalar_sublight L s).bound_one,
    (scalarHeight_sublight L s 1).bound_one] with p hc hh
  exact ⟨hc, {
    norm z := le_trans (norm_scalarAt p (by simp [norm_X]) s z) hh
    integer := scalar_integer p s
    mass := mass_scalar p s
  }⟩

/-! ## Reduction to a cell -/

theorem res_trim (x : Vars L → ℂ)
    (hr : Rounded p) (hg : ∀ i, growth p s i ≤ 2 * extra p i) :
    Res (cells p s Hvy x) (eval x ∘ trim p s Hvy) := by
  classical
  let b (co : (scalarShape p s).B) (e : lowSet p) (c : Cells L) : HeavyOps p s :=
    ((co c).1, fun i =>
      ⟨((co c).2 i).deriv + (e.val c i).val, ((co c).2 i).mul,
        (Nat.add_le_add (((co c).2 i).deriv_le.trans (hg i))
          (e.property.le_extra hr c i)).trans (by omega),
        ((co c).2 i).mul_le.trans (by omega)⟩)
  let w (co : (scalarShape p s).B) (e : lowSet p) :=
    ∏ c, ∏ i, lightFactor p s Hvy x (co c) i (e.val c i).val
  choose v hv using fun co => push_weights (b co) (w co)
  refine res_combine_B (fun _ _ => ()) id v id fun z => ?_
  rw [Function.comp_apply, eval_trim, trimAt, hv]
  simp only [termAt, Finset.prod_mul_distrib]
  rfl

theorem price_trim_of_cell (x : Vars L → ℂ)
    (hr : Rounded p) (hg : ∀ i, growth p s i ≤ 2 * extra p i)
    {cost : ℝ} (h : Price L (cellTensor p s Hvy x) cost) :
    Price L (eval x ∘ trim p s Hvy) (m L * cost) := by
  apply Price.res _ (res_trim p s Hvy x hr hg)
  have h' := Price.pi (fun _ : Cells L => h)
  simp only [Finset.sum_const, Finset.card_univ, Cells, Fintype.card_fin, nsmul_eq_mul] at h'
  exact h'

/-! ## Packet bypass -/

/-- If short packets give the right jets for decoding, we can
compose the decoding with jet-reading on short packets to get
a decoder expecting just the short packets. -/
theorem packet_decoder {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {D J : I → ℕ} {ctr : S → I → ℂ} (h : Reads D J ctr) (U : I → ℕ) :
    ∃ dec : Monos D → S → Monos U → ℂ,
      ∀ (f : Monos D → ℂ) (pkt : S → Monos U → ℂ),
        (∀ s (j : Monos J), boxJet (ctr s) (inds j) f = boxJet (ctr s) (inds j) (pkt s)) →
        ∀ z, f z = ∑ s, ∑ u, dec z s u * pkt s u := by
  obtain ⟨dec,hd⟩ := h.decoder
  refine ⟨fun z s u => ∑ j, dec z (s,j) * jetRow (ctr s) (inds j) u, fun f pkt hp z => ?_⟩
  calc
    f z = ∑ w, dec z w * boxJet (ctr w.1) (inds w.2) f := by
      simp only [boxJet, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, hd]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [hp]
      simp only [boxJet, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable (J : Samples L → ℕ)

theorem short_packet (x : Vars L → ℂ) (a : Monos p.D) (b : HeavyOps p s)
    (v : Samples L → ℂ) (j : Monos J) :
    boxJet v (inds j) (fun c => cellTensor p s Hvy x ((), a, b, c)) =
    boxJet v (inds j) (fun k =>
      ∑ u, short_mid p s Hvy J x b k u * short_enc p J a (v + slicing Hvy x b.1) u) := by
  have bound (i) : inds j i + (b.2 i).deriv < shortA p J i :=
    Nat.add_lt_add_of_lt_of_le (j i).isLt (b.2 i).deriv_le
  have pkt := Finset.prod_congr (rfl : Finset.univ = _) fun i _ =>
    packet (v i) (slicing Hvy x b.1 i) (b.2 i).mul_le (bound i) (a i)
  simp only [Fintype.prod_sum, Finset.prod_mul_distrib] at pkt
  exact pkt

/-- Packet bypass for one cell. -/
theorem cell_price {Pass From To : Type} [Fintype Pass] [Fintype From] [Fintype To]
    (x : Vars L → ℂ)
    (fromCtr : Pass × From → Samples L → ℂ)
    (toCtr : Pass × To → Samples L → ℂ)
    (get : Offset L s → To → From)
    (h : Reads (Dplus p) J toCtr)
    (hg : ∀ z i t, fromCtr (i, get z t) = toCtr (i,t) + slicing Hvy x z) :
    Price L (cellTensor p s Hvy x) (cellCost p J Pass From To) := by
  classical
  obtain ⟨dec,hd⟩ := packet_decoder h (shortC p J)
  unfold cellCost
  refine price_bypass L (fun c i y => dec c (i,y.1) y.2)
    (fun b y u => if get b.1 y.1 = u.1 then short_mid p s Hvy J x b y.2 u.2 else 0)
    (fun a i u => short_enc p J a (fromCtr (i,u.1)) u.2) ?_
  rintro ⟨⟨⟩,a,b,c⟩
  have key := hd _ _ (fun r j => short_packet p s Hvy J x a b (toCtr r) j) c
  rw [key]
  simp [Fintype.sum_prod_type, ite_mul, hg]

theorem price_of_nhds {σ : Type} {A : Shape} {t : A.Idx → MvPolynomial σ ℂ}
    {x : σ → ℂ} {cost : ℝ} (h : ∀ᶠ y in 𝓝 x, Price L (eval y ∘ t) cost)
    (y : σ → ℂ) : Price L (eval y ∘ t) cost := by
  rw [nhds_pi] at h
  obtain ⟨_,s,hs,hp⟩ := Filter.mem_pi'.mp h
  exact Tensor.TP.of_mem_zcl (A := {u | Price L u cost}) (fun _ h => h)
    (mem_zcl_of_grid t s (fun i => infinite_of_mem_nhds _ (hs i))
      (fun _ h => hp (fun i _ => h i)) y)

/-! ## Addresses

We make finite active ranges of size B, one per heavy lane.
The input active address uses signed digits on an enlarged
interval of size B+2K, to allow displacement by the offsets.
We also have a passive digit of range P.

For interpolation it helps to work first on a particular
configuration where the address grids hit many diagonal points.
The digits of each address, including the passive digit as
the leading digit, simply give an integer in radix B. Importantly,
the addresses can then move continuously with x, and interpolation
is an open condition.
-/

variable (P B : ℕ)

theorem ctr_shift :
    ∃ get : Offset L s → Destination Hvy B → Source s Hvy B,
      ∀ x z a d,
        fromCtr s Hvy P B x (a, get z d) = toCtr Hvy P B x (a, d) + slicing Hvy x z := by
  let get : Offset L s → Destination Hvy B → Source s Hvy B :=
    fun z d l => ⟨(d l).val + (K L s + (z l).val : ℤ).toNat, by
      have hb := (z l).property.2; omega⟩
  refine ⟨get, fun x z a d => funext fun i => ?_⟩
  have eq (l : ↥Hvy) : (get z d l).val - (K L s : ℂ) = (d l).val + ((z l).val : ℂ) := by
    have h : ((get z d l).val : ℤ) - K L s = (d l).val + (z l).val := by
      have hb := (z l).property.1
      dsimp [get]
      omega
    exact_mod_cast h
  simp only [fromCtr, Pi.add_apply, toCtr, eq, add_mul, Finset.sum_add_distrib, add_assoc]
  rw [slicing, ← Finset.sum_attach Hvy]
  rfl

theorem ctr_rich (hB : 0 < B) :
    ∃ x, ∀ t : ℕ, t < P * B^Hvy.card →
      ∃ r, toCtr Hvy P B x r = fun _ => (t : ℂ) := by
  let e : ↥Hvy ≃ Fin Hvy.card := Fintype.equivOfCardEq (by simp)
  let x (v : Vars L) : ℂ := if h : v.1 ∈ Hvy then (B : ℂ)^(e ⟨v.1,h⟩).val else 0
  refine ⟨x, fun t ht => ?_⟩
  obtain ⟨z,hz⟩ := radix (Nat.mod_lt t (pow_pos hB Hvy.card))
  refine ⟨(⟨_, (Nat.div_lt_iff_lt_mul (pow_pos hB Hvy.card)).mpr ht⟩, z ∘ e), funext fun i => ?_⟩
  rw [← e.sum_comp] at hz
  simp only [toCtr, Function.comp_apply, x, dite_eq_left (Subtype.property _), Subtype.coe_eta]
  rw [← hz]
  exact_mod_cast Nat.div_add_mod' t (B^Hvy.card)

/-- Bypass price bound, for any addresses satisfying radix room
and an interpolation condition at the first q^m diagonal points. -/
theorem price_trim
    (hr : Rounded p) (hg : ∀ i, growth p s i ≤ 2 * extra p i)
    (hB : 0 < B) {q : ℕ} (hq : q.Prime)
    (hj : Diagonal.Room q (Dplus p) J)
    (hPB : q ^ m L ≤ P * B ^ Hvy.card) (x : Vars L → ℂ) :
    Price L (eval x ∘ trim p s Hvy) (cost p s Hvy J P B) := by
  obtain ⟨get,hget⟩ := ctr_shift s Hvy P B
  obtain ⟨y,hy⟩ := ctr_rich Hvy P B hB
  have h := Diagonal.interpolate hq hj (toCtr Hvy P B y)
    (fun t ht => hy t (ht.trans_le hPB))
  have hc : Continuous (toCtr Hvy P B) := by unfold toCtr; fun_prop
  refine price_of_nhds (x := y) ?_ x
  filter_upwards [hc.continuousAt.preimage_mem_nhds ((isOpen_reads _ _).mem_nhds h)] with z hz
  exact price_trim_of_cell p s Hvy z hr hg
    (cell_price p s Hvy J z _ _ get hz (hget z))

end Trimming

/-! ## Parameters and paying

We take:

* a prime q costing almost L² bits but with still qλ ≤ 1/m²;
* h chosen so that h powers of q amply pays for a lane displacement,
  but short enough that we can allocate h powers per heavy lane and
  still leave almost m powers for the passive digit.

Thus bits passing between A and C are about H. It remains important
not to lose even a constant per cell, either on widening active-address
ranges or on packet lengths. Our tail margin and jet overhead are of
order λ as a fraction of the original length, so affordable even at
packet lengths which are of order 1/q on the same scale.
-/

namespace Finish

open Trimming

theorem choose_q (hL : 100 ≤ L) :
    ∃ q : ℕ, q.Prime ∧ m L ≤ q ∧ 0.95 * (L : ℝ)^2 ≤ bits (Fin q) ∧
      q * lam L ≤ 1 / (m L : ℝ)^2 := by
  let E := L^2 - (1 + L*2)
  obtain ⟨q,hq,qlo,qhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2^E) (by positivity)
  have hE : E + (1 + L*2) = L^2 := Nat.sub_add_cancel (by nlinarith)
  refine ⟨q,hq,(Nat.pow_le_pow_right (by decide) (show L ≤ E by nlinarith)).trans qlo.le, ?_, ?_⟩
  · apply le_trans _ (bits_compare_nat (X := Fin (2^E)) (by simpa using qlo.le))
    rw [bits_pow2]
    have hE' : (E : ℝ) + (1+L*2) = (L : ℝ)^2 := by exact_mod_cast hE
    nlinarith [show (100:ℝ) ≤ L by exact_mod_cast hL]
  · rw [lam, m, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← hE, ← add_assoc,
      pow_add, pow_succ']
    gcongr
    exact_mod_cast qhi

theorem choose_h :
    ∀ᶠ L in atTop, ∃ h : ℕ,
      20 * (h * L^3) ≤ m L ∧ ∀ s ≤ depth L, K L s * (m L)^2 ≤ (m L)^h := by
  filter_upwards [Kbits_upper, pow_le_m_nat 4 3, eventually_ge_atTop 100] with L hk hm hL
  let b := Kbits L (depth L)
  have hb : b * L^3 ≤ 4 * m L := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < L) 2)
    rw [mul_assoc b, ← pow_add]
    exact hk _ le_rfl
  refine ⟨b/L+3, ?_, fun s hs => ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < L)
    linarith only [hb, hm, Nat.mul_le_mul_right (L^3) (Nat.div_mul_le_self b L),
      Nat.mul_le_mul_left (m L) hL]
  · refine le_trans (Nat.mul_le_mul_right _ (K_mono L hs)) ?_
    rw [K_eq, m, ← pow_mul, ← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (show b + L*2 ≤ _ by
      linarith only [Nat.lt_div_mul_add (a := b) (by omega : 0 < L)])

theorem eventually_plan :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, ∃ q h, Plan p q h := by
  filter_upwards [eventually_ge_atTop 100, choose_h, pow_le_m_nat 3 1,
    eventually_growth, tendsto_lam.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    tendsto_bend.eventually (ge_mem_nhds zero_lt_one), tendsto_R.eventually_ge_atTop 10000]
    with L hL hopt cubic growth half angle room
  obtain ⟨q,hq,mq,high,low⟩ := choose_q hL
  obtain ⟨h,reserve,steps⟩ := hopt
  filter_upwards [growth, rounded L, eventually_tail L, eventually_dvd L hq.pos]
    with p hg hr ht hd
  exact ⟨q,h,hq,high,low,fun s hs => (steps s hs).trans (Nat.pow_le_pow_left mq _),
    reserve, by simpa using cubic, hr,hg,ht,half,hd,angle,room⟩

namespace Plan

variable {p : Pace L} {q h : ℕ} (pl : Plan p q h)
include pl

theorem jetRoom : Diagonal.Room q (Dplus p) (jet p q) := by
  intro i
  refine ⟨p.D i / q + extra p i, ?_, ?_⟩
  · rw [mul_add, Nat.mul_div_cancel' (pl.dvd i)]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ pl.qp.pos) _
  have ht : 2 * (∑ j, if i < j then Dplus p j else 0) ≤ extra p i := by
    refine le_trans ?_ (pl.tail i)
    rw [show 4 = 2 * 2 by rfl, mul_assoc, Finset.mul_sum (a := 2) (f := fun j => if i < j then p.D j else 0)]
    gcongr with j
    split
    · exact Dplus_le ..
    · simp
  apply le_trans (Nat.add_le_add_left ht _)
  rw [jet, two_mul, add_assoc]
  refine le_min le_rfl ?_
  have hd := (Nat.mul_le_mul_right _ pl.qp.two_le).trans (Nat.mul_div_cancel' (pl.dvd i)).le
  have he : 2 * extra p i ≤ p.D i := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_ofNat, pl.rounded.extra_eq]
    linarith only [mul_le_mul_of_nonneg_right pl.half (Nat.cast_nonneg (α := ℝ) (p.D i))]
  rw [Dplus]
  omega

theorem short_ne (i) :
    Nonempty (Fin (shortA p (jet p q) i)) ∧ Nonempty (Fin (shortC p (jet p q) i)) := by
  have h : 0 < p.D i / q := Nat.pos_of_ne_zero fun he =>
    (p.D_pos i).ne' (by rw [← Nat.mul_div_cancel' (pl.dvd i), he, mul_zero])
  rw [← Fin.pos_iff_nonempty, ← Fin.pos_iff_nonempty, shortC, shortA, jet]
  omega

theorem packet_bit (i) :
    bits (Fin q) + bits (Fin (shortC p (jet p q) i)) ≤
      bits (Fin (p.D i)) + 2 * (6 / (m L : ℝ)^2) := by
  have := Fin.pos_iff_nonempty.mp pl.qp.pos
  have := (pl.short_ne i).2
  rw [← Tensor.bits_prod]
  apply bits_compare (by positivity)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  have he : q * shortC p (jet p q) i = p.D i + 6 * q * extra p i := by
    rw [shortC, shortA, jet]
    linear_combination Nat.mul_div_cancel' (pl.dvd i)
  rw [he]
  push_cast
  rw [pl.rounded.extra_eq]
  linear_combination 6 * mul_le_mul_of_nonneg_right pl.low (Nat.cast_nonneg (α := ℝ) (p.D i))

theorem packet_bits :
    m L * bits (Fin q) + bits (Monos (shortC p (jet p q))) ≤
      bits (Monos p.D) + 12 / m L := by
  have := fun i => (pl.short_ne i).2
  have := fun i => Fin.pos_iff_nonempty.mp (p.D_pos i)
  have hm := m_pos L
  have he : 12 / (m L : ℝ) = m L * (2 * (6 / (m L : ℝ)^2)) := by field_simp <;> ring
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pl.packet_bit i)
  rw [Tensor.bits_pi, Tensor.bits_pi, he]
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Samples, Fintype.card_fin, nsmul_eq_mul] using h

omit pl in
theorem bits_monos {n n' : Samples L → ℕ} (hn : ∀ i, n i ≤ n' i) :
    bits (Monos n) ≤ bits (Monos n') := by
  apply bits_compare_nat
  simp only [Monos, Fintype.card_pi, Fintype.card_fin]
  gcongr
  exact hn _

variable {V : Finset (Lane L)} (hv : V.card ≤ L^3)
include hv

theorem spare : 20 * (h * V.card) ≤ m L := le_trans (by gcongr) pl.reserve

theorem count : q ^ slots h V * (q^h)^V.card = q ^ m L := by
  rw [← pow_mul, ← pow_add, slots, Nat.sub_add_cancel (by have := pl.spare hv; omega)]

theorem pass_plus_dest :
    bits (Fin (q ^ slots h V)) + bits (Destination V (q^h)) = m L * bits (Fin q) := by
  have hp := pl.qp.pos
  have := Fin.pos_iff_nonempty.mp (pow_pos hp h)
  have := Fin.pos_iff_nonempty.mp (pow_pos hp (slots h V))
  rw [← Tensor.bits_prod, Tensor.bits_eq, Tensor.bits_eq]
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_coe, pl.count hv, Nat.cast_pow, Real.logb_pow, Fintype.card_fin]

theorem saved :
    0.90 * R L ≤ (m L : ℝ) * angleBudget L * bits (Fin (q ^ slots h V)) := by
  have hs : 0.95 * m L ≤ (slots h V : ℝ) := by
    have h' : 19 * (m L : ℝ) ≤ 20 * slots h V := by
      exact_mod_cast (show 19 * m L ≤ 20 * slots h V by
        unfold slots; have := pl.spare hv; omega)
    linarith
  have he : bits (Fin (q ^ slots h V)) = slots h V * bits (Fin q) := by
    simp [Tensor.bits_eq, Real.logb_pow]
  rw [he, angleBudget, min_eq_left pl.angle]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul hs pl.high (by positivity)
    (by positivity)) (mul_nonneg (by positivity) (bend_nonneg L)))
  have br := bend_mul_H L
  simp only [H, Nat.cast_mul, Nat.cast_pow] at br
  linarith only [br, Nat.cast_nonneg (α := ℝ) (R L)]

theorem source_bits {s} (hs : s ≤ depth L) :
    bits (Source s V (q^h)) ≤ bits (Destination V (q^h)) + 4 / m L := by
  have hm := m_pos L
  rw [Source, Destination, bits_on_fun, bits_on_fun, Fintype.card_coe]
  have cmp : bits (Fin (q^h + 2 * K L s)) ≤ bits (Fin (q^h)) + 2 * (2 / (m L : ℝ)^2) := by
    refine bits_compare_fin (by positivity) ?_
    rw [Nat.cast_add, mul_add, mul_one, add_le_add_iff_left, ← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    exact_mod_cast (show 2 * K L s * m L ^ 2 ≤ q ^ h * 2 by
      rw [mul_assoc, mul_comm (q^h)]
      exact Nat.mul_le_mul_left _ (pl.steps s hs))
  apply le_trans (mul_le_mul_of_nonneg_left cmp (by positivity))
  rw [mul_add]
  apply add_le_add le_rfl
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hv.trans pl.cubic))
    (by positivity)) ?_
  apply le_of_eq
  field_simp
  norm_num

omit pl hv in
theorem scalar_gather (p : Pace L) (s : ℕ) :
    (scalarShape p s).gather =
      m L * (bits (Monos p.D) + 20 * bits (Monos (Dplus p))) := by
  rw [gather, scalarShape]
  dsimp only
  rw [Tensor.bits_subsingleton, bits_on_fun, bits_on_fun]
  simp only [Cells, Fintype.card_fin, Monos]
  ring

theorem cost_paid {s} (hs : s ≤ depth L) :
    cost p s V (jet p q) (q ^ slots h V) (q^h) ≤ (scalarShape p s).gather - 0.85 * R L := by
  have hp := pl.qp.pos
  have := Fin.pos_iff_nonempty.mp (pow_pos hp h)
  have := Fin.pos_iff_nonempty.mp (show 0 < q^h + 2 * K L s by positivity)
  have := fun i => (pl.short_ne i).1
  have := fun i => (pl.short_ne i).2
  have bound :
      cellCost p (jet p q) (Fin (q ^ slots h V)) (Source s V (q^h)) (Destination V (q^h)) ≤
        bits (Monos p.D) + 20 * bits (Monos (Dplus p)) +
        (4 / m L + 21 * (12 / m L)) - angleBudget L * bits (Fin (q ^ slots h V)) := by
    have sh : bits (Monos (shortA p (jet p q))) ≤ bits (Monos (shortC p (jet p q))) :=
      bits_monos (fun _ => Nat.le_add_right ..)
    rw [cellCost, Tensor.bits_prod, Tensor.bits_prod]
    linarith only [sh, bits_monos (D_le_Dplus p), pl.packet_bits, pl.pass_plus_dest hv,
      pl.source_bits hv hs]
  rw [cost, scalar_gather]
  apply le_trans (mul_le_mul_of_nonneg_left bound (by positivity))
  have hm := m_pos L
  have mul : (m L : ℝ) * (4 / m L + 21 * (12 / m L)) = 256 := by
    field_simp
    ring
  have hr : (10000:ℝ) ≤ R L := by exact_mod_cast pl.room
  linarith only [pl.saved hv, mul, hr]

theorem finish {s} (hs : s ≤ depth L) (x) :
    Price L (eval x ∘ trim p s V) ((scalarShape p s).gather - 0.85 * R L) :=
  (price_trim p s V (jet p q) _ (q^h)
    pl.rounded (pl.hg s hs) (pow_pos pl.qp.pos _) pl.qp pl.jetRoom
    (pl.count hv).ge x).mono (pl.cost_paid hv hs)

end Plan
end Finish

/-! ## Seed obligations -/

open Trimming in
theorem Results.assemblyStep : Results where
  works d _ := by
    filter_upwards [bundle_starts d, scalar_starts, Finish.eventually_plan] with L hb hs hp
    filter_upwards [bundle_passive d L, hb, eventually_scalar L, hs, hp] with p b bstart c st plan
    obtain ⟨q,h,pl⟩ := plan
    obtain ⟨x,hx⟩ := st
    exact {
      bundle := b
      bundleStart := bstart
      card s hs := (c s hs).1
      controlled s hs := (c s hs).2
      scalarStart := ⟨x, by simpa only [Function.comp_def, eval_scalar]⟩
      finish s hs v hv :=
        ⟨_, trim_controlled p s v (c s hs).2, trim_difference p s v, pl.finish hv hs⟩
    }

end OAI.NumberTheory.Transcendence.CurvePeriods.Seed
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Dual_LaurentSpec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.At.lift_coord _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.coord_eq_iff _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.legEquivOn_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.legEquiv_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_atom _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_id _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_pi _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_prod _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_map _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multiplicity obstruction with Laurent lifts

A generalization of `Multiplicity` to lifting maps with monomial
entries of possibly negative degree. The lift of the raw target
must involve only nonnegative degrees, with a shared-label tensor
as constant coefficient. Other tensors are priced via evaluation
after lifting.

We only need monomials here. This supports lifting constructions
using catalyst labels and degeneration.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Dual

theorem multiplicity_of_laurentMultiplicity [LaurentMultiplicity] : Multiplicity := by
  constructor
  intro I X _ L E Y w hY hw B h g d θ hB hI hX hg hgd hd hdh hexp hθ hθ' hrate
  let E' : LaurentLift I X := ⟨E, fun _ => 0⟩
  have lead (T) : E'.leading T = E.act T := by
    funext; simp [LaurentLift.leading, EntryLift.act, E']
  have price : E'.Price L = fun T => TP L (E.act T) := by
    have eq (t T) : E'.eval t T = E.act T := by
      funext; simp [LaurentLift.eval, EntryLift.act, E']
    funext T p
    unfold LaurentLift.Price
    simp only [eq]
    exact propext ⟨fun h => h _ one_ne_zero, fun h _ _ => h⟩
  rw [← price]
  exact LaurentMultiplicity.lift (by simp [E']) (by rwa [lead]) hw hB hI hX hg hgd hd hdh
    (by rwa [price]) hθ hθ' hrate

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Dual_Separation
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFreeTWords _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The mesh separator

Start in an integral coordinate format with a target `Y` and complex
subspace `S`. If `Y` cannot be approximated by integer points of `S`
divided by `D`, modulo a large `Q`, then a short integral separator
`f` exists. This is inhomogeneous lattice transference. In addition, `f`
vanishes on algebraic-integer points of small house whose conjugates
lie in `S`. Indeed `f` evaluates there to an algebraic integer divisible
by `DQ`, and we control the absolute value in all conjugates.

In the restricted variant, targetting a real point, the Q-obstruction is
only needed *inside* a second subspace T containing S. The short real probe
agrees with an integral probe on T's integral points. To see this one
extends a functional on a saturated sublattice. Vanishing still works:
on each conjugate of the atom, the real probe agrees with the integral one.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual

variable {I : Type} [Fintype I]

section Arithmetic
open NumberField
variable {K : Type} [Field K] [NumberField K]

omit [Fintype I] in
/-- The integer vectors obtained by expressing a point in an integral
basis lie in the complex span of the conjugate points. -/
lemma coeff_mem (S : Submodule ℂ (I → ℂ)) (x : I → 𝓞 K)
    (hx : ∀ σ : K →+* ℂ, (fun i => σ (x i)) ∈ S)
    (j : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
    (fun i => ((RingOfIntegers.basis K).repr (x i) j : ℂ)) ∈ S := by
  classical
  let a := (integralBasis K).traceDual j
  have eq : (fun i => ((RingOfIntegers.basis K).repr (x i) j : ℂ)) =
      ∑ σ : K →ₐ[ℚ] ℂ, σ a • (fun i => σ (x i)) := by
    funext i
    have h := (integralBasis K).traceDual.traceDual_repr_apply (algebraMap _ _ (x i)) j
    rw [Module.Basis.traceDual_traceDual, integralBasis_repr_apply,
      Algebra.traceForm_apply, mul_comm] at h
    have h' := congrArg (algebraMap ℚ ℂ) h
    rw [trace_eq_sum_embeddings] at h'
    simpa [a] using h'
  rw [eq]
  exact S.sum_mem fun σ _ => S.smul_mem _ (hx σ.toRingHom)

lemma annihilate_integral (S : Submodule ℂ (I → ℂ))
    (f : I → ℤ) (m : ℤ) (hm : 0 < m)
    (div : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S → m ∣ f ⬝ᵥ z)
    (g : I → ℝ)
    (dot : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S →
      ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ))
    (x : I → K) (int : ∀ i, IsIntegral ℤ (x i))
    (hx : ∀ σ : K →+* ℂ, (fun i => σ (x i)) ∈ S)
    (small : ∀ σ : K →+* ℂ, ‖∑ i, (g i : ℂ) * σ (x i)‖ < m) :
    ∑ i, (f i : K) * x i = 0 := by
  let y (i) : 𝓞 K := ⟨x i, int i⟩
  have : ∃ b : 𝓞 K, ∑ i, f i • y i = m • b := by
    let e := (RingOfIntegers.basis K).equivFun
    have hd (j) : m ∣ e (∑ i, f i • y i) j := by
      rw [map_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      exact div (fun i => e (y i) j)
        (by simpa only [e, Module.Basis.equivFun_apply] using coeff_mem S y hx j)
    choose c hc using hd
    refine ⟨e.symm c, e.injective ?_⟩
    rw [map_smul, e.apply_symm_apply]
    exact funext hc
  obtain ⟨b, hb⟩ := this
  have eq : ∑ i, (f i : K) * x i = (m : K) * b := by
    have h := congrArg (algebraMap (𝓞 K) K) hb
    simp only [zsmul_eq_mul, map_sum, map_mul, map_intCast] at h
    exact h
  suffices b = 0 by rw [eq, this]; simp
  by_contra hn
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm hn
  apply (small σ).not_ge
  have agree : (∑ i, (f i : ℂ) * σ (x i)) = ∑ i, (g i : ℂ) * σ (x i) := by
    let B := RingOfIntegers.basis K
    have expn (i) : σ (x i) = ∑ j, (B.repr (y i) j : ℂ) * σ (B j) := by
      have h := congrArg (σ.comp (algebraMap (𝓞 K) K)) (B.sum_repr (y i)).symm
      simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast] at h
      exact h
    simp only [expn, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 1
    have h := congrArg Complex.ofReal (dot (fun i => B.repr (y i) j) (coeff_mem S y hx j))
    simpa [dotProduct] using h
  rw [← agree]
  have e : (∑ i, (f i : ℂ) * σ (x i)) = (m : ℂ) * σ b := by
    simpa only [map_sum, map_mul, map_intCast] using congrArg σ eq
  rw [e, norm_mul, Complex.norm_intCast, abs_of_pos (by positivity)]
  exact le_mul_of_one_le_right (by positivity) hσ

set_option synthInstance.maxHeartbeats 200000 in
lemma annihilate_atom (S : Submodule ℂ (I → ℂ))
    (f : I → ℤ) (m : ℤ) (hm : 0 < m)
    (div : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S → m ∣ f ⬝ᵥ z)
    (g : I → ℝ)
    (dot : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S →
      ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ))
    (x : I → qbar) (int : ∀ i, IsIntegral ℤ (x i))
    (hx : ∀ σ : qbar →+* ℂ, (σ ∘ x) ∈ S)
    (small : ∀ σ : qbar →+* ℂ, ‖∑ i, (g i : ℂ) * σ (x i)‖ < m) :
    (fun i => (f i : qbar)) ⬝ᵥ x = 0 := by
  let E := IntermediateField.adjoin ℚ (Set.range x)
  have fd : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  have : NumberField E := @NumberField.mk _ _ _ fd
  let y : I → E := fun i => ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have ext (σ : E →+* ℂ) : ∃ τ : qbar →+* ℂ, ∀ i, σ (y i) = τ (x i) := by
    let := σ.toAlgebra
    have : Algebra.IsAlgebraic E qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) E
    let g : qbar →ₐ[E] ℂ := IsAlgClosed.lift
    exact ⟨g.toRingHom, fun i => (g.commutes (y i)).symm⟩
  have h : ∑ i, (f i : E) * y i = 0 := by
    apply annihilate_integral S f m hm div g dot
    · intro i
      exact (isIntegral_algHom_iff (E.val.restrictScalars ℤ) E.val.injective).mp (int i)
    · intro σ
      obtain ⟨τ, ht⟩ := ext σ
      simp only [ht]
      exact hx τ
    · intro σ
      obtain ⟨τ, ht⟩ := ext σ
      simp only [ht]
      exact small τ
  have h' := congrArg E.val h
  simp only [map_sum, map_mul, map_intCast, map_zero] at h'
  exact h'

end Arithmetic

lemma points_retract (T : Submodule ℂ (I → ℂ)) :
    ∃ p : (I → ℤ) →ₗ[ℤ] (I → ℤ), (∀ z, (fun i => (p z i : ℂ)) ∈ T) ∧
      ∀ z, (fun i => (z i : ℂ)) ∈ T → p z = z := by
  let c : (I → ℤ) →ₗ[ℤ] (I → ℂ) :=
    ⟨⟨fun z i => z i, by intros; ext; simp⟩, by intros; ext; simp⟩
  let q := T.mkQ.restrictScalars ℤ ∘ₗ c
  have : Module.IsTorsionFree ℤ ((I → ℂ) ⧸ T) := Module.IsTorsionFree.trans ℂ
  obtain ⟨g, hg⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  have ker (z) : q.rangeRestrict z = 0 ↔ (fun i => (z i : ℂ)) ∈ T := by
    rw [Subtype.ext_iff]; exact Submodule.Quotient.mk_eq_zero _
  refine ⟨LinearMap.id - g ∘ₗ q.rangeRestrict, fun z => (ker _).mp ?_, fun z hz => ?_⟩
  · rw [LinearMap.sub_apply, map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun hg (q.rangeRestrict z)).symm
  · simp [(ker z).mpr hz]

lemma extend_integer (T : Submodule ℂ (I → ℂ)) (g : I → ℝ)
    (int : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
      ∃ a : ℤ, (g ⬝ᵥ fun i => (z i : ℝ)) = a) :
    ∃ f : I → ℤ, ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
      ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ) := by
  classical
  obtain ⟨p, hp, hp'⟩ := points_retract T
  choose f hf using fun i => int _ (hp (Pi.single i 1))
  refine ⟨f, fun z hz => ?_⟩
  have e : ∑ i, z i • p (Pi.single i 1) = z := by
    simp only [← map_smul, ← map_sum]
    rw [show ∑ i, z i • Pi.single i (1:ℤ) = z from by ext; simp [Pi.single_apply]]
    exact hp' z hz
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, ← hf, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  nth_rw 2 [← e]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Separator against atoms of house at most `B`.
`H` is the dual search radius. Restricted variant.
-/
theorem mesh_separate_restricted [Arith.TransferLaws]
    (S T : Submodule ℂ (I → ℂ)) (sub : S ≤ T) (Y : I → ℝ)
    (D Q : ℤ) (hD : 0 < D) (hQ : 0 < Q)
    (H B : ℝ) (hH : 0 < H)
    (hgap : (Fintype.card I : ℝ) * H * B < D)
    (hfar : ¬ ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧ (fun i => (d i : ℂ)) ∈ T ∧
      ∀ i, |Y i - z i / D - Q * d i| ≤ (Fintype.card I : ℝ)^2/H) :
    ∃ (f : I → ℤ) (g : I → ℝ), (∀ i, |g i| ≤ Q * H) ∧ g ⬝ᵥ Y ≠ 0 ∧
      (∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
        ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ)) ∧
      ∀ x : I → qbar, (∀ i, IsIntegral ℤ (x i)) →
        (∀ (σ : qbar →+* ℂ) i, ‖σ (x i)‖ ≤ B) →
        (∀ σ : qbar →+* ℂ, σ ∘ x ∈ S) →
        (fun i => (f i : qbar)) ⬝ᵥ x = 0 := by
  classical
  have Dpos : 0 < (D:ℝ) := by exact_mod_cast hD
  have Qpos : 0 < (Q:ℝ) := by exact_mod_cast hQ
  obtain ⟨y, hy, hdual, hnon⟩ : ∃ y : I → ℝ, (∀ i, |y i| ≤ H) ∧
      (∀ x ∈ mesh S T D Q, ∃ a : ℤ, y ⬝ᵥ x = a) ∧
      y ⬝ᵥ Y ≠ 0 := by
    by_contra! bad
    obtain ⟨x, ⟨z, d, hz, hd, heq⟩, hx⟩ :=
      Arith.TransferLaws.real (mesh S T D Q).toIntSubmodule
        Y H hH (fun y hy hd => ⟨0, by rw [bad y hy hd]; norm_num⟩)
    refine hfar ⟨z, d, hz, hd, fun i => ?_⟩
    rw [sub_sub, ← heq, abs_sub_comm]
    exact (norm_le_pi_norm (x - Y) i).trans hx
  -- Clear y's denominator on the subspace lattice.
  let g := (Q : ℝ) • y
  have hsmall (i) : |g i| ≤ Q * H := by
    simp only [g, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos Qpos]
    exact mul_le_mul_of_nonneg_left (hy i) Qpos.le
  obtain ⟨f, dot⟩ := extend_integer T g fun z hz => by
    simp only [g, smul_dotProduct, ← dotProduct_smul]
    exact hdual _ ⟨0, z, points_zero _, hz, by simp⟩
  refine ⟨f, g, hsmall, ?_, dot, ?_⟩
  · unfold g
    rw [smul_dotProduct, smul_eq_mul]
    exact mul_ne_zero Qpos.ne' hnon
  intro x xint xhouse hx
  refine annihilate_atom S f (Q * D) (mul_pos hQ hD) ?_ g (fun z hz => dot z (sub hz)) x xint hx ?_
  · intro z hz
    have hm : (D : ℝ)⁻¹ • (fun i => (z i : ℝ)) ∈ mesh S T D Q :=
      ⟨z, 0, hz, points_zero _, by simp [div_eq_inv_mul]⟩
    obtain ⟨a, ha⟩ := hdual _ hm
    rw [dotProduct_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ Dpos.ne'] at ha
    refine ⟨a, ?_⟩
    apply_fun (fun z : ℤ => (z : ℝ))
    · simp only [dot z (sub hz), g, smul_dotProduct, ha, smul_eq_mul, Int.cast_mul, mul_assoc]
    · exact Int.cast_injective
  · intro σ
    rw [Int.cast_mul]
    calc
      _ ≤ ∑ _i : I, Q * H * B := by
        refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hsmall i) (xhouse σ i) (norm_nonneg _) (by positivity)
      _ = Q * ((Fintype.card I : ℝ) * H * B) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ < _ := mul_lt_mul_of_pos_left hgap Qpos

/-- Separator against atoms of house at most `B`.
`H` is the dual search radius.
-/
theorem mesh_separate [Arith.TransferLaws]
    (S : Submodule ℂ (I → ℂ)) (Y : I → ℤ)
    (D Q : ℤ) (hD : 0 < D) (hQ : 0 < Q)
    (H B : ℝ) (hH : 0 < H)
    (hgap : (Fintype.card I : ℝ) * H * B < D)
    (hfar : ¬ ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧
      ∀ i, |(Y i : ℝ) - z i / D - Q * d i| ≤ (Fintype.card I : ℝ)^2/H) :
    ∃ f : I → ℤ, (∀ i, |(f i : ℝ)| ≤ Q * H) ∧ f ⬝ᵥ Y ≠ 0 ∧
      ∀ x : I → qbar, (∀ i, IsIntegral ℤ (x i)) →
        (∀ (σ : qbar →+* ℂ) i, ‖σ (x i)‖ ≤ B) →
        (∀ σ : qbar →+* ℂ, σ ∘ x ∈ S) →
        (fun i => (f i : qbar)) ⬝ᵥ x = 0 := by
  classical
  obtain ⟨f, g, hsmall, hnon, dot, ann⟩ := mesh_separate_restricted S ⊤ le_top
    (fun i => (Y i : ℝ)) D Q hD hQ H B hH hgap (by
      rintro ⟨z, d, hz, -, he⟩; exact hfar ⟨z, d, hz, he⟩)
  refine ⟨f, ?_, ?_, ann⟩
  · intro i
    have : (f i : ℝ) = g i := by
      simpa [dotProduct, Pi.single_apply] using dot (Pi.single i 1) trivial
    rw [this]; exact hsmall i
  · rw [← dot Y trivial] at hnon
    exact_mod_cast hnon

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Dual_Multiplicity
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building the probe; multiplicity obstruction

This assembles the arithmetic probe from two ingredients:

* A robust tensor-price lower bound forbids approximating the target
  power by (i) an integer point of the cheaply generated symmetric span,
  divided by a large power of two, plus (ii) an integer multiple of a
  much larger power of two.
* Real lattice separation, with the atom argument of `Separation`,
  dualizes this to give a small integral vanishing probe.

Symmetry is essential to control the prices of both (i) and (ii);
indeed (ii) would also have to be symmetric. Span compression
(`Symmetric`) prices the lift of any raw symmetric tensor by
charging, up to lower-order terms, the number of copies times the
single-copy expensive price; and likewise for the cheap span.

This applies even with Laurent lifts. The key is to lift the putative
raw approximation to degree-sensitive tensor coordinates, extracting
degree zero. The extracted tensors to price are then (by interpolation)
still in the span of lifts evaluated at nonzero parameters, and we apply
span compression in those lifted formats. Mesh separation itself
is thus applied to raw tensors only.

Finally, pricing split powers at low order gives high-multiplicity
vanishing in one-copy coordinates.

# Inputs

This supplies assembly nodes `Multiplicity` and `LaurentMultiplicity`, from
`RobustPrice` and `Arith.TransferLaws`.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual

open Filter

variable {I X : Type} {L : Layout Plane X}
variable {E : LaurentLift I X} {n : ℕ}

/-! ## Extracting a Laurent coefficient by span -/

lemma extract_zero {J : Type} [Finite J] (deg : J → ℤ)
    (S : Submodule ℂ (J → ℂ))
    (x : J → ℂ) (hx : ∀ t : ℂ, t ≠ 0 → (fun i => t ^ deg i * x i) ∈ S) :
    (fun i => if deg i = 0 then x i else 0) ∈ S := by
  let := Fintype.ofFinite J
  suffices h : ∀ s : Finset ℤ, (∀ i, deg i ≠ 0 → deg i ∉ s → x i = 0) →
      (fun i => if deg i = 0 then x i else 0) ∈ S from
    h (Finset.univ.image deg) (fun i _ hi => (hi (Finset.mem_image_of_mem _ (Finset.mem_univ i))).elim)
  intro s
  induction s using Finset.induction_on generalizing x with
  | empty =>
    intro hs
    convert hx 1 one_ne_zero using 1
    all_goals try with_reducible_and_instances rfl
    funext i
    simp
    exact fun h => (hs i h (by simp)).symm
  | @insert d s _ ih =>
    intro hs
    by_cases hd : d = 0
    · exact ih x hx fun i h hi => hs i h (by simpa [hd, h])
    let a := (1 - (2:ℂ)^d)⁻¹
    let y (i) := a * ((2:ℂ)^deg i - 2^d) * x i
    have ne : 1 - (2:ℂ)^d ≠ 0 := by
      have h := (zpow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective.ne (Ne.symm hd)
      simpa using (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h))
    have eq : (fun i => if deg i = 0 then x i else 0) =
        (fun i => if deg i = 0 then y i else 0) := by
      funext i
      split
      · next h =>
          unfold y a
          rw [h, zpow_zero, inv_mul_cancel₀ ne, one_mul]
      · rfl
    rw [eq]
    refine ih y ?_ ?_
    · intro t ht
      convert S.smul_mem a (S.sub_mem (hx (t*2) (mul_ne_zero ht (by norm_num)))
        (S.smul_mem ((2:ℂ)^d) (hx t ht))) using 1
      all_goals try with_reducible_and_instances rfl
      funext i
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_zpow, y]
      ring
    · intro i hi hi'
      by_cases he : deg i = d
      · simp [y, he]
      · simp [y, hs i hi (by simpa [he])]

namespace LaurentLift
variable (E) (n)

lemma power_apply (t T x) :
    E.power n t T x =
      t ^ E.grade n x * (((tpow E.sign n x : ℤ) : ℂ) * T (E.row ∘ x)) := rfl

lemma power_tpi {t : ℂ} (ht : t ≠ 0) (F : Fin n → I → ℂ) :
    E.power n t (tpi F) = tpi fun k => E.eval t (F k) := by
  funext
  have h (f : Fin n → ℤ) (s : Finset (Fin n)) : t^(∑ i ∈ s, f i) = ∏ i ∈ s, t^(f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ ht, ih]
  simp [power_apply, eval, grade, Finset.prod_mul_distrib,
    h, mul_assoc]

lemma power_tpow {t : ℂ} (ht : t ≠ 0) (T) :
    E.power n t (tpow T n) = tpow (E.eval t T) n :=
  power_tpi _ _ ht _

lemma power_symmetric (t) {T} (hT : IsSymmetric T) :
    IsSymmetric (E.power n t T) := by
  intro σ x
  simp only [power_apply, grade]
  rw [isSymmetric_tpow E.sign n σ x, ← Function.comp_assoc, hT σ]
  rw [← Equiv.sum_comp σ (fun k => E.degree (x k))]
  rfl

lemma extract_apply (T x) :
    E.extract n T x = E.leadingSign n x * T (E.row ∘ x) := rfl

lemma extract_mem [Finite X] (S : Submodule ℂ ((Fin n → X) → ℂ))
    {T} (h : ∀ t : ℂ, t ≠ 0 → E.power n t T ∈ S) :
    E.extract n T ∈ S := by
  simpa only [show E.extract n T = _ from funext (E.extract_apply n T), leadingSign,
    apply_ite ((↑) : ℤ → ℂ), ite_mul, Int.cast_zero, zero_mul] using
    extract_zero (E.grade n) S
      (fun x => ((tpow E.sign n x : ℤ) : ℂ) * T (E.row ∘ x)) h

lemma norm_extract_le (T) (x) :
    ‖E.extract n T x‖ ≤ ‖T (E.row ∘ x)‖ := by
  rw [extract_apply, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Complex.norm_intCast]
  suffices |E.leadingSign n x| ≤ 1 by exact_mod_cast this
  unfold leadingSign
  split
  · rw [tpow_apply, Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => E.bound _)
  · simp

lemma extract_tpow (Y : I → ℤ)
    (hdeg : ∀ x, E.degree x < 0 → E.sign x * Y (E.row x) = 0) :
    E.extract n (tpow (fun i => (Y i : ℂ)) n) = tpow (E.leading fun i => Y i) n := by
  funext x
  simp only [extract_apply, leadingSign, tpow_apply, Function.comp_apply,
    apply_ite ((↑) : ℤ → ℂ), ite_mul, Int.cast_zero, zero_mul, Int.cast_prod,
    ← Finset.prod_mul_distrib, leading]
  by_cases hz : ∀ i, E.degree (x i) = 0
  · simp [grade, hz]
  push Not at hz
  obtain ⟨i, hi⟩ := hz
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (f := fun k =>
    if E.degree (x k) = 0 then (E.sign (x k) : ℂ) * Y (E.row (x k)) else 0) (ite_eq_right hi)]
  split
  · next hg =>
      obtain ⟨j, hj⟩ : ∃ j, E.degree (x j) < 0 := by
        by_contra! nn
        exact hi ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nn k)).mp hg i (Finset.mem_univ i))
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      exact_mod_cast hdeg _ hj
  · rfl

end LaurentLift

/-- If all evaluations are cheap, the leading coefficient is almost as cheap.
Uniformly for the extracted span of all such symmetric tensors. -/
lemma eventually_extract [Finite X] (E : LaurentLift I X)
    (hwidth : Width L.supp 100) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℝ) (A : Set ((Fin n → I) → ℂ)),
      (∀ T ∈ A, IsSymmetric T) →
      (∀ T ∈ A, ∀ t, t ≠ 0 → TP (L.pow n) (E.power n t T) p) →
      ∀ U ∈ Submodule.span ℂ A, TP (L.pow n) (E.extract n U) (p + ε*n) := by
  filter_upwards [eventually_tp_span (S := Plane) (I := X) hwidth.nonneg hε] with n hn
  intro p A hs ht U hu
  let B := {V | IsSymmetric V ∧ TP (L.pow n) V p}
  refine hn _ (L.pow n) (hwidth.subset (L.supp_pow _)) LinearMap.id p B
    (fun _ h => h.1) (fun _ h => h.2) (E.extract n U) ?_
  have h : Submodule.span ℂ A ≤ (Submodule.span ℂ B).comap (E.extract n) :=
    Submodule.span_le.mpr fun T hT => E.extract_mem n (Submodule.span ℂ B) (T := T) fun t hne =>
      Submodule.subset_span ⟨E.power_symmetric n t (hs T hT), ht T hT t hne⟩
  exact h hu

lemma symmetric_of_close {a : (Fin n → I) → ℂ} {d : (Fin n → I) → ℤ}
    (hs : IsSymmetric a) (hc : ∀ i, ‖a i - d i‖ < 1/2) :
    IsSymmetric (fun i => (d i : ℂ)) := by
  intro σ i
  have h : ‖(d (i ∘ σ) : ℂ) - d i‖ < 1 := by
    calc
      _ ≤ ‖(d (i ∘ σ) : ℂ) - a (i ∘ σ)‖ + ‖a (i ∘ σ) - d i‖ :=
        norm_sub_le_norm_sub_add_norm_sub ..
      _ < 1/2 + 1/2 := add_lt_add (by rw [norm_sub_rev]; exact hc _)
        (by rw [hs]; exact hc _)
      _ = _ := by norm_num
  rw [← Int.cast_sub, Complex.norm_intCast] at h
  have : |d (i ∘ σ) - d i| < 1 := by exact_mod_cast h
  rw [abs_lt] at this
  exact congrArg _ (by omega : d (i ∘ σ) = d i)

variable {w g d h B : ℝ} {Y : I → ℤ}

lemma word_card [Fintype I] (hI : (Nat.card I : ℝ) ≤ (2 : ℝ)^B) (n : ℕ) :
    (Fintype.card (Fin n → I) : ℝ) ≤ (2 : ℝ)^(B*n) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Fintype.card_eq_nat_card,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  gcongr

/-! ## Mesh obstruction -/

lemma far [Finite I] [RobustPrice]
    (hdeg : ∀ x, E.degree x < 0 → E.sign x * Y (E.row x) = 0)
    (hY : IsTarget L (E.leading fun i => Y i) w)
    (hwidth : Width L.supp 100)
    (hB : 100 ≤ B)
    (hX : (Nat.card X : ℝ) ≤ (2 : ℝ)^B)
    (hg : 0 < g) (hh : 0 < h)
    (hexpensive : ∀ T : I → ℂ, E.Price L T (w+h))
    {u v : ℕ} (hslope : u*(h+g/4) < v*(g/4)) :
    ∀ᶠ n : ℕ in atTop,
      ∀ Z ∈ cheapSpan L E w g n, (∀ i, ∃ c : ℤ, Z i = (c : ℂ)/2^(u*n)) →
      ∀ D : (Fin n → I) → ℤ, (∀ i, (2:ℤ)^(v*n) ∣ D i) →
      (∀ i, ‖tpow (fun j => (Y j : ℂ)) n i - Z i - D i‖ ≤ (2:ℝ)^(-2*B*n)) →
      False := by
  have : Finite X := hY.finite
  let := Fintype.ofFinite X
  have hg4 : 0 < g/4 := by positivity
  filter_upwards [
    RobustPrice.obstruction hY hg4 (by positivity) hslope,
    eventually_extract E hwidth hg4,
    eventually_ge_atTop 1] with n hr hp hn
  intro Z hZ hden D hdiv herr
  let Yc : I → ℂ := fun j => Y j
  let Dc : (Fin n → I) → ℂ := fun i => D i
  refine hr ⟨E.extract n Z, E.extract n Dc, ?_, ?_, ?_, ?_, ?_⟩
  · -- Cheap span prices Z.
    rw [show (w-g/4)*n = (w-g/2)*n + g/4*n by ring]
    exact hp _ _ (fun _ h => h.1) (fun _ h => h.2) Z hZ
  · -- All symmetric are expensive-priceable. Closeness forces D symmetric.
    rw [show (w+(h+g/4))*n = n*(w+h) + g/4*n by ring]
    have hs : IsSymmetric (tpow Yc n - Z) := by
      change (tpow Yc n - Z) ∈ symmetricSpace I ℂ n
      refine (symmetricSpace I ℂ n).sub_mem (isSymmetric_tpow Yc n) ?_
      exact span_le_symmetricSpace (fun _ h => h.1) hZ
    have hd : IsSymmetric Dc := by
      refine symmetric_of_close hs fun i => (herr i).trans_lt ?_
      rw [one_div, ← Real.rpow_neg_one]
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      have hbn := mul_le_mul hB (show (1:ℝ) ≤ n by exact_mod_cast hn)
        (by norm_num) (by linarith)
      linarith
    refine hp _ _ ?_ ?_ Dc hd.mem_span_tpow
    · rintro _ ⟨T, rfl⟩
      exact isSymmetric_tpow T n
    · rintro _ ⟨T, rfl⟩
      intro t ht
      rw [E.power_tpow n ht]
      exact (hexpensive T t ht).tpow n
  · intro x
    obtain ⟨c, hc⟩ := hden (E.row ∘ x)
    refine ⟨E.leadingSign n x * c, ?_⟩
    rw [LaurentLift.extract_apply, hc, Int.cast_mul, mul_div_assoc]
  · intro x
    obtain ⟨c, hc⟩ := hdiv (E.row ∘ x)
    refine ⟨E.leadingSign n x * c, ?_⟩
    simp only [LaurentLift.extract_apply, Dc, hc, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  · rw [← E.extract_tpow n Y hdeg]
    calc
      _ ≤ ∑ _x : Fin n → X, (2:ℝ)^(-2*B*n) := by
        refine Finset.sum_le_sum fun x _ => ?_
        simp only [← Pi.sub_apply, ← map_sub]
        exact (E.norm_extract_le ..).trans (herr _)
      _ ≤ (2:ℝ)^(B*n) * (2:ℝ)^(-2*B*n) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (word_card hX n) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_natCast,
          ← Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith [mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α := ℝ) n)]

/-- Choose denominator and modulus exponents (order B and B h/g respectively). -/
lemma exists_parameters (hB : 100 ≤ B) (hg : 0 < g) (hgh : g ≤ h) :
    ∃ u v : ℕ, u * (h + g/4) < v * (g/4) ∧
      20 * B ≤ u ∧ (v : ℝ) + 10 * B ≤ 10^6 * B * h/g := by
  have hp := hg.trans_le hgh
  have b : 0 < B := by linarith
  let u := ⌈20*B⌉₊
  let v := ⌈1000*B*h/g⌉₊
  have hu : (u : ℝ) < 21*B :=
    (Nat.ceil_lt_add_one (by positivity)).trans (by linarith)
  refine ⟨u, v, ?_, Nat.le_ceil _, ?_⟩
  · have hv : 1000*B*h ≤ v*g := (div_le_iff₀ hg).mp (Nat.le_ceil _)
    calc
      _ < (21*B)*(h+g/4) := by gcongr
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hgh b.le, mul_pos b hp]
  · have hv : (v : ℝ) < 1000*B*h/g+1 := Nat.ceil_lt_add_one (by positivity)
    refine (add_le_add_left hv.le _).trans ?_
    field_simp
    linarith [mul_le_mul_of_nonneg_left hgh b.le, mul_le_mul_of_nonneg_right hB hp.le]

lemma mesh_numeric [Fintype I] (hB : 100 ≤ B) (hI : (Nat.card I : ℝ) ≤ (2 : ℝ)^B)
    {u : ℕ} (hu : 20*B ≤ u) (hn : 0 < n) :
    (Fintype.card (Fin n → I) : ℝ) * (2:ℝ)^(10*B*n) * (2:ℝ)^((B+1)*n) <
      ((2^(u*n) : ℤ) : ℝ) ∧
    (Fintype.card (Fin n → I) : ℝ)^2 / (2:ℝ)^(10*B*n) ≤ (2:ℝ)^(-2*B*n) := by
  have two : (0:ℝ) < 2 := by norm_num
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · calc
      _ ≤ (2:ℝ)^(B*n) * (2:ℝ)^(10*B*n) * (2:ℝ)^((B+1)*n) := by
        gcongr; exact word_card hI n
      _ < _ := by
        push_cast
        rw [← Real.rpow_add two, ← Real.rpow_add two, ← Real.rpow_natCast (2:ℝ) (u*n),
          Nat.cast_mul]
        apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        rw [← add_mul, ← add_mul]
        exact mul_lt_mul_of_pos_right (by linarith) hn'
  · calc
      _ ≤ ((2:ℝ)^(B*n))^2 / (2:ℝ)^(10*B*n) := by
        gcongr; exact word_card hI n
      _ ≤ _ := by
        rw [sq, ← Real.rpow_add two, ← Real.rpow_sub two]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith [mul_le_mul_of_nonneg_right hB hn'.le]

/-- Arithmetic probe from mesh obstruction. -/
lemma eventually_probe [Fintype I] [RobustPrice] [Arith.TransferLaws]
    (hdeg : ∀ x, E.degree x < 0 → E.sign x * Y (E.row x) = 0)
    (hY : IsTarget L (E.leading fun i => Y i) w)
    (hwidth : Width L.supp 100)
    (hB : 100 ≤ B)
    (hI : (Nat.card I : ℝ) ≤ (2 : ℝ)^B)
    (hX : (Nat.card X : ℝ) ≤ (2 : ℝ)^B)
    (hg : 0 < g) (hgh : g ≤ h)
    (hexpensive : ∀ T : I → ℂ, E.Price L T (w+h)) :
    ∀ᶠ n : ℕ in atTop,
      ∃ p : Probe I Y (cheapTest L E w g) (B+1) (10^6*B*h/g), p.n = n := by
  obtain ⟨u, v, hslope, hu, hv⟩ := exists_parameters hB hg hgh
  filter_upwards [
    far hdeg hY hwidth hB hX hg (hg.trans_le hgh) hexpensive hslope,
    eventually_gt_atTop 0] with n hfar hn
  obtain ⟨hgap, herror⟩ := mesh_numeric hB hI hu hn
  obtain ⟨f, hf, hnon, hann⟩ :=
    mesh_separate (cheapSpan L E w g n) (tpow Y n)
      _ (2^(v*n)) (by positivity) (by positivity)
      _ _ (by positivity) hgap (by
        rintro ⟨z, d, hz, herr⟩
        refine hfar
          (((2:ℂ)^(u*n))⁻¹ • (fun i => (z i : ℂ)))
          (Submodule.smul_mem _ _ hz)
          (fun i => ⟨z i, (div_eq_inv_mul ..).symm⟩)
          (fun i => 2^(v*n)*d i) (fun i => dvd_mul_right ..) ?_
        intro i
        let r : ℝ := (tpow Y n i : ℤ) - (z i : ℝ) / (2^(u*n) : ℤ) -
          ((2^(v*n) : ℤ) : ℝ) * (d i : ℝ)
        have hr : ‖(r:ℂ)‖ ≤ (2:ℝ)^(-2*B*n) := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (herr i).trans herror
        simpa [r, tpow, div_eq_inv_mul] using hr)
  refine ⟨⟨n, hn, f, ?_, hnon, ?_⟩, rfl⟩
  · intro i
    refine (hf i).trans ?_
    rw [Int.cast_pow, Int.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul,
        ← Real.rpow_add (by norm_num : (0:ℝ)<2), ← add_mul]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)
  · intro x sym int house cheaply
    refine hann x int house fun σ =>
      Submodule.subset_span ⟨fun π i => congrArg σ (sym π i), cheaply σ⟩

/-! ## Low-order split powers -/

variable {θ : ℝ} {j : ℕ}

/-- A convenient crude entropy bound, in bits. -/
lemma logb_choose_le (hθ : 0 ≤ θ) (hj : (j:ℝ) ≤ θ*n) (hjn : j ≤ n) :
    Real.logb 2 (n.choose j) ≤ 4 * √θ * n := by
  rcases hθ.eq_or_lt with h|h
  · subst θ
    simp only [zero_mul, Nat.cast_nonpos] at hj
    simp [hj]
  let x := √θ
  have hx : 0 < x := Real.sqrt_pos.mpr h
  have sq : x * x = θ := Real.mul_self_sqrt hθ
  change _ ≤ 4 * x * n
  have hpow : x^j * n.choose j ≤ (x+1)^n := by
    rw [add_pow]
    simp only [one_pow, mul_one]
    exact Finset.single_le_sum
      (f := fun i => x^i * (n.choose i : ℝ)) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
    (by exact_mod_cast Nat.choose_pos hjn)]
  have hjx : j * x⁻¹ ≤ n * x := by
    rw [← div_eq_mul_inv, div_le_iff₀ hx, mul_assoc, sq, mul_comm (n : ℝ)]
    exact hj
  calc
    _ ≤ x⁻¹ ^ j * (x+1)^n := by
      rwa [inv_pow, le_inv_mul_iff₀ (pow_pos hx j)]
    _ ≤ (Real.exp x⁻¹)^j * (Real.exp x)^n := by
      gcongr
      · linarith [Real.add_one_le_exp x⁻¹]
      · exact Real.add_one_le_exp x
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
        Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), Real.exp_le_exp]
      have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
      linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ n * x by positivity)]

lemma cheap_split [Finite X]
    (hwidth : Width L.supp 100)
    (hg : 0 < g) (hgd : g ≤ d)
    (hθ : 0 ≤ θ) (hrate : 2*d*θ + 400*√θ ≤ g/2)
    {a b : I → ℂ}
    (ha : E.Price L a (w-g)) (hb : E.Price L b (w+d))
    (hj : (j:ℝ) ≤ θ * n) (hjn : j ≤ n) :
    cheapTest L E w g n (splitPower n j a b) := by
  let word (s : Finset (Fin n)) (i : Fin n) : I → ℂ :=
    if i ∈ s then b else a
  have hword : splitPower n j a b = ∑ s ∈ Finset.univ.powersetCard j, tpi (word s) := by
    funext x
    simp only [splitPower_sum_ite, Finset.sum_apply, tpi_apply, word, ite_apply]
  intro t ht
  rw [hword, map_sum]
  refine ((TP.sum_finset (p := (w-g)*n + 2*d*j)
    (s := Finset.univ.powersetCard j) (T := fun s => E.power n t (tpi (word s)))
    (hwidth.subset (L.supp_pow _)) ?_).congr (fun x => by rw [Finset.sum_apply])).mono ?_
  · intro s hs
    rw [E.power_tpi n ht]
    have hi (i : Fin n) : TP L (E.eval t (word s i))
        ((w-g) + if i ∈ s then 2*d else 0) := by
      unfold word
      split
      · exact (hb t ht).mono (by linarith)
      · simpa using ha t ht
    apply (TP.tpi hi).mono
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem]
    simp only [Finset.sum_const, Finset.card_univ, Finset.univ_inter, Fintype.card_fin,
      (Finset.mem_powersetCard.mp hs).2, nsmul_eq_mul]
    exact le_of_eq (by ring)
  · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    linarith only [logb_choose_le hθ hj hjn,
      mul_le_mul_of_nonneg_left hj (hg.le.trans hgd),
      mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg n)]

lemma pair_vanishes [Fintype I] [Finite X]
    (hwidth : Width L.supp 100)
    (hg : 0 < g) (hgd : g ≤ d)
    (hθ : 0 ≤ θ) (hrate : 2*d*θ + 400*√θ ≤ g/2)
    {H : ℝ} (p : Probe I Y (cheapTest L E w g) (B+1) H)
    (a b : I → qbar)
    (ha : Atom (E.Price L) B (w-g) a)
    (hb : Atom (E.Price L) B (w+d) b) :
    PairVanishes p.f θ a b := by
  apply PairVanishes.of_le_degree
  intro j hj hjn
  rw [splitDot_sum]
  refine p.annihilate (splitPower p.n j a b)
    (fun e i => splitPower_perm _ _ _ _ i e)
    (isIntegral_splitPower ha.integral hb.integral j) ?_ ?_
  · intro σ i
    rw [map_splitPower]
    exact norm_splitPower_le_bits (ha.house σ) (hb.house σ) j i
  · intro σ
    rw [show σ ∘ splitPower p.n j a b = splitPower p.n j (σ ∘ a) (σ ∘ b) from
      funext (map_splitPower σ _ _ _ _)]
    exact cheap_split hwidth hg hgd hθ hrate (ha.cheap σ) (hb.cheap σ) hj hjn

theorem LaurentMultiplicity.assemblyStep [Arith.TransferLaws] [RobustPrice] : LaurentMultiplicity := by
  constructor
  intro I X _ L E Y w hdeg hY hw B h g d θ hB hI hX hg hgd _ hdh hexp hθ _ hrate
  let := Fintype.ofFinite I
  have : Finite X := hY.finite
  filter_upwards [eventually_probe hdeg hY hw hB hI hX hg (hgd.trans hdh) hexp]
  rintro _ ⟨p, rfl⟩
  refine ⟨p.f, p.small, ?_, pair_vanishes hw hg hgd hθ hrate p⟩
  simpa [splitDot_zero, dotProduct] using p.nonzero

theorem Multiplicity.assemblyStep [Arith.TransferLaws] [RobustPrice] : Multiplicity :=
  @multiplicity_of_laurentMultiplicity LaurentMultiplicity.assemblyStep

end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_PadicLogarithms_Theorems
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions
set_option linter.all false
set_option linter.unusedVariables false

/-! # Algebraic independence and regulators of p-adic logarithms -/

section

theorem OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled :
    OAI.NumberTheory.Transcendence.Arith.TransferLaws :=
  @OAI.NumberTheory.Transcendence.Arith.TransferLaws.assemblyStep
end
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

theorem OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity :=
  @OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Arith.TransferLaws.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled_q847)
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

theorem OAI.NumberTheory.Transcendence.CurvePeriods.JetEstimate.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.JetEstimate :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.JetEstimate.assemblyStep

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Results.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Results :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Results.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.JetEstimate.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Results.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Results :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Results.assemblyStep

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromBridge.assembled_q847_oai :
    OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromBridge :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromBridge.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Results.assembled)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Results.assembled)
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromBridge.assembled_q847_oai := @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromBridge.assembled_q847_oai
