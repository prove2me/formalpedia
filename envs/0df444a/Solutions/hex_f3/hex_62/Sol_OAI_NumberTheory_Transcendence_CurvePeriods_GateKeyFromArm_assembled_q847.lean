-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.CurvePeriods.GateKeyFromArm.assembled_q847
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T00:33:08.109052+00:00
-- url     : https://prove2.me/submissions/28784da0-2fed-46a6-9d85-1157efb61b6b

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
import Definitions.hex_80.hex_fd.Def_OAIQ847CP054
import Theorems.hex_d1.hex_c2.Thm_OAI_NumberTheory_Transcendence_CurvePeriods_Bridge_KeyFromBridge_assembled_q847
import Theorems.hex_a8.hex_fb.Thm_OAI_NumberTheory_Transcendence_CurvePeriods_Bridge_Script_term_thin_q847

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

theorem coeff_map_apply {T : Type*} [CommSemiring T] (f : R →+* T)
    (p : MvPolynomial σ R) (m : σ →₀ ℕ) : coeff m (map f p) = f (coeff m p) :=
  coeff_map f p m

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
-- module Solutions.OAIQ847CP.Transcendence_Shared_PolyAction_Defs
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PolyAction.Mon.homogEquiv_apply _root_.OAI.NumberTheory.Transcendence.PolyAction.affMat_one _root_.OAI.NumberTheory.Transcendence.PolyAction.coeffVec_fromCoeffs _root_.OAI.NumberTheory.Transcendence.PolyAction.evalVec_apply_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution matrices

For fixed input and output lists of monomials, a polynomial substitution defines
a matrix. Rows correspond to output monomials, columns to input monomials; entries
are coefficients. Thus matrices act covariantly on evaluation columns (when closed
on the chosen lists). Affine specialization `affMat` indexes all monomials with a
total degree cutoff. We use ordinary monomials, not divided by factorials; for
instance the evaluation column always has coefficient 1 in degree zero.

This file has definitions and basics of the index `Mon`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ : Type*} {d : ℕ}

namespace Mon

theorem apply_le (m : Mon σ d) (i : σ) : m.val i ≤ d :=
  (Finsupp.le_degree i m.val).trans m.le

theorem card_le (σ : Type*) [Fintype σ] (d : ℕ) :
    Fintype.card (Mon σ d) ≤ (d + 1) ^ Fintype.card σ := by
  classical
  let f (m : Mon σ d) (i : σ) : Fin (d+1) := ⟨m.val i, Nat.lt_succ_iff.mpr (m.apply_le i)⟩
  have hf : Function.Injective f := by
    intro x y h; ext i
    exact congrArg Fin.val (congrFun h i)
  simpa using Fintype.card_le_of_injective f hf

end Mon

open MvPolynomial

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Clock
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Clock.aff_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.L_central _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.L_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.drift_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.drift_yStep _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joint clock spaces and operator filtration

Paper 6 §i15 (algebra) and §i16 (space for one active slot), with
**dual scalar clocks**. Scalar registers are now ordinary polynomials:
offsets translate the variables instead of multiplying by exponentials.
This turns all the gauges needed during exchange into affine substitutions,
which preserve a joint downward-closed finite mask (`Clock`).

We also replace explicit Weyl/shadow calculus with a finite matrix
filtration (`Filtered`). It has two types of conditions:

* limited degree rise, for joint and scalar degrees;
* limited degree drop **at every translated origin**, for flags consisting
  of a scalar variable and the slow variables in the same sample slice.

The former lets us budget space without boundary/truncation errors.
The latter will make it easy to conjugate filtered operators by gauges,
compose them, and re-express them via limited-order divided derivatives.

Here are standalone definitions and basic lemmas; in particular these
definitions are independent of estimates/parameters for their use in the
loop construction and arithmetic bridge.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

namespace Clock

variable {I C Y : Type}

/-! ## Degree functions -/

theorem grade_mono (i : I) (c : Option C) : Monotone (grade (Y := Y) i c) := by
  rintro d e h
  obtain ⟨a, rfl⟩ := le_iff_exists_add.mp h
  simp

section
variable [Fintype I] [Fintype C] [Fintype Y]

theorem flag_eq_sum (i : I) (c : C) (d : Mon I C Y) :
    flag i c d = d (.inl c, i) + ∑ y, d (.inr y, i) := by
  classical
  rw [flag, Finsupp.weight_apply, Finsupp.sum_fintype, Fintype.sum_prod_type_right,
      Finset.sum_eq_single i]
  · simp [Fintype.sum_sum_type, InFlag]
  · intro j _ hj; simp [Fintype.sum_sum_type, InFlag, hj]
  · simp
  · simp

end

/-! ## Indices -/

variable (k : Clock I C Y)

variable {k}

theorem Allows.mono {d e : Mon I C Y} (h : k.Allows e) (hle : d ≤ e) : k.Allows d :=
  fun i c ↦ (grade_mono i c hle).trans (h i c)

namespace Idx

variable [Fintype I] [Fintype C] [Fintype Y]

theorem card_le (k : Clock I C Y) :
    Fintype.card k.Idx ≤ (k.order + 1) ^ Fintype.card (Alphabet I C Y) :=
  (Fintype.card_le_of_embedding (toMon k)).trans (PolyAction.Mon.card_le ..)

end Idx

/-! ## Affine substitutions -/

variable {R S : Type*}

section
variable [CommSemiring R]

open scoped Matrix

theorem yMat_eq [iI : DecidableEq I] [iC : DecidableEq C] (M : I → Matrix Y Y R) :
    yMat C M = Matrix.blockDiagonal (fun i ↦ Matrix.fromBlocks 1 0 0 (M i)) := by
  unfold yMat
  congr!

theorem yMat_map [CommSemiring S] (M : I → Matrix Y Y R) (f : R →+* S) :
    (yMat C M).map f = yMat C (fun i ↦ (M i).map f) := by
  classical
  simp only [yMat_eq, Matrix.blockDiagonal_map _ f (map_zero f), Matrix.fromBlocks_map,
    Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_zero _ (map_zero f)]

end

end Clock

/-! ## Matrix support relations -/

section
variable {m n k R S : Type*}

namespace Routed

variable {p : m → n → Prop} {M N : Matrix m n R}

section
variable [Zero R]

theorem zero : Routed p (0 : Matrix m n R) :=
  fun _ _ h ↦ (h rfl).elim

theorem mono (h : Routed p M) {q : m → n → Prop} (hle : ∀ ⦃x y⦄, p x y → q x y) :
    Routed q M :=
  fun _ _ hn ↦ hle (h hn)

theorem one [One R] [DecidableEq m] {p : m → m → Prop} (hp : ∀ x, p x x) :
    Routed p (1 : Matrix m m R) := by
  intro x y hne
  by_cases h : x = y
  · rw [h]; apply hp
  · exact (hne (by simp [h])).elim

theorem map [Zero S] (h : Routed p M) (f : R → S) (hf : f 0 = 0) :
    Routed p (M.map f) := by
  intro x y hne
  by_contra hxy
  exact hne (by rw [Matrix.map_apply, h.eq_zero hxy, hf])

end

theorem add [AddZeroClass R] (h : Routed p M) (h' : Routed p N) :
    Routed p (M + N) := by
  intro x y hne
  by_contra hxy
  exact hne (by rw [Matrix.add_apply, h.eq_zero hxy, h'.eq_zero hxy, add_zero])

theorem smul [Semiring R] (h : Routed p M) (a : R) : Routed p (a • M) := by
  intro x y hne
  by_contra hxy
  exact hne (by rw [Matrix.smul_apply, h.eq_zero hxy, smul_zero])

end Routed
end

/-! ## Operator filtration -/

namespace Clock

variable {I C Y : Type} {k k' k'' : Clock I C Y} {R : Type*}

theorem RiseOK.allows {d e : Mon I C Y}
    (h : RiseOK k' k d e) (he : k.Allows e) : k'.Allows d := by
  intro i c
  specialize h i c
  specialize he i c
  omega

theorem RiseOK.add_iff {d e f : Mon I C Y} :
    RiseOK k' k (d + f) (e + f) ↔ RiseOK k' k d e := by
  unfold RiseOK
  simp only [map_add]
  apply forall₂_congr
  intro i c
  omega

theorem RiseRel.refl (d : k.Idx) : RiseRel d d :=
  fun _ _ ↦ le_rfl

variable {q r : I → ℕ}

theorem DropRel.refl (d : k.Idx) : DropRel q d d :=
  fun _ _ ↦ Nat.le_add_right _ _

theorem DropRel.mono {d : k'.Idx} {e : k.Idx}
    (h : DropRel q d e) (hle : q ≤ r) : DropRel r d e :=
  fun i c ↦ (h i c).trans (Nat.add_le_add_left (hle i) _)

variable [Fintype I] [Fintype C] [Fintype Y] [CommRing R]

namespace Filtered

variable {M N : Matrix k'.Idx k.Idx R}

theorem mono (h : Filtered q M) (hle : q ≤ r) : Filtered r M :=
  ⟨h.rise, fun u ↦ (h.drop u).mono fun _ _ hd ↦ hd.mono hle⟩

theorem zero : Filtered q (0 : Matrix k'.Idx k.Idx R) :=
  ⟨.zero, fun _ ↦ by rw [Matrix.mul_zero, Matrix.zero_mul]; exact .zero⟩

theorem add (h : Filtered q M) (h' : Filtered q N) : Filtered q (M + N) where
  rise := h.rise.add h'.rise
  drop u := by
    rw [Matrix.mul_add, Matrix.add_mul]
    exact (h.drop u).add (h'.drop u)

theorem smul (h : Filtered q M) (a : R) : Filtered q (a • M) where
  rise := h.rise.smul a
  drop u := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact (h.drop u).smul a

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Matrix k'.Idx k.Idx R}
    (h : ∀ i ∈ s, Filtered q (f i)) : Filtered q (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (Filtered q) (fun _ _ ↦ add) zero h

end Filtered

end Clock
end OAI.NumberTheory.Transcendence.CurvePeriods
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

end act

theorem card_prod_idx (X Y : Shape) :
    Fintype.card (X.prod Y).Idx = Fintype.card X.Idx * Fintype.card Y.Idx := by
  rw [Fintype.card_congr (split X Y), Fintype.card_prod]

section
variable [CommSemiring R]

variable (T : X.Idx → R) (U : Y.Idx → R) (V : Z.Idx → R)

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

end MvPolynomial
end
end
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
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Exchange
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.score_nonempty _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exchange interface

Counterpart of paper 6 §i16. The central specification here is
`AdmitsSwap`, for one high and a family of low charts (constant
matrices, repeated across the samples). All its high and low models
are given **in base coordinates** as are all norms and errors.

Exchange acts on

* the active clock mask,
* a **slot**: (payload, buffer) × (coarse, carrier).

The position at which to take a gauge consists only of payload and
coarse coordinates. Exchange is to swap payload with carrier at high,
in the gauge frame and up to small faults. A displacement of payload
afterwards can give a desired scalar translation at high, while at low
the same displacement gives *some* affordable scalar translation.

We thus allow nonzero moves even at low. In return the low model for
the exchange itself can be cleaner: in the gauge frame just a filtered
operator (blockwise on the clocks), plus thin rank loss.
-/

section
noncomputable section

set_option maxSynthPendingDepth 4

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace Bridge

open Pace Seed

open scoped Kronecker

/-! ## Matrix tools -/

section
variable {m n v k l h R S : Type*}

theorem cut_ext {A B : Matrix (m × k) (n × l) R}
    (he : ∀ i j, cut A i j = cut B i j) : A = B :=
  Matrix.ext fun (x, i) (y, j) ↦ congrArg (fun T ↦ T x y) (he i j)

theorem cut_blockDiagonal [Zero R] [DecidableEq k] (A : k → Matrix m n R) (i j) :
    cut (Matrix.blockDiagonal A) i j = if i = j then A i else 0 := by
  apply Matrix.ext
  intro x y
  rw [cut_apply, Matrix.blockDiagonal_apply]
  split <;> rfl

theorem cut_kronecker [CommSemiring R] (A : Matrix m n R) (B : Matrix k l R) (i j) :
    cut (A ⊗ₖ B) i j = (B i j) • A :=
  Matrix.ext fun x y ↦ mul_comm (A x y) (B i j)

variable [Semiring R] [Fintype n]

theorem cut_mul [Fintype l] (A : Matrix (m × k) (n × l) R) (B : Matrix (n × l) (v × h) R) (i j) :
    cut (A * B) i j = ∑ t, cut A i t * cut B t j := by
  apply Matrix.ext
  intro x y
  simp only [cut_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type_right]

theorem cut_diag_mul [Fintype k] [DecidableEq k] (A : k → Matrix m n R)
    (B : Matrix (n × k) (v × h) R) (i j) :
    cut (Matrix.blockDiagonal A * B) i j = A i * cut B i j := by
  rw [cut_mul, Finset.sum_eq_single i]
  · rw [cut_blockDiagonal, ite_eq_left rfl]
  · intro t _ ht; rw [cut_blockDiagonal, ite_eq_right (Ne.symm ht), Matrix.zero_mul]
  · simp

theorem cut_mul_diag [Fintype l] [DecidableEq l] (A : Matrix (m × k) (n × l) R)
    (B : l → Matrix n v R) (i j) :
    cut (A * Matrix.blockDiagonal B) i j = cut A i j * B j := by
  rw [cut_mul, Finset.sum_eq_single j]
  · rw [cut_blockDiagonal, ite_eq_left rfl]
  · intro t _ ht; rw [cut_blockDiagonal, ite_eq_right ht, Matrix.mul_zero]
  · simp

end

section
variable {m n k l R S : Type} {r s : ℝ}

namespace Factors
section
variable [Semiring R] {A B : Matrix m n R}

theorem mono (h : Factors r A) (hle : r ≤ s) : Factors s A :=
  let ⟨d, f, hd, hA⟩ := h; ⟨d, f, hd.trans hle, hA⟩

theorem zero : Factors 0 (0 : Matrix m n R) :=
  ⟨Empty, inferInstance, by simp, 0, 0, Matrix.zero_mul _⟩

theorem mul_left [Fintype m] (h : Factors r A) (B : Matrix k m R) :
    Factors r (B * A) := by
  obtain ⟨d, f, hd, U, V, rfl⟩ := h
  exact ⟨d, f, hd, B * U, V, Matrix.mul_assoc ..⟩

theorem mul_right [Fintype n] (h : Factors r A) (B : Matrix n k R) :
    Factors r (A * B) := by
  obtain ⟨d, f, hd, U, V, rfl⟩ := h
  exact ⟨d, f, hd, U, V * B, (Matrix.mul_assoc ..).symm⟩

theorem submatrix (h : Factors r A) (i : k → m) (j : l → n) :
    Factors r (A.submatrix i j) := by
  obtain ⟨d, f, hd, U, V, rfl⟩ := h
  exact ⟨d, f, hd, _, _, Matrix.submatrix_mul_equiv U V i (Equiv.refl d) j⟩

theorem map [Semiring S] (h : Factors r A) (g : R →+* S) :
    Factors r (A.map g) := by
  obtain ⟨d, f, hd, U, V, rfl⟩ := h
  exact ⟨d, f, hd, _, _, Matrix.map_mul.symm⟩

theorem add (h : Factors r A) (h' : Factors s B) :
    Factors (r + s) (A + B) := by
  obtain ⟨d, f, hd, U, V, rfl⟩ := h
  obtain ⟨d', f', hd', U', V', rfl⟩ := h'
  refine ⟨d ⊕ d', inferInstance, ?_, _, _, Matrix.fromCols_mul_fromRows ..⟩
  rw [Fintype.card_sum, Nat.cast_add]
  exact add_le_add hd hd'

end

end Factors
end

/-! ## Arithmetic gate height -/

section
open MvPolynomial

variable {m n V : Type*} {b b' : ℝ} {d d' : qbar}

theorem mem_ints {p : MvPolynomial V qbar} :
    p ∈ ints V ↔ ∀ e, IsIntegral ℤ (coeff e p) := Iff.rfl

namespace Den

theorem mono (h : Den b d) (hle : b ≤ b') : Den b' d :=
  ⟨h.ne, h.integral, fun σ ↦ (h.house σ).trans (Real.exp_le_exp.mpr hle)⟩

theorem one : Den 0 1 :=
  ⟨one_ne_zero, isIntegral_one, fun σ ↦ by simp⟩

theorem mul (h : Den b d) (h' : Den b' d') : Den (b + b') (d * d') where
  ne := mul_ne_zero h.ne h'.ne
  integral := h.integral.mul h'.integral
  house σ := by
    rw [map_mul, norm_mul, Real.exp_add]
    exact mul_le_mul (h.house σ) (h'.house σ) (norm_nonneg _) (Real.exp_pos _).le

end Den

end

/-! ## Parameters -/

variable {L : ℕ}

/-! ## Positions and slot labels -/

namespace Tiles

variable (t : Tiles)

variable (p : Pace L)

theorem swapMat_apply (R : Type*) [Zero R] [One R] (x y) :
    t.swapMat p R x y = if x = t.swap p y then 1 else 0 :=
  Matrix.one_apply

end Tiles

/-! ## Exchange specification -/

open Filter

end Bridge
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_MvPolynomial_Hasse
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hasse derivatives of multivariate polynomials

General-purpose API for Taylor expansion in several variables over an
arbitrary commutative semiring. Includes the multi-index binomial coefficients
`Finsupp.choose`.

* `MvPolynomial.hasseSeries`: universal expansion `p ↦ p(X + Y)`.
* `MvPolynomial.hasse k`: the `Y^k` coefficient, as a linear map. Explicit
  formulas `hasse_monomial`, `coeff_hasse`, `hasse_mul`, `hasse_hasse`.
* `MvPolynomial.eval₂Hom_add_vars`: Taylor expansion at arbitrary values in
  a commutative semiring.
* `MvPolynomial.translate`: translation of variables by a constant vector;
  coefficients via Hasse derivatives.
-/

section
noncomputable section

variable {σ : Type*}

namespace Finsupp

variable (n k : σ →₀ ℕ)

theorem choose_of_support_subset {s : Finset σ} (h : k.support ⊆ s) :
    n.choose k = ∏ i ∈ s, (n i).choose (k i) :=
  k.prod_of_support_subset h _ fun _ _ => Nat.choose_zero_right _

theorem choose_fintype [Fintype σ] : n.choose k = ∏ i, (n i).choose (k i) :=
  choose_of_support_subset _ _ (Finset.subset_univ _)

variable {n k}

theorem choose_ne_zero_iff : n.choose k ≠ 0 ↔ k ≤ n := by
  simp only [choose, prod, Finset.prod_ne_zero_iff, mem_support_iff, Nat.choose_ne_zero_iff]
  refine ⟨fun h i => ?_, fun h i _ => h i⟩
  by_cases hi : k i = 0
  · simp [hi]
  exact h i hi

@[simp] theorem choose_eq_zero_iff : n.choose k = 0 ↔ ¬ k ≤ n :=
  not_ne_iff.symm.trans (not_congr choose_ne_zero_iff)

variable (n k)

theorem choose_le_two_pow : n.choose k ≤ 2 ^ n.degree := by
  by_cases h : k ≤ n
  · rw [degree_apply, ← Finset.prod_pow_eq_pow_sum, choose_of_support_subset _ _ (support_mono h)]
    exact Finset.prod_le_prod' fun _ _ => Nat.choose_le_two_pow _ _
  simp [choose_eq_zero_iff.mpr h]

theorem choose_add_single (i : σ) :
    (n + single i 1).choose k =
      n.choose k + (if k i = 0 then 0 else n.choose (k - single i 1)) := by
  classical
  let s := insert i k.support
  have hi : i ∈ s := Finset.mem_insert_self ..
  have hk : k.support ⊆ s := Finset.subset_insert ..
  rw [choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ hk, ← s.mul_prod_erase _ hi,
    choose_of_support_subset _ _ (support_tsub.trans hk), ← s.mul_prod_erase _ hi]
  rw [show ∏ x ∈ s.erase i, ((n + single i 1 : σ →₀ ℕ) x).choose (k x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    show ∏ x ∈ s.erase i, (n x).choose ((k - single i 1 : σ →₀ ℕ) x) =
        ∏ x ∈ s.erase i, (n x).choose (k x) from Finset.prod_congr rfl fun x hx => by
        simp [(Finset.mem_erase.mp hx).1.symm],
    add_apply, tsub_apply, single_eq_same]
  split_ifs with h
  · simp [h]
  rw [Nat.choose_succ_left _ _ (Nat.pos_of_ne_zero h), add_mul, add_comm]

end Finsupp

namespace MvPolynomial

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable (k n : σ →₀ ℕ) (p q : MvPolynomial σ R)

theorem hasse_C [DecidableEq σ] (a : R) :
    hasse k (C a) = if k = 0 then C a else 0 := by
  simp only [← coeff_hasseSeries, hasseSeries_C, coeff_C, eq_comm]

theorem hasse_X_mul (i : σ) :
    hasse k (X i * p) =
      X i * hasse k p + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  classical
  rw [← coeff_hasseSeries, map_mul, hasseSeries_X, add_mul, coeff_add_apply, coeff_C_mul_apply, coeff_X_mul_apply]
  simp only [coeff_hasseSeries, Finsupp.mem_support_iff, Ne, ite_not]

theorem hasse_mul_X (i : σ) :
    hasse k (p * X i) =
      hasse k p * X i + if k i = 0 then 0 else hasse (k - Finsupp.single i 1) p := by
  rw [mul_comm, hasse_X_mul, mul_comm]

theorem hasse_monomial (a : R) :
    hasse k (monomial n a) = monomial (n - k) (n.choose k * a) := by
  classical
  induction n using Finsupp.induction_add_single_one generalizing k with
  | zero =>
    rw [← C_apply, hasse_C]
    split_ifs with h
    · simp [h]
    · rw [Finsupp.choose_eq_zero_iff.mpr (by simpa), Nat.cast_zero, zero_mul, map_zero]
  | add_single n i ih =>
    rw [monomial_add_single, pow_one, hasse_mul_X, ih, ih, Finsupp.choose_add_single,
      Nat.cast_add, add_mul, map_add]
    congr 1
    · by_cases h : k ≤ n
      · rw [← tsub_add_eq_add_tsub h, monomial_add_single, pow_one]
      · simp [Finsupp.choose_eq_zero_iff.mpr h]
    · split_ifs with h
      · simp
      rw [tsub_tsub_eq_add_tsub_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero h))]

section Translate

variable (a b : σ → R)

theorem translate_eq_map_eval : translate a p = map (eval a) (hasseSeries p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem coeff_translate : coeff k (translate a p) = eval a (hasse k p) := by
  rw [translate_eq_map_eval, coeff_map_apply, coeff_hasseSeries]

end Translate

end MvPolynomial
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_MvPolynomial_Support
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

lemma _root_.Finsupp.card_le_of_apply_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : σ → ℕ}
    (h : ∀ d ∈ s, ∀ i, d i ≤ b i) : s.card ≤ ∏ i, (b i + 1) := by
  classical
  let f (d : s) (i : σ) : Fin (b i + 1) := ⟨d.val i, Nat.lt_succ_iff.mpr (h d d.property i)⟩
  have hf : Function.Injective f := by
    intro d e hde
    ext i
    exact congrArg Fin.val (congrFun hde i)
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective f hf

lemma _root_.Finsupp.card_le_of_degree_le [Fintype σ] {s : Finset (σ →₀ ℕ)} {b : ℕ}
    (h : ∀ d ∈ s, d.degree ≤ b) : s.card ≤ (b + 1) ^ Fintype.card σ := by
  simpa using Finsupp.card_le_of_apply_le (b := fun _ => b)
    (fun d hd i => (Finsupp.le_degree i d).trans (h d hd))

lemma card_support_le [Fintype σ] (p : MvPolynomial σ R) :
    p.support.card ≤ (p.totalDegree + 1) ^ Fintype.card σ :=
  Finsupp.card_le_of_degree_le fun _ => degree_le_totalDegree

end MvPolynomial
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_PolyAction_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition of polynomial substitutions

Generic composition and evaluation laws, under a closure condition `ClosedOn` checking
support containment in a chosen monomial list. Their affine specializations on the
monomials of degree `≤ d` have no side conditions.

Also weight estimates for supports, including the following flag preservation. Given
weights per variable, if nonzero entries in the affine map entail input weight ≤
output weight (taking input weight zero for translations), then nonzero entries of
its monomial substitution matrix also entail input weight ≤ output weight (for
additive weights on monomials).

`AGL.sym` is the representation of the affine group on monomial values.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ υ : Type*} {R S : Type*} {I J K : Type*} {d : ℕ}

section

variable [CommMonoid R] [CommMonoid S]

lemma monoEval_prod [Fintype σ] (m : σ →₀ ℕ) (x : σ → R) :
    monoEval m x = ∏ i, (x i) ^ m i :=
  Finsupp.prod_fintype m _ (fun _ => pow_zero _)

lemma monoEval_mul (m : σ →₀ ℕ) (x y : σ → R) :
    monoEval m (x * y) = monoEval m x * monoEval m y := by
  simp [monoEval, mul_pow, Finsupp.prod, Finset.prod_mul_distrib]

end

open MvPolynomial
open scoped Matrix

variable [CommSemiring R] [CommSemiring S]

section subMat

variable (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R)

lemma map_subMat (φ : R →+* S) :
    (subMat out inp f).map φ = subMat out inp (fun i => map φ (f i)) := by
  ext i j
  rw [Matrix.map_apply, subMat_apply, ← coeff_map, map_monoEval, subMat_apply]

end subMat

section affine

variable [Fintype σ] (M : Matrix τ σ R) (b : τ → R)

lemma map_affine (φ : R →+* S) (i : τ) :
    map φ (affine M b i) = affine (M.map φ) (φ ∘ b) i := by
  simp [affine]

end affine

section affMat

variable [Fintype σ] (d : ℕ) (M : Matrix τ σ R) (b : τ → R)

lemma fromCoeffs_affMat (m : Mon τ d) :
    fromCoeffs (affMat d M b m) = monoEval m.val (affine M b) :=
  (closedOn_affine d M b).sum_monomial Mon.val_injective m

end affMat

end OAI.NumberTheory.Transcendence.PolyAction

/-!
## Affine group on monomials

The representation on monomial evaluations and its polynomial formula.
In positive characteristic, still uses ordinary monomials (do not identify
it with a symmetrized tensor power via division).
-/
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_PolyAction_Triangular
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Translation and triangularity

Binomial formula for translation matrices on monomials; top-degree
block depends only on the linear part.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial

variable {σ τ R : Type*} [Fintype σ] [CommSemiring R] {d : ℕ}

section shift
variable [DecidableEq σ]

lemma bind₁_affine_shift (b : σ → R) : bind₁ (affine 1 b) = translate b := by
  ext i
  simp [affine, Matrix.one_apply, add_comm]

lemma coeff_monoEval_affine_shift (b : σ → R) (m n : σ →₀ ℕ) :
    coeff n (monoEval m (affine 1 b)) = (m.choose n : R) * monoEval (m - n) b := by
  rw [← bind₁_monomial_one, bind₁_affine_shift, coeff_translate, hasse_monomial,
    mul_one, eval_monomial]
  rfl

lemma coeff_monoEval_affine_shift_prod (b : σ → R) (m n : σ →₀ ℕ) :
    coeff n (monoEval m (affine 1 b)) =
      ∏ i, (((m i).choose (n i) : R) * b i ^ (m i - n i)) := by
  rw [coeff_monoEval_affine_shift, monoEval_prod, Finsupp.choose_fintype, Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  simp [Finsupp.tsub_apply]

end shift

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Affine
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.L_central _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.L_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.act_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.drift_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.drift_yStep _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine substitutions on joint clocks and operator filtration

Upper affine substitutions preserve all masks. Their conjugation
action—also for rectangular operators—preserves the filtration, since
for any chosen origin we may change the origin on the other side of the
substitution and just need the support of a linear substitution.

Thus we get gauges. We also give basic operation and base-change lemmas.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Clock

open PolyAction MvPolynomial
open scoped Matrix

variable {I C Y : Type} {R S : Type*}

section
variable [CommSemiring R]
variable {M N : Matrix (Alphabet I C Y) (Alphabet I C Y) R}

variable [Fintype I] [Fintype C] [Fintype Y] (k : Clock I C Y)

theorem aff_apply (M : Matrix (Alphabet I C Y) (Alphabet I C Y) R) (v) (d e) :
    k.aff M v d e = coeff d.val (monoEval e.val (affine M v)) := rfl

theorem aff_map [CommSemiring S] (M : Matrix (Alphabet I C Y) (Alphabet I C Y) R)
    (v) (f : R →+* S) :
    (k.aff M v).map f = k.aff (M.map f) (f ∘ v) := by
  rw [aff, Matrix.transpose_map, map_subMat, aff]
  simp_rw [map_affine]

theorem aff_zero_map [CommSemiring S] (M : Matrix (Alphabet I C Y) (Alphabet I C Y) R)
    (f : R →+* S) :
    (k.aff M 0).map f = k.aff (M.map f) 0 := by
  rw [aff_map, show f ∘ (0 : Alphabet I C Y → R) = 0 from funext fun _ ↦ map_zero f]

theorem shift_mul (u v : Alphabet I C Y → R) :
    k.shift u * k.shift v = k.shift (u + v) := by
  classical
  rw [k.shift_eq u, aff_mul_shift, shift_eq]

theorem shift_map [CommSemiring S] (u : Alphabet I C Y → R) (f : R →+* S) :
    (k.shift u).map f = k.shift (f ∘ u) := by
  classical
  rw [shift_eq, aff_map, Matrix.map_one _ (map_zero f) (map_one f), shift_eq]

theorem shift_rise (u : Alphabet I C Y → R) : Routed RiseRel (k.shift u) := by
  classical
  rw [shift_eq]
  exact aff_rise _ Upper.one _

theorem shift_apply (u : Alphabet I C Y → R) (d e : k.Idx) :
    k.shift u d e = (e.val.choose d.val : R) * monoEval (e.val - d.val) u := by
  classical
  rw [shift_eq, aff_apply]
  exact coeff_monoEval_affine_shift ..

theorem shift_zero_row (u : Alphabet I C Y → R) (e : k.Idx) :
    k.shift u 0 e = monoEval e.val u := by
  simp [shift_apply]

theorem shift_eq_zero (u : Alphabet I C Y → R) {d e : k.Idx} (h : ¬d.val ≤ e.val) :
    k.shift u d e = 0 := by
  rw [shift_apply, Finsupp.choose_eq_zero_iff.mpr h, Nat.cast_zero, zero_mul]

theorem yLift_map [CommSemiring S] (M : I → Matrix Y Y R) (f : R →+* S) :
    (k.yLift M).map f = k.yLift (fun i ↦ (M i).map f) := by
  rw [yLift, aff_zero_map, yMat_map, yLift]

variable [DecidableEq I] [DecidableEq C] [DecidableEq Y]

theorem shift_zero : k.shift (R := R) 0 = 1 := by
  rw [shift_eq, aff_one]

end

/-! ## Recentering, products, base change -/

variable [Fintype I] [Fintype C] [Fintype Y] [CommRing R] [CommRing S]
variable {a b c : Clock I C Y} {q r : I → ℕ}

theorem center_mul_shift (u : Alphabet I C Y → R) (F : Matrix b.Idx a.Idx R) :
    center u F * a.shift u = b.shift u * F := by
  classical
  rw [center, Matrix.mul_assoc, shift_mul, neg_add_cancel, shift_zero, Matrix.mul_one]

theorem center_one [DecidableEq I] [DecidableEq C] [DecidableEq Y]
    (u : Alphabet I C Y → R) : center u (1 : Matrix a.Idx a.Idx R) = 1 := by
  rw [center, Matrix.mul_one, shift_mul, add_neg_cancel, shift_zero]

theorem center_mul (u : Alphabet I C Y → R)
    (F : Matrix c.Idx b.Idx R) (G : Matrix b.Idx a.Idx R) :
    center u (F * G) = center u F * center u G := by
  rw [center, center.eq_1 u G, ← Matrix.mul_assoc (center u F), ← Matrix.mul_assoc (center u F),
    center_mul_shift, Matrix.mul_assoc (c.shift u) F G]

@[simp] theorem zero_center (F : Matrix b.Idx a.Idx R) : center 0 F = F := by
  classical simp [center, shift_zero]

theorem center_center (u v : Alphabet I C Y → R) (F : Matrix b.Idx a.Idx R) :
    center u (center v F) = center (u + v) F := by
  simp only [center, neg_add_rev, ← shift_mul, Matrix.mul_assoc]

theorem center_map (u : Alphabet I C Y → R) (F : Matrix b.Idx a.Idx R) (f : R →+* S) :
    (center u F).map f = center (f ∘ u) (F.map f) := by
  have h : f ∘ (-u) = -(f ∘ u) := funext fun _ ↦ map_neg f _
  rw [center, Matrix.map_mul, Matrix.map_mul, shift_map, shift_map, h, center]

theorem eval₂_symbol (F : Matrix b.Idx a.Idx R) (f : R →+* S) (u : Alphabet I C Y → S) :
    (symbol F).map (eval₂Hom f u) = center u (F.map f) := by
  rw [symbol, center_map]
  rw [show (eval₂Hom f u) ∘ X = u from funext (eval₂Hom_X' f u)]
  exact congrArg (center u) (Matrix.ext fun i j ↦ eval₂Hom_C f u (F i j))

theorem eval_symbol (F : Matrix b.Idx a.Idx R) (u : Alphabet I C Y → R) :
    (symbol F).map (eval u) = center u F :=
  eval₂_symbol F (RingHom.id R) u

namespace Filtered

variable {F : Matrix b.Idx a.Idx R}

theorem one [DecidableEq I] [DecidableEq C] [DecidableEq Y] :
    Filtered q (1 : Matrix a.Idx a.Idx R) where
  rise := .one RiseRel.refl
  drop u := by
    change Routed _ (_root_.OAI.NumberTheory.Transcendence.CurvePeriods.Clock.center u 1)
    rw [center_one]
    exact .one DropRel.refl

theorem mul {F : Matrix c.Idx b.Idx R} {G : Matrix b.Idx a.Idx R}
    (h : Filtered q F) (h' : Filtered r G) :
    Filtered (q + r) (F * G) where
  rise := h.rise.mul h'.rise (fun _ _ _ ↦ RiseRel.trans)
  drop u := by
    change Routed _ (_root_.OAI.NumberTheory.Transcendence.CurvePeriods.Clock.center u (F * G))
    rw [center_mul]
    exact (h.drop_center u).mul (h'.drop_center u) (fun _ _ _ ↦ DropRel.trans)

variable [Infinite R] [IsDomain R] in
theorem drop_symbol (h : Filtered q F) : Routed (DropRel q) (symbol F) := by
  intro x y hne
  by_contra hxy
  apply hne
  apply MvPolynomial.funext
  intro u
  rw [map_zero]
  change (symbol F).map (eval u) x y = 0
  rw [eval_symbol]
  exact (h.drop_center u).eq_zero hxy

theorem map [Infinite R] [IsDomain R] (h : Filtered q F) (f : R →+* S) :
    Filtered q (F.map f) where
  rise := h.rise.map f (map_zero f)
  drop u := by
    change Routed _ (_root_.OAI.NumberTheory.Transcendence.CurvePeriods.Clock.center u (F.map f))
    rw [← eval₂_symbol]
    exact h.drop_symbol.map _ (map_zero _)

theorem center (h : Filtered q F) (u : Alphabet I C Y → R) :
    Filtered q (center u F) where
  rise :=
    let h₁ : Routed RiseRel (b.shift u * F) :=
      (shift_rise b u).mul h.rise (fun _ _ _ ↦ RiseRel.trans)
    h₁.mul (shift_rise a _) (fun _ _ _ ↦ RiseRel.trans)
  drop v := by
    change Routed _ (Clock.center v (Clock.center u F))
    rw [center_center]
    exact h.drop_center _

end Filtered

/-! ## Gauge conjugation -/

end OAI.NumberTheory.Transcendence.CurvePeriods.Clock
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_MatOp
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Estimates for the ℓ∞ operator norm on rectangular matrices

The norm here is Mathlib's `Matrix.Norms.Operator`: supremum over rows of
the sum of entrywise norms. The row or column type may be empty.

See also `Matrix.linfty_opNorm_mul` for the rectangular product estimate.
-/

section

noncomputable section

open scoped Matrix Matrix.Norms.Operator Kronecker
open Finset

namespace Matrix

variable {m n p q r s R S : Type*}

variable [Fintype m] [Fintype n] [Fintype p] [Fintype q] {c : ℝ}

section Basic

variable [SeminormedAddCommGroup R] [SeminormedAddCommGroup S]

theorem opNorm_le_iff {A : Matrix m n R} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ ∀ i, ∑ j, ‖A i j‖ ≤ c := by
  change ‖A‖₊ ≤ ⟨c, hc⟩ ↔ _
  erw [linfty_opNNNorm_def, Finset.sup_le_iff]
  simp only [mem_univ, forall_const]
  refine forall_congr' fun i => ?_
  constructor
  · intro h
    have h' : (↑(∑ j, ‖A i j‖₊) : ℝ) ≤ c := NNReal.coe_le_coe.mpr h
    rw [NNReal.coe_sum] at h'
    exact h'
  · intro h
    have h' : (↑(∑ j, ‖A i j‖₊) : ℝ) ≤ c := by
      rw [NNReal.coe_sum]
      exact h
    exact NNReal.coe_le_coe.mp h'

theorem row_le_opNorm (A : Matrix m n R) (i : m) :
    ∑ j, ‖A i j‖ ≤ ‖A‖ :=
  (opNorm_le_iff (norm_nonneg _)).mp le_rfl i

theorem entry_le_opNorm (A : Matrix m n R) (i : m) (j : n) : ‖A i j‖ ≤ ‖A‖ :=
  le_trans (single_le_sum (fun k _ => norm_nonneg (A i k)) (mem_univ j)) (A.row_le_opNorm i)

theorem opNorm_le_card {A : Matrix m n R} (hc : 0 ≤ c) (h : ∀ i j, ‖A i j‖ ≤ c) :
    ‖A‖ ≤ Fintype.card n * c := by
  refine (opNorm_le_iff (by positivity)).mpr (fun i => ?_)
  simpa [nsmul_eq_mul] using sum_le_card_nsmul univ _ c (fun j _ => h i j)

theorem opNorm_mono {A : Matrix m n R} {B : Matrix m n S}
    (h : ∀ i j, ‖A i j‖ ≤ ‖B i j‖) : ‖A‖ ≤ ‖B‖ :=
  (opNorm_le_iff (norm_nonneg _)).mpr fun i =>
    (sum_le_sum fun j _ => h i j).trans (B.row_le_opNorm i)

theorem opNorm_map_le (A : Matrix m n R) (f : R → S) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    ‖A.map f‖ ≤ ‖A‖ :=
  opNorm_mono fun _ _ => hf _

theorem opNorm_one_le [One R] [NormOneClass R] [DecidableEq m] :
    ‖(1 : Matrix m m R)‖ ≤ 1 := by
  change ‖diagonal (fun _ : m => (1 : R))‖ ≤ 1
  rw [linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => norm_one.le

theorem opNorm_submatrix_le (A : Matrix m n R) (u : p → m) {v : q → n} (hv : Function.Injective v) :
    ‖A.submatrix u v‖ ≤ ‖A‖ := by
  refine (opNorm_le_iff (norm_nonneg _)).mpr fun i => le_trans ?_ (A.row_le_opNorm (u i))
  classical
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (image v univ))
    (fun _ _ _ => norm_nonneg _))
  rw [sum_image hv.injOn]
  exact le_rfl

theorem opNorm_submatrix_equiv (A : Matrix m n R) (u : p ≃ m) (v : q ≃ n) :
    ‖A.submatrix u v‖ = ‖A‖ := by
  refine le_antisymm (A.opNorm_submatrix_le _ v.injective) ?_
  simpa using (A.submatrix u v).opNorm_submatrix_le u.symm v.symm.injective

theorem opNorm_blockDiagonal_le [DecidableEq p] {A : p → Matrix m n R}
    (hc : 0 ≤ c) (h : ∀ i, ‖A i‖ ≤ c) :
    ‖blockDiagonal A‖ ≤ c := by
  rw [opNorm_le_iff hc]
  rintro ⟨i, k⟩
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (((A k).row_le_opNorm i).trans (h k))
  simp [blockDiagonal_apply, apply_ite (‖·‖)]

end Basic

theorem opNorm_kronecker_le [NonUnitalSeminormedRing R]
    (A : Matrix m n R) (B : Matrix p q R) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (opNorm_le_iff (by positivity)).mpr fun i =>
    le_trans ?_ (mul_le_mul (A.row_le_opNorm i.1) (B.row_le_opNorm i.2)
      (sum_nonneg fun _ _ => norm_nonneg _) (norm_nonneg _))
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => norm_mul_le _ _

end Matrix
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Height
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height calculus for the exchange and bridge

Operations respecting `GateHeight` etc.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open MvPolynomial
open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm Kronecker

set_option maxSynthPendingDepth 4

variable {m n k l ι V : Type*} {b b' : ℝ} {d d' : qbar}
local notation "P" => MvPolynomial V qbar
variable {A : Matrix m n (MvPolynomial V qbar)}

theorem C_mem_ints : C d ∈ ints V ↔ IsIntegral ℤ d :=
  C_mem_coeffsSubring

theorem ints_mul {x y : P} (h : C d * x ∈ ints V) (h' : C d' * y ∈ ints V) :
    C (d * d') * (x * y) ∈ ints V := by
  rw [map_mul, mul_mul_mul_comm]
  exact mul_mem h h'

theorem clears_one : Clears 1 A ↔ ∀ i j, A i j ∈ ints V := by
  simp only [Clears, map_one, one_mul]

namespace Clears

theorem one [DecidableEq m] : Clears 1 (1 : Matrix m m P) := by
  refine clears_one.mpr fun i j ↦ ?_
  rw [Matrix.one_apply]
  split
  · exact one_mem _
  · exact zero_mem _

theorem sum {s : Finset ι} {A : ι → Matrix m n P} (h : ∀ i ∈ s, Clears d (A i)) :
    Clears d (∑ i ∈ s, A i) := by
  intro i j
  rw [Matrix.sum_apply, Finset.mul_sum]
  exact sum_mem fun t ht ↦ h t ht i j

theorem mul [Fintype n] {B : Matrix n k P} (h : Clears d A) (h' : Clears d' B) :
    Clears (d * d') (A * B) := by
  intro i j
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact sum_mem fun t _ ↦ ints_mul (h i t) (h' t j)

theorem kronecker {B : Matrix k l P} (h : Clears d A) (h' : Clears d' B) :
    Clears (d * d') (A ⊗ₖ B) :=
  fun i j ↦ ints_mul (h i.1 j.1) (h' i.2 j.2)

theorem submatrix (h : Clears d A) (u : k → m) (v : l → n) :
    Clears d (A.submatrix u v) :=
  fun i j ↦ h (u i) (v j)

theorem blockDiagonal [DecidableEq ι] {A : ι → Matrix m n P} (h : ∀ i, Clears d (A i)) :
    Clears d (Matrix.blockDiagonal A) := by
  intro i j
  rw [Matrix.blockDiagonal_apply]
  split
  · exact h _ _ _
  · rw [mul_zero]; exact zero_mem _

end Clears

section
variable {R S F : Type*} [Semiring R] [Semiring S] [FunLike F R S] [RingHomClass F R S]

theorem mapMat_kronecker (f : F) (A : Matrix m n R) (B : Matrix k l R) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f :=
  Matrix.ext fun i j ↦ map_mul f (A i.1 j.1) (B i.2 j.2)

theorem mapMat_sum (f : F) (s : Finset ι) (A : ι → Matrix m n R) :
    (∑ i ∈ s, A i).map f = ∑ i ∈ s, (A i).map f :=
  Matrix.ext fun i j ↦ by simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]

end

variable [Fintype m] [Fintype n] [Fintype k] [Fintype l]

namespace House

theorem mono (h : House b A) (hle : b ≤ b') : House b' A :=
  fun σ ↦ (h σ).trans (Real.exp_le_exp.mpr hle)

theorem one [DecidableEq m] : House 0 (1 : Matrix m m P) := by
  intro σ
  rw [Matrix.map_one _ (map_zero _) (map_one _), Real.exp_zero]
  exact Matrix.opNorm_one_le

theorem mul {B : Matrix n k P} (h : House b A) (h' : House b' B) :
    House (b + b') (A * B) := by
  intro σ
  rw [Matrix.map_mul, Real.exp_add]
  exact (Matrix.linfty_opNorm_mul ..).trans
    (mul_le_mul (h σ) (h' σ) (norm_nonneg _) (Real.exp_pos _).le)

theorem kronecker {B : Matrix k l P} (h : House b A) (h' : House b' B) :
    House (b + b') (A ⊗ₖ B) := by
  intro σ
  rw [mapMat_kronecker, Real.exp_add]
  exact (Matrix.opNorm_kronecker_le ..).trans
    (mul_le_mul (h σ) (h' σ) (norm_nonneg _) (Real.exp_pos _).le)

theorem submatrix (h : House b A) (u : k → m) {v : l → n} (hv : Function.Injective v) :
    House b (A.submatrix u v) :=
  fun σ ↦ ((A.map (map σ)).opNorm_submatrix_le u hv).trans (h σ)

theorem blockDiagonal [Fintype ι] [DecidableEq ι] {A : ι → Matrix m n P}
    (h : ∀ i, House b (A i)) : House b (Matrix.blockDiagonal A) := by
  intro σ
  rw [Matrix.blockDiagonal_map _ _ (map_zero _)]
  exact Matrix.opNorm_blockDiagonal_le (Real.exp_pos _).le fun i ↦ h i σ

theorem sum {s : Finset ι} {A : ι → Matrix m n P} (h : ∀ i ∈ s, House b (A i))
    (hle : s.card * Real.exp b ≤ Real.exp b') :
    House b' (∑ i ∈ s, A i) := by
  intro σ
  rw [mapMat_sum]
  refine (norm_sum_le ..).trans (le_trans ?_ hle)
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i hi ↦ h i hi σ

end House

namespace Budget

theorem mono (h : Budget b d A) (hle : b ≤ b') : Budget b' d A :=
  ⟨h.den.mono hle, h.clears, h.house.mono hle⟩

theorem height (h : Budget b d A) : GateHeight b A := ⟨d, h⟩

theorem one [DecidableEq m] : Budget 0 1 (1 : Matrix m m P) :=
  ⟨.one, .one, .one⟩

theorem mul {B : Matrix n k P} (h : Budget b d A) (h' : Budget b' d' B) :
    Budget (b + b') (d * d') (A * B) :=
  ⟨h.den.mul h'.den, h.clears.mul h'.clears, h.house.mul h'.house⟩

theorem kronecker {B : Matrix k l P} (h : Budget b d A) (h' : Budget b' d' B) :
    Budget (b + b') (d * d') (A ⊗ₖ B) :=
  ⟨h.den.mul h'.den, h.clears.kronecker h'.clears, h.house.kronecker h'.house⟩

theorem submatrix (h : Budget b d A) (u : k → m) {v : l → n} (hv : Function.Injective v) :
    Budget b d (A.submatrix u v) :=
  ⟨h.den, h.clears.submatrix u v, h.house.submatrix u hv⟩

theorem blockDiagonal [Fintype ι] [DecidableEq ι] {A : ι → Matrix m n P}
    (hd : Den b d) (h : ∀ i, Budget b d (A i)) : Budget b d (Matrix.blockDiagonal A) :=
  ⟨hd, .blockDiagonal (fun i ↦ (h i).clears), .blockDiagonal (fun i ↦ (h i).house)⟩

theorem sum {s : Finset ι} {A : ι → Matrix m n P}
    (hd : Den b' d) (h : ∀ i ∈ s, Budget b d (A i))
    (hle : s.card * Real.exp b ≤ Real.exp b') :
    Budget b' d (∑ i ∈ s, A i) :=
  ⟨hd, .sum (fun i hi ↦ (h i hi).clears), .sum (fun i hi ↦ (h i hi).house) hle⟩

end Budget

namespace GateHeight

theorem mono (h : GateHeight b A) (hle : b ≤ b') : GateHeight b' A :=
  let ⟨_, h⟩ := h; (h.mono hle).height

theorem mul {B : Matrix n k P} (h : GateHeight b A) (h' : GateHeight b' B) :
    GateHeight (b + b') (A * B) :=
  let ⟨_, h⟩ := h; let ⟨_, h'⟩ := h'
  (h.mul h').height

theorem submatrix (h : GateHeight b A) (u : k → m) {v : l → n} (hv : Function.Injective v) :
    GateHeight b (A.submatrix u v) :=
  let ⟨_, h⟩ := h; (h.submatrix u hv).height

end GateHeight

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_PolyAction_Bounds
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on substitution matrices

A general rule transports additive and (graded) multiplicative bounds. Consequences
include coefficient ring degree bounds and ultrametric bounds. We also give norm
bounds, via weighted ℓ¹ as well as the scoped norm instance; these bound even sums
of norms on a row.

For perturbation bounds, we include general Lipschitz estimates in `MvPolynomial`.
These compare evaluations with the variables perturbed, paying an extra factor of
the degree. In the matrix case this gives estimates for perturbing the affine
coefficients (or a general substitution).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial
open scoped MvPolynomialNorm

variable {σ τ υ I J : Type*} {R : Type*} {d : ℕ} {B : ℝ}

section Graded

variable [CommSemiring R]

lemma coeff_monoEval_graded (P : (τ →₀ ℕ) → R → Prop)
    (zero : ∀ m, P m 0) (one : P 0 1)
    (add : ∀ {m a b}, P m a → P m b → P m (a + b))
    (mul : ∀ {m n a b}, P m a → P n b → P (m + n) (a * b))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, P (Finsupp.single i 1) (coeff n (f i)))
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) : P m (coeff n (monoEval m f)) := by
  classical
  induction m using Finsupp.induction_single_one generalizing n with
  | zero =>
    rw [monoEval_zero, coeff_one_apply]
    split
    · exact one
    · exact zero _
  | step m i ih =>
    rw [monoEval_add, monoEval_single, pow_one, coeff_mul_apply]
    exact Finset.sum_induction _ _ (fun _ _ => add) (zero _) (fun _ _ => mul (ih _) (hf _ _))

lemma coeff_affine_prop [Fintype σ] (P : R → Prop) (zero : P 0)
    {M : Matrix τ σ R} {b : τ → R} {i : τ}
    (hM : ∀ j, P (M i j)) (hb : P (b i)) (n : σ →₀ ℕ) :
    P (coeff n (affine M b i)) := by
  by_cases h : coeff n (affine M b i) = 0
  · rwa [h]
  rcases (mem_support_affine ..).mp (mem_support_iff.mpr h) with ⟨j, rfl, -⟩|⟨rfl, -⟩
  · simpa using hM j
  · simpa using hb

lemma totalDegree_coeff_monoEval_le {f : τ → MvPolynomial σ (MvPolynomial υ R)}
    (hf : ∀ i n, (coeff n (f i)).totalDegree ≤ d)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    (coeff n (monoEval m f)).totalDegree ≤ m.degree * d :=
  coeff_monoEval_graded (fun m a => totalDegree a ≤ m.degree * d)
    (by simp) (by simp)
    (fun ha hb => (totalDegree_add ..).trans (max_le ha hb))
    (fun ha hb => by rw [map_add, add_mul]; exact (totalDegree_mul ..).trans (add_le_add ha hb))
    (fun i n => by simpa using hf i n) m n

lemma totalDegree_subMat_le (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ)
    {f : τ → MvPolynomial σ (MvPolynomial υ R)}
    (hf : ∀ i n, (coeff n (f i)).totalDegree ≤ d) (i j) :
    (subMat out inp f i j).totalDegree ≤ (out i).degree * d :=
  totalDegree_coeff_monoEval_le hf _ _

lemma totalDegree_affMat_le [Fintype σ] {k : ℕ}
    {M : Matrix τ σ (MvPolynomial υ R)} {b : τ → MvPolynomial υ R}
    (hM : ∀ i j, (M i j).totalDegree ≤ k)
    (hb : ∀ i, (b i).totalDegree ≤ k)
    (m : Mon τ d) (n : Mon σ d) :
    (affMat d M b m n).totalDegree ≤ d * k :=
  (totalDegree_subMat_le Mon.val Mon.val (f := affine M b)
    (fun i => coeff_affine_prop (fun a => totalDegree a ≤ k) (by simp) (hM i) (hb i)) m n).trans
    (Nat.mul_le_mul_right k m.le)

end Graded

section Seminorm

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ] {v : F}

open scoped NNReal

lemma l1_eq_sum_on (v : F) (r : σ → ℝ≥0) [Fintype I]
    (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    l1 v r p = ∑ i, v (coeff (idx i) p) * radiusWeight r (idx i) := by
  let e : I ↪ (σ →₀ ℕ) := ⟨idx, hi⟩
  have h : p.support ⊆ Finset.univ.map e := by
    intro m hm
    obtain ⟨i, rfl⟩ := hp m hm
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [l1_apply_of_support_subset v r h, Finset.sum_map]
  rfl

lemma l1_affine (v : F) (r : σ → ℝ≥0) [Fintype σ]
    (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    l1 v r (affine M b i) = (∑ j, v (M i j) * r j) + v (b i) := by
  let idx (x : Option σ) : σ →₀ ℕ := x.elim 0 (Finsupp.single · 1)
  have hi : Function.Injective idx := by
    rintro (_|x) (_|y) h
    · rfl
    · simpa [idx] using h.symm
    · simp [idx] at h
    · exact congrArg some ((Finsupp.single_left_injective (one_ne_zero (α := ℕ))) h)
  rw [l1_eq_sum_on v r idx hi, Fintype.sum_option, add_comm]
  · simp [idx]
  · intro m hm
    rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩
    · exact ⟨some j, rfl⟩
    · exact ⟨none, rfl⟩

lemma seminorm_monoEval_le (h1 : v 1 ≤ 1)
    {a : σ → R} {r : σ → ℝ≥0} (ha : ∀ i, v (a i) ≤ r i)
    (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ radiusWeight r m := by
  induction m using Finsupp.induction_single_one with
  | zero => simpa
  | step m i ih =>
    rw [monoEval_add, monoEval_single, radiusWeight_add, radiusWeight_single, pow_one, pow_one]
    exact (map_mul_le_mul ..).trans (mul_le_mul ih (ha i) (apply_nonneg ..) (radiusWeight_nonneg ..))

lemma seminorm_monoEval_le_pow (h1 : v 1 ≤ 1) (hB : 0 ≤ B)
    {a : σ → R} (ha : ∀ i, v (a i) ≤ B) (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ B ^ m.degree := by
  exact (seminorm_monoEval_le (r := fun _ => ⟨B, hB⟩) h1 ha m).trans_eq
    (radiusWeight_const ⟨B, hB⟩ m)

end Seminorm

section Norm

variable [SeminormedCommRing R]

lemma norm_affine [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    ‖affine M b i‖ = (∑ j, ‖M i j‖) + ‖b i‖ := by
  simp [norm_eq_l1, l1_affine]

lemma norm_eq_sum_on [Fintype I] (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ‖p‖ = ∑ i, ‖coeff (idx i) p‖ := by
  rw [norm_eq_l1]
  simpa using l1_eq_sum_on (SeminormedRing.toRingSeminorm R) 1 idx hi hp

lemma norm_fromCoeffs [Finite σ] (c : Mon σ d → R) :
    ‖fromCoeffs c‖ = ∑ m, ‖c m‖ := by
  rw [norm_eq_sum_on Mon.val Mon.val_injective
    (totalDegree_le_iff_Mon.mp (totalDegree_fromCoeffs c))]
  simp_rw [← coeffVec_apply, coeffVec_fromCoeffs]

lemma sum_norm_affMat_eq [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ = ‖monoEval m.val (affine M b)‖ := by
  rw [← norm_fromCoeffs, fromCoeffs_affMat]

variable [NormOneClass R]

lemma norm_monoEval_le (hB : 0 ≤ B) {a : σ → R}
    (ha : ∀ i, ‖a i‖ ≤ B) (m : σ →₀ ℕ) :
    ‖monoEval m a‖ ≤ B ^ m.degree :=
  seminorm_monoEval_le_pow (v := SeminormedRing.toRingSeminorm R) (by simp) hB ha m

lemma norm_evalVec_le (hB : 1 ≤ B) {a : σ → R} (ha : ∀ i, ‖a i‖ ≤ B) (m : Mon σ d) :
    ‖evalVec d a m‖ ≤ B ^ d :=
  (norm_monoEval_le (zero_le_one.trans hB) ha m.val).trans (pow_le_pow_right₀ hB m.le)

variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}

lemma sum_norm_affMat_le_of_affine (hB : 1 ≤ B)
    (h : ∀ i, ‖affine M b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d := by
  rw [sum_norm_affMat_eq]
  exact norm_evalVec_le hB h m

lemma sum_norm_affMat_le_of_sum (hB : 1 ≤ B)
    (h : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d :=
  sum_norm_affMat_le_of_affine hB (by simpa only [norm_affine]) m

lemma norm_affMat_le_of_sum (hB : 1 ≤ B)
    (h : ∀ i, (∑ j, ‖M i j‖) + ‖b i‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n‖ ≤ B ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le_of_sum hB h m)

end Norm

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Bounds
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clock bounds and frame changes

Norm, degree and integral-ring estimates for basic affine operators.

We also establish the filtration bound for frame corrections in loop
models. For power series matrices acting on slow variables from slice
`i`, equal to the identity modulo `X ^ l i`, the joint matrix's `n`th
coefficient lies in filtration `n / l i`. This amounts, after recentering,
to divisibility bounds for translation matrices.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods

open PolyAction
open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm
set_option maxSynthPendingDepth 4

variable {I C Y : Type} [Fintype I] [Fintype C] [Fintype Y]
variable {R V : Type*}

namespace Clock

/-! ## Norm and degree -/

section
variable [SeminormedCommRing R] [NormOneClass R]
variable (k : Clock I C Y) {B : ℝ}
variable {M : Matrix (Alphabet I C Y) (Alphabet I C Y) R} {v : Alphabet I C Y → R}

theorem norm_aff_le_of_sum (hB : 1 ≤ B) (h : ∀ x, (∑ y, ‖M x y‖) + ‖v x‖ ≤ B) :
    ‖k.aff M v‖ ≤ Fintype.card k.Idx * B ^ k.order :=
  Matrix.opNorm_le_card (by positivity) fun d e ↦
    norm_affMat_le_of_sum hB h (Idx.toMon k e) (Idx.toMon k d)

theorem norm_shift_le (hB : 0 ≤ B) (hv : ∀ x, ‖v x‖ ≤ B) :
    ‖k.shift v‖ ≤ Fintype.card k.Idx * (1 + B) ^ k.order := by
  classical
  rw [shift_eq]
  apply norm_aff_le_of_sum _ (le_add_of_nonneg_right hB)
  intro x
  exact add_le_add ((Matrix.row_le_opNorm _ x).trans Matrix.opNorm_one_le) (hv x)

end

section
variable [CommSemiring R] (k : Clock I C Y)

open MvPolynomial

variable {v : Alphabet I C Y → MvPolynomial V R} {D : ℕ}

theorem degree_aff_le {M : Matrix (Alphabet I C Y) (Alphabet I C Y) (MvPolynomial V R)}
    (hM : ∀ x y, (M x y).totalDegree ≤ D) (hv : ∀ x, (v x).totalDegree ≤ D) (d e) :
    (k.aff M v d e).totalDegree ≤ k.order * D :=
  totalDegree_affMat_le hM hv (Idx.toMon k e) (Idx.toMon k d)

end

/-! ## Integrality -/

end Clock

/-! ## Frame corrections -/

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Core_Growth
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

theorem R_pos {L : ℕ} (h : 0 < L) : 0 < R L := pow_pos h _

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

theorem K_pos (L s : ℕ) : 0 < K L s := pow_pos (by decide) _

theorem K_mono (L : ℕ) : Monotone (K L) := by
  intro a b h
  unfold K
  apply Nat.pow_le_pow_right (by decide)
  gcongr

theorem K_succ (L s : ℕ) : K L (s+1) = K L s * 2 ^ (L * R L) := by
  rw [K, K, ← pow_add, add_assoc _ (_ * _) _, add_mul, one_mul]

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

theorem T_le_D (i : Samples L) : p.T ≤ p.D i :=
  (Nat.le_self_pow (by decide : 10 ≠ 0) _).trans (p.D_lb i)

theorem D_le_N (i : Samples L) : p.D i ≤ p.N := by
  rw [← p.N_eq i]
  exact Nat.le_mul_of_pos_left _ (p.w_pos _)

theorem wD (i : Samples L) : (p.w i : ℝ) * p.D i = p.N := by
  exact_mod_cast p.N_eq i

theorem light_mul : p.light * p.T = p.N :=
  div_mul_cancel₀ _ (by have := p.T_pos; positivity)

theorem light_pos : 0 < p.light := div_pos (by exact_mod_cast p.N_pos) (by exact_mod_cast p.T_pos)

theorem light_le : p.light ≤ p.N :=
  p.light_mul ▸ le_mul_of_one_le_right p.light_pos.le (by exact_mod_cast p.T_pos)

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

theorem tendsto_D (i : Samples L) : Tendsto (fun p => p.D i) (fast L) atTop :=
  tendsto_atTop_mono (fun p => p.T_le_D _) (tendsto_T _)

theorem tendsto_N (L : ℕ) : Tendsto N (fast L) atTop :=
  tendsto_atTop_mono (fun p => p.D_le_N _) (tendsto_D 0)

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

theorem growth_mono {s t : ℕ} (h : s ≤ t) (i) : growth p s i ≤ growth p t i := by
  unfold growth; gcongr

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

theorem extra_sublight (i : Samples L) : Sublight (fun p => (extra p i : ℝ)) :=
  (D_sublight i).nat_mono (fun p => extra_le p i)

theorem Dplus_sublight (i : Samples L) : Sublight (fun p => (Dplus p i : ℝ)) := by
  simp only [Dplus, Nat.cast_add]
  exact (D_sublight i).add (extra_sublight i)

theorem scalar_A_sublight (L s : ℕ) :
    Sublight (fun p : Pace L => (Fintype.card (scalarShape p s).A : ℝ)) := by
  simp only [scalarShape, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
  apply Sublight.prod
  exact fun _ _ => Sublight.prod (fun i _ => D_sublight i)

theorem scalar_C_sublight (L s : ℕ) :
    Sublight (fun p : Pace L => (Fintype.card (scalarShape p s).C : ℝ)) := by
  simp only [scalarShape, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
  apply Sublight.prod
  exact fun _ _ => Sublight.prod (fun i _ => Dplus_sublight i)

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

/-! ## Heights -/

end Seed
end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_MaskCost
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.score_nonempty _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inl _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inr _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Growth costs for exchange

The buffer price has linear exponent `lam^20 * N` in gate
amplification; as a mere dimension the buffer is cheap. The clock
dimensions and costs of fixed affine gauges are also cheap.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Clock Asymptotics Filter
open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxSynthPendingDepth 4

/-! ## Buffer -/

variable {L : ℕ}

theorem M_le (p : Pace L) : (M p : ℝ) ≤ lam L ^ 20 * p.N :=
  Nat.floor_le (mul_nonneg (pow_nonneg (lam_pos L).le _) (Nat.cast_nonneg _))

theorem M_le_N (p : Pace L) : M p ≤ p.N :=
  Nat.cast_le (α := ℝ) |>.mp ((M_le p).trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
    (pow_le_one₀ (lam_pos L).le (lam_le_one L))))

theorem sublight_M (L : ℕ) : Sublight (fun p : Pace L ↦ (M p : ℝ)) :=
  (N_sublight L).nat_mono M_le_N

theorem M_eq (L : ℕ) : ∀ᶠ p in fast L, (M p : ℝ) = lam L ^ 20 * p.N := by
  let d := ((2 : ℕ) ^ (L ^ 2)) ^ 20
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [eventually_dvd L hd] with p hp
  have dvd : d ∣ p.N := by rw [← p.N_eq 0]; exact dvd_mul_of_dvd_right (hp 0) _
  have he : ((p.N / d : ℕ) : ℝ) = lam L ^ 20 * p.N := by
    rw [Nat.cast_div_charZero dvd, lam, inv_pow, div_eq_inv_mul]
    simp [d]
  rw [M, ← he, Nat.floor_natCast]

theorem tendsto_M (L : ℕ) : Tendsto M (fast L) atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp (tendsto_N L)).const_mul_atTop (pow_pos (lam_pos L) 20))

namespace Tiles

theorem sublight_head (t : Tiles) (L : ℕ) :
    Sublight (fun p : Pace L ↦ (Fintype.card (t.Head p) : ℝ)) := by
  simp only [Head, Buffer, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact (Sublight.const _).mul (sublight_M L)

end Tiles

/-! ## Clock sizes -/

variable {Y : Type}

namespace LightMask

variable {k : Pace L → StageClock L Y}

theorem of_total (h : ∀ i, (fun p ↦ ((k p).total i : ℝ)) =o[fast L] light) :
    LightMask k := by
  unfold LightMask
  simp only [order, Nat.cast_sum]
  convert IsLittleO.sum (s := Finset.univ)
    (A := fun i p ↦ ((k p).total i : ℝ)) (fun i _ ↦ h i) using 1
  all_goals try with_reducible_and_instances rfl
  funext p
  simp only [Finset.sum_apply]

theorem bound (h : LightMask k) (d : ℕ) :
    ∀ᶠ p in fast L, (k p).order * d ≤ p.N := by
  filter_upwards [little_light_bound (IsLittleO.const_mul_left h (d : ℝ)) zero_lt_one] with p hp
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, mul_comm]
  rw [one_mul] at hp
  exact hp.trans p.light_le

theorem card [Fintype Y] (h : LightMask k) :
    Sublight (fun p ↦ (Fintype.card (k p).Idx : ℝ)) := by
  have hs : Sublight (fun p ↦ ((k p).order : ℝ)) :=
    (Sublight.exp h).mono (fun _ ↦ Nat.cast_nonneg _) fun _ ↦
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine Sublight.nat_mono ?_ (fun p ↦ Idx.card_le _)
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  exact (hs.add (Sublight.const 1)).pow _

end LightMask

theorem light_aMask (L : ℕ) (Y : Type) : LightMask (fun p : Pace L ↦ aMask p Y) := by
  apply LightMask.of_total
  intro i
  simpa only [aMask, Nat.cast_add, Nat.cast_mul] using
    (slowLen_little_light i).add ((D_little_light i).const_mul_left (m L : ℝ))

theorem light_cMask (L : ℕ) (Y : Type) : LightMask (fun p : Pace L ↦ cMask p Y) := by
  apply LightMask.of_total
  intro i
  simpa only [cMask, Nat.cast_add, Nat.cast_mul] using
    (slowLen_little_light i).add ((D_little_light i).const_mul_left ((3 * m L : ℕ) : ℝ))

variable [Fintype Y]

/-! ## Fixed affine substitution costs -/

namespace LightMask

variable {k : Pace L → StageClock L Y} {S : Type*}
local notation "𝔸" => Alphabet (Samples L) (Cells L) Y

section
variable [SeminormedCommRing S] [NormOneClass S]

theorem aff (h : LightMask k) (M : Matrix 𝔸 𝔸 S) (v : 𝔸 → S) :
    Sublight (fun p ↦ ‖(k p).aff M v‖) :=
  (h.card.mul (Sublight.const_pow h (max 1 (‖M‖ + ‖v‖)))).mono (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_aff_le_of_sum _ (le_max_left ..) fun x ↦
      (add_le_add (M.row_le_opNorm x) (norm_le_pi_norm v x)).trans (le_max_right ..))

theorem shift (h : LightMask k) (v : 𝔸 → S) :
    Sublight (fun p ↦ ‖(k p).shift v‖) := by
  classical
  simp only [shift_eq]
  exact h.aff 1 v

end

theorem degree_aff (h : LightMask k) (M : Matrix 𝔸 𝔸 (Poly L)) (v : 𝔸 → Poly L) :
    ∀ᶠ p in fast L, ∀ i j, ((k p).aff M v i j).totalDegree ≤ p.N := by
  obtain ⟨d, hd⟩ := Finite.exists_le fun i : 𝔸 × 𝔸 ↦ (M i.1 i.2).totalDegree
  obtain ⟨e, he⟩ := Finite.exists_le fun i ↦ (v i).totalDegree
  filter_upwards [h.bound (max d e)] with p hp i j
  exact (degree_aff_le _ (fun x y ↦ le_max_of_le_left (hd (x, y)))
    (fun x ↦ le_max_of_le_right (he x)) i j).trans hp

theorem gaugeBound [DecidableEq Y] {M N : Matrix 𝔸 𝔸 (Poly L)} {v w : 𝔸 → Poly L}
    (h : LightMask k) (hM : Upper M) (hN : Upper N) (hMN : M * N = 1) (hv : M *ᵥ w + v = 0) :
    ∀ᶠ p in fast L, GaugeBound p (k p) (Gauge.ofAffine hM hN hMN hv) := by
  filter_upwards [(h.aff M v).bound_one, (h.aff N w).bound_one,
    h.degree_aff M v, h.degree_aff N w] with p h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

end LightMask

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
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

theorem translateMat_eq_pascal (x : R) {m n : ℕ} (k : Fin m) (i : Fin n) :
    translateMat m n x k i = pascal x k.val i.val :=
  translateMat_apply ..

theorem coeff_taylor_pow (x : R) (k i : ℕ) :
    (taylor x (X ^ i)).coeff k = pascal x k i :=
  translateMat_eq_pascal x (Fin.last k) (Fin.last i)

theorem pascal_zero (k i : ℕ) :
    pascal (0 : R) k i = if k = i then 1 else 0 := by
  rw [← coeff_taylor_pow, taylor_zero, coeff_X_pow]

theorem pascal_add (x y : R) (k : ℕ) (i : Fin n) :
    pascal (x+y) k i.val = ∑ j : Fin n, pascal x k j.val * pascal y j.val i.val := by
  have h := congrArg (fun A : Matrix (Fin (k+1)) (Fin n) R => A (Fin.last k) i)
    (translateMat_mul le_rfl x y)
  simp only [Matrix.mul_apply, translateMat_eq_pascal] at h
  exact h.symm

end

/-! ## Short packets -/

/-! ## Rectangular jets -/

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

theorem read_eq (f : U → V) : read R f = (1 : Matrix V V R).submatrix f id := by
  unfold read; congr!

theorem send_apply (f : U → V) (y x) : send R f y x = if y = f x then 1 else 0 := by
  rw [send_eq]; exact Matrix.one_apply

theorem read_apply (f : U → V) (x y) : read R f x y = if f x = y then 1 else 0 := by
  rw [read_eq]; exact Matrix.one_apply

end

section
variable [Semiring R]

variable [Fintype V]

theorem mul_send (A : Matrix S V R) (f : U → V) :
    A * send R f = A.submatrix id f := by
  classical
  exact Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply, send_apply]

theorem read_send [DecidableEq U] {f : U → V} (hf : Function.Injective f) :
    read R f * send R f = 1 := by
  classical
  rw [mul_send]
  exact Matrix.ext fun _ _ ↦ by simp [read_apply, Matrix.one_apply, hf.eq_iff]

end

variable (R) [Fintype U] [Fintype V] [SeminormedRing R] [NormOneClass R]

theorem norm_send {f : U → V} (hf : Function.Injective f) : ‖send R f‖ ≤ 1 := by
  classical
  rw [send_eq]
  exact (Matrix.opNorm_submatrix_le _ _ hf).trans Matrix.opNorm_one_le

theorem norm_read (f : U → V) : ‖read R f‖ ≤ 1 := by
  classical
  rw [read_eq]
  exact (Matrix.opNorm_submatrix_le _ _ Function.injective_id).trans Matrix.opNorm_one_le

end

/-! ## Encoder and decoder -/

variable (n : ℕ)

theorem decoder_apply (h : U → ℂ) (ξ : ℂ) (i : Fin n) (x) :
    decoder n h ξ i x = (ξ * h x) ^ i.val := by
  rw [decoder, dil, Matrix.diagonal_mul, Matrix.transpose_apply, vander_apply, mul_pow]

theorem norm_dil {ξ : ℂ} (hξ : ‖ξ‖ = 1) : ‖dil n ξ‖ ≤ 1 := by
  rw [dil, Matrix.linfty_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by simp [hξ]

theorem norm_decoder [Fintype U] (h : U → ℂ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ‖decoder n h ξ‖ ≤ ‖(vander n h)ᵀ‖ :=
  (Matrix.linfty_opNorm_mul ..).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_dil n hξ))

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

theorem norm_encoder (h : S → ℂ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ‖encoder n h ξ‖ ≤ ‖(lagrange n h)ᵀ‖ :=
  (Matrix.linfty_opNorm_mul ..).trans (mul_le_of_le_one_right (norm_nonneg _)
    (norm_dil n (by simp [hξ])))

theorem norm_deploy [Fintype U] {start : S → U} (hs : Function.Injective start)
    (h : U → ℂ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ‖deploy n start h ξ‖ ≤ ‖(lagrange n (h ∘ start))ᵀ‖ :=
  (Matrix.linfty_opNorm_mul ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_send ℂ hs)).trans (norm_encoder n _ hξ))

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

/-- Encoder/decoder identity when `A` moves start basis columns to the
destination basis. It suffices to check that its restriction
`A * send ℂ start` is the function matrix of `dest`. -/
theorem via_move [Fintype U] [Fintype V] (hn : n ≤ Fintype.card S)
    {start : S → U} {h : U → ℂ} (hh : Function.Injective (h ∘ start))
    {A : Matrix V U ℂ} {dest : S → V} (hA : A * send ℂ start = send ℂ dest)
    {h' : V → ℂ} {g : ℂ} (hg : ∀ x, h' (dest x) = h (start x) + g)
    (hξ : ξ ≠ 0) :
    decoder n h' ξ * A * deploy n start h ξ = (translateMat n n (ξ * g))ᵀ := by
  rw [deploy, ← Matrix.mul_assoc, Matrix.mul_assoc _ A, hA]
  exact via_send hn hh hg hξ

end OAI.NumberTheory.Transcendence.CurvePeriods.Moment
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Amp
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Amplification deck

Amplify fault suppression at high (paper 6 §i17). We use many
tracks (through-wires), but we share the same head (payload and
buffer) for all of them. A summand of the bridge protocol has one
active track; its exchange uses *only* the head and this track, besides
the clocks. Its postprocessing can use all the tracks.

Here we work without the clocks.

* Moment code on all tracks at once.
* Operators on the deck = head × all tracks.
* Given a faulty swap matrix and a desired deck operator, express
  this operator, up to a remainder of high order in the faults, by a
  sum, over active tracks, of
  (swap) × (postprocessing) × (faulty swap).
  If the desired operator acts by specified moves on the tracks,
  the postprocessing obeys those moves on the **position** for the
  active track (so here it is the payload that moves).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Moment
open scoped Matrix Matrix.Norms.Operator Kronecker

/-! ## The through-wires -/

variable {L : ℕ}

namespace Tiles
variable (t : Tiles)

theorem scored_start : t.Scored t.start :=
  ⟨0, by simp⟩

theorem route_motion (u : t.Start → t.P) (j : Rep L) :
    Routed (fun v' v ↦ t.Ride u (v' j).swap (v j).swap) (t.motion L u) := by
  intro v' v h
  rw [motion, Matrix.mul_apply] at h
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [send_apply, read_apply] at hx
  split_ifs at hx <;> simp at hx
  subst v' v
  exact ⟨(x j).2, (x j).1, rfl, rfl⟩

section
variable {t} {u : t.Start → t.P}

theorem Scored.injective (h : t.Scored u) : Function.Injective u := by
  obtain ⟨c, hc⟩ := h
  exact fun a b hab ↦ t.inj
    (add_right_cancel ((hc a).symm.trans ((congrArg _ hab).trans (hc b))))

theorem Scored.dest (h : t.Scored u) : Function.Injective (t.dest (L := L) u) := by
  intro x y hxy
  funext j
  have h1 := congrArg Prod.fst (congrFun hxy j)
  have h2 := congrArg Prod.snd (congrFun hxy j)
  exact Prod.ext h1 (h.injective h2)

theorem Scored.norm_motion (h : t.Scored u) : ‖t.motion L u‖ ≤ 1 :=
  (Matrix.linfty_opNorm_mul ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_send ℂ h.dest)).trans (norm_read ..))

end

theorem code_light (L : ℕ) :
    ∀ᶠ p in fast L, ∀ ξ : ℂ, ‖ξ‖ = 1 →
      ‖t.sendCode L ξ‖ ≤ Real.exp p.light ∧ ‖t.readCode L ξ‖ ≤ Real.exp p.light := by
  refine Filter.Eventually.mp (Filter.Eventually.and (Sublight.const _).bound_one
    (Sublight.const _).bound_one) (Filter.Eventually.of_forall fun p h ξ hξ ↦
      ⟨(norm_deploy _ t.scored_start.dest _ hξ).trans h.1, (norm_decoder _ _ hξ).trans h.2⟩)

theorem Scored.code {t : Tiles} {u : t.Start → t.P} (h : t.Scored u) (L : ℕ)
    {ξ : ℂ} (hξ : ξ ≠ 0) :
    t.readCode L ξ * t.motion L u * t.sendCode L ξ =
      (translateMat _ _ (ξ * t.stepCode L u))ᵀ := by
  classical
  apply via_move le_rfl (t.meter L).inj (dest := t.dest u) _ _ hξ
  · rw [motion, Matrix.mul_assoc, read_send t.scored_start.dest, Matrix.mul_one]
  · obtain ⟨c, hc⟩ := (t.meter L).ride h
    have : t.stepCode L u = c := sub_eq_iff_eq_add'.mpr (hc _)
    rw [this]; exact hc

/-! ## The active track -/

variable (p : Pace L) (j : Rep L)

variable {p}

section
variable {R S : Type} [CommSemiring R]

theorem put_apply (X : Matrix (t.Slot p) (t.Slot p) R) (x y) :
    t.put j X x y =
      if (t.layer p j x).2 = (t.layer p j y).2 then X (t.layer p j x).1 (t.layer p j y).1 else 0 := by
  simp [put, Matrix.one_apply]

theorem put_map [CommSemiring S] (X : Matrix (t.Slot p) (t.Slot p) R) (f : R →+* S) :
    (t.put j X).map f = t.put j (X.map f) :=
  Matrix.ext fun x y ↦ by simp [put_apply, apply_ite f]

theorem spin_map [CommSemiring S] (f : R →+* S) :
    (t.spin p j R).map f = t.spin p j S := by
  have h : (t.swapMat p R).map f = t.swapMat p S :=
    Matrix.ext fun x y ↦ by simp [swapMat_apply, apply_ite f]
  rw [spin, put_map, h, spin]

theorem spin_spin : t.spin p j R * t.spin p j R = 1 := by
  have h : t.swapMat p R * t.swapMat p R = 1 := by
    refine Matrix.ext fun x y ↦ ?_
    have he : t.swap p (t.swap p y) = y := rfl
    simp [Matrix.mul_apply, swapMat_apply, Matrix.one_apply, he]
  rw [spin, put, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, h, Matrix.one_mul,
      Matrix.one_kronecker_one]
  exact Matrix.submatrix_one _ (t.layer p j).injective

theorem still (X : Matrix (t.Slot p) (t.Slot p) R) {i : Rep L} (h : i ≠ j) :
    Routed (fun x y ↦ t.cargo i x = t.cargo i y) (t.put j X) := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (n := spare L) h
  intro x y hxy
  rw [put_apply] at hxy
  split at hxy
  · rename_i he
    exact congrArg Prod.swap (congrFun he k)
  contradiction

theorem turns :
    Routed (fun x y ↦ t.whereAt j x = t.cargo j y ∧ t.cargo j x = t.whereAt j y)
      (t.spin p j R) := by
  intro x y hxy
  rw [spin, put_apply, swapMat_apply] at hxy
  split_ifs at hxy <;> try contradiction
  rename_i he
  exact ⟨congrArg t.pos he, congrArg (fun z ↦ z.2.swap) he⟩

end

section
variable {R : Type} [SeminormedCommRing R] [NormOneClass R]

theorem norm_put (X : Matrix (t.Slot p) (t.Slot p) R) :
    ‖t.put j X‖ ≤ ‖X‖ := by
  rw [put, Matrix.opNorm_submatrix_equiv]
  exact (Matrix.opNorm_kronecker_le ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) Matrix.opNorm_one_le)

theorem norm_spin : ‖t.spin p j R‖ ≤ 1 :=
  (t.norm_put ..).trans
    ((Matrix.opNorm_submatrix_le _ _ (t.swap p).injective).trans Matrix.opNorm_one_le)

end

/-! ## Telescope -/

variable (X : Matrix (t.Slot p) (t.Slot p) ℂ)

theorem loss_still {i : Rep L} (h : i ≠ j) :
    Routed (fun x y ↦ t.cargo i x = t.cargo i y) (t.loss j X) := by
  rw [loss, sub_eq_add_neg, ← neg_one_smul ℂ]
  exact Routed.add (Routed.one fun _ ↦ rfl)
    (((t.still j _ h).mul (t.still j _ h) (fun _ _ _ ↦ Eq.trans)).smul _)

theorem norm_loss :
    ‖t.loss j X‖ ≤ ‖X - t.swapMat p ℂ‖ := by
  have h : t.spin p j ℂ - t.put j X = t.put j (t.swapMat p ℂ - X) := by
    refine Matrix.ext fun x y ↦ ?_
    rw [Matrix.sub_apply, spin, put_apply, put_apply, put_apply]
    split <;> simp
  rw [loss, ← t.spin_spin (p := p) j, ← Matrix.mul_sub, h]
  exact (Matrix.linfty_opNorm_mul ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (t.norm_spin j)).trans
      ((t.norm_put ..).trans_eq (norm_sub_rev ..)))

variable (Q : Matrix (t.Deck p) (t.Deck p) ℂ)

theorem remnant_zero : t.remnant X Q 0 = Q := Fin.induction_zero ..

theorem remnant_succ :
    t.remnant X Q j.succ = t.remnant X Q j.castSucc * t.loss j X :=
  Fin.induction_succ ..

theorem earned_eq :
    t.earned j X Q = t.remnant X Q j.castSucc - t.remnant X Q j.succ := by
  rw [remnant_succ, loss, Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel,
    earned, post]
  simp only [← Matrix.mul_assoc, spin_spin, Matrix.one_mul]

theorem telescope :
    ∑ j, t.earned j X Q = Q - t.remnant X Q (Fin.last _) := by
  have e := (Fin.sum_univ_castSucc (t.remnant X Q)).symm.trans (Fin.sum_univ_succ _)
  rw [remnant_zero] at e
  simp only [earned_eq, Finset.sum_sub_distrib]
  rw [sub_eq_sub_iff_add_eq_add]
  exact e

/-- Routed postprocessing. -/
theorem post_route (r : t.Pos → t.Pos → Prop)
    (h : Routed (fun x y ↦ r (t.cargo j x) (t.cargo j y)) Q) :
    Routed (fun x y ↦ r (t.whereAt j x) (t.whereAt j y)) (t.post j X Q) := by
  have hr (k) (hk : k ≤ j.castSucc) :
      Routed (fun x y ↦ r (t.cargo j x) (t.cargo j y)) (t.remnant X Q k) := by
    induction k using Fin.induction with
    | zero => rw [remnant_zero]; exact h
    | succ i ih =>
      have hij : i < j := hk
      rw [remnant_succ]
      exact (ih hij.le).mul (t.loss_still _ X hij.ne') (fun _ _ _ h₁ h₂ ↦ h₂ ▸ h₁)
  have hl : Routed (fun x y ↦ r (t.whereAt j x) (t.cargo j y))
      (t.spin p j ℂ * t.remnant X Q j.castSucc) :=
    (t.turns j).mul (hr _ le_rfl) (fun _ _ _ h₁ h₂ ↦ h₁.1 ▸ h₂)
  exact hl.mul (t.turns j) (fun _ _ _ h₁ h₂ ↦ h₂.2 ▸ h₁)

section
variable {X Q}

theorem norm_remnant {ε : ℝ} (hX : ‖X - t.swapMat p ℂ‖ ≤ ε) (hQ : ‖Q‖ ≤ 1)
    (k : Fin (copies L + 1)) :
    ‖t.remnant X Q k‖ ≤ ε ^ k.val := by
  induction k using Fin.induction with
  | zero => rw [remnant_zero, Fin.val_zero, pow_zero]; exact hQ
  | succ i ih =>
    rw [remnant_succ, Fin.val_succ, pow_succ]
    exact (Matrix.linfty_opNorm_mul ..).trans
      (mul_le_mul ih ((t.norm_loss ..).trans hX) (norm_nonneg _) ((norm_nonneg _).trans ih))

theorem norm_post (hX : ‖X - t.swapMat p ℂ‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) :
    ‖t.post j X Q‖ ≤ 1 :=
  (Matrix.linfty_opNorm_mul ..).trans ((mul_le_of_le_one_left (norm_nonneg _) ((Matrix.linfty_opNorm_mul ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (t.norm_spin j)).trans ((t.norm_remnant hX hQ _).trans_eq (one_pow _))))).trans (t.norm_spin j))

end

/-! ## Targeting a matrix unit while moving all tracks -/

variable (u : t.Start → t.P) (f : t.Head p × t.Head p)

theorem norm_unitMat : ‖t.unitMat f‖ ≤ 1 := by
  rw [Matrix.opNorm_le_iff zero_le_one]
  intro i
  by_cases h : f.2 = i
  · simp [unitMat, Matrix.single, h, apply_ite (‖·‖)]
  · simp [unitMat, Matrix.single, h]

variable {u} in
theorem norm_order (h : t.Scored u) : ‖t.order u f‖ ≤ 1 :=
  (Matrix.opNorm_kronecker_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (t.norm_unitMat _)).trans h.norm_motion)

theorem post_ride :
    Routed (fun x y ↦ t.Ride u (t.whereAt j x) (t.whereAt j y))
      (t.post j X (t.order u f)) := by
  apply post_route
  intro x y h
  exact t.route_motion u j (right_ne_zero_of_mul h)

end Tiles
end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Weyl
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.L_central _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.L_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.act_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.drift_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.drift_yStep _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Weyl decomposition on joint clocks

Characterization (over infinite domains) of filtered matrices by ordinary Weyl terms on the
finite masks. A term is a Hasse derivative of multi-order `a`, followed
by multiplication by the monomial of multi-degree `b`.

In this decomposition the coefficient of a term is simply read off
in the symbol's constant row. The flags limit the derivative orders,
and the degree rise condition limits `b-a`; the derivative can be
taken within the input mask. Thus no quotient or boundary corrections
are needed in the calculus.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Clock

open PolyAction MvPolynomial
open scoped Matrix

variable {I C Y : Type} {R S : Type*} {A B : Clock I C Y} {q : I → ℕ}

section
variable [CommSemiring R]

theorem weyl_apply (a : A.Idx) (b : B.Idx) (d : B.Idx) (e : A.Idx)
    [Decidable (e.val + b.val = d.val + a.val)] :
    weyl R a b d e =
      if e.val + b.val = d.val + a.val then (e.val.choose a.val : R) else 0 := by
  simp [weyl]

theorem weyl_map [CommSemiring S] (a : A.Idx) (b : B.Idx) (f : R →+* S) :
    (weyl R a b).map f = weyl S a b := by
  classical
  exact Matrix.ext fun d e ↦ by simp [weyl_apply, apply_ite f]

variable {a : A.Idx} {b : B.Idx}

theorem of_weyl_ne {d : B.Idx} {e : A.Idx} (hne : weyl R a b d e ≠ 0) :
    ∃ m, e.val = a.val + m ∧ d.val = b.val + m := by
  classical
  rw [weyl_apply] at hne
  split at hne
  · rename_i he
    have hle : a.val ≤ e.val := by
      by_contra h
      rw [Finsupp.choose_eq_zero_iff.mpr h, Nat.cast_zero] at hne
      contradiction
    obtain ⟨m, hm⟩ := exists_add_of_le hle
    refine ⟨m, hm, add_right_cancel (b := a.val) ?_⟩
    rw [← he, hm]
    ac_rfl
  · contradiction

theorem weyl_rise (hr : RiseRel b a) : Routed RiseRel (weyl R a b) := by
  intro d e hne
  obtain ⟨m, he, hd⟩ := of_weyl_ne hne
  rw [RiseRel, hd, he, RiseOK.add_iff]
  exact hr

end

/-! ## Polynomial output probes -/

variable [Fintype I] [Fintype C] [Fintype Y]

section
variable [CommSemiring R]

theorem probe_poly (F : Matrix B.Idx A.Idx R) (e : A.Idx) :
    probe X (F.map MvPolynomial.C) e = ∑ d, monomial d.val (F d e) := by
  rw [probe, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [shift_zero_row, monoEval_X, Matrix.map_apply, mul_comm, C_mul_monomial, mul_one]

theorem coeff_probe (F : Matrix B.Idx A.Idx R) (d : B.Idx) (e : A.Idx) :
    coeff d.val (probe X (F.map MvPolynomial.C) e) = F d e := by
  classical
  rw [probe_poly]
  simp [coeff_sum, coeff_monomial, Idx.val_injective.eq_iff]

theorem probe_sum {ι : Type*} (u : Alphabet I C Y → R)
    (s : Finset ι) (F : ι → Matrix B.Idx A.Idx R) (e : A.Idx) :
    probe u (∑ i ∈ s, F i) e = ∑ i ∈ s, probe u (F i) e := by
  simp only [probe, Matrix.mul_sum, Matrix.sum_apply]

theorem probe_smul (u : Alphabet I C Y → R)
    (c : R) (F : Matrix B.Idx A.Idx R) (e : A.Idx) :
    probe u (c • F) e = c * probe u F e := by
  rw [probe, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, probe]

theorem probe_weyl (u : Alphabet I C Y → R) {a : A.Idx} {b : B.Idx}
    (hr : RiseRel b a) (e : A.Idx) :
    probe u (weyl R a b) e = monoEval b.val u * A.shift u a e := by
  classical
  rw [probe, Matrix.mul_apply]
  by_cases hle : a.val ≤ e.val
  · have r : RiseOK B A (b.val + (e.val - a.val)) e.val := by
      simpa only [add_tsub_cancel_of_le hle] using
        (RiseOK.add_iff (f := e.val - a.val)).mpr hr
    let d : B.Idx := ⟨_, r.allows e.mem⟩
    have he : e.val + b.val = d.val + a.val := by
      change _ = b.val + (e.val - a.val) + a.val
      rw [add_assoc, tsub_add_cancel_of_le hle, add_comm]
    rw [Finset.sum_eq_single d]
    · rw [shift_zero_row, weyl_apply, ite_eq_left he, shift_apply,
        show d.val = b.val + (e.val - a.val) from rfl, monoEval_add]
      ac_rfl
    · intro d' _ hne
      have hn : e.val + b.val ≠ d'.val + a.val :=
        fun he' ↦ hne (Idx.val_injective (add_right_cancel (he'.symm.trans he)))
      rw [weyl_apply, ite_eq_right hn, mul_zero]
    · simp
  · rw [shift_eq_zero _ _ hle, mul_zero]
    apply Finset.sum_eq_zero
    intro d _
    rw [weyl_apply, Finsupp.choose_eq_zero_iff.mpr hle, Nat.cast_zero, ite_self, mul_zero]

end

section
variable [CommRing R] {a : A.Idx} {b : B.Idx}

theorem probe_center_weyl (u v : Alphabet I C Y → R)
    (hr : RiseRel b a) (e : A.Idx) :
    probe u (center v (weyl R a b)) e = monoEval b.val (u + v) * A.shift u a e := by
  rw [probe, center, ← Matrix.mul_assoc, ← Matrix.mul_assoc, shift_mul, Matrix.mul_apply]
  calc
    _ = ∑ c, (monoEval b.val (u + v) * A.shift (u + v) a c) * A.shift (-v) c e :=
      Finset.sum_congr rfl fun c _ ↦ congrArg (· * _) (probe_weyl _ hr c)
    _ = _ := by
      simp only [mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply, shift_mul, add_neg_cancel_right]

theorem filtered_weyl (h : WeylOK q a b) : Filtered q (weyl R a b) where
  rise := weyl_rise h.rise
  drop v := by
    intro d e hne
    change center v _ d e ≠ 0 at hne
    rw [← coeff_probe (center _ _) d e, center_map, weyl_map, probe_center_weyl _ _ h.rise] at hne
    by_cases hle : a.val ≤ e.val
    · rw [shift_apply, monoEval_X, ← mul_assoc, ← mem_support_iff] at hne
      obtain ⟨c, -, f, hf, hd⟩ := mem_support_mul hne
      rw [eq_of_mem_support_monomial hf] at hd
      have he := tsub_add_cancel_of_le hle
      generalize e.val - a.val = m at hd he
      intro i z
      rw [← hd, ← he, map_add, map_add]
      have := h.bound i z
      omega
    · rw [shift_eq_zero _ _ hle, mul_zero, coeff_zero_apply] at hne
      contradiction

/-! ## Analysis -/

variable {F : Matrix B.Idx A.Idx R}

theorem probe_symbol (F : Matrix B.Idx A.Idx R) (e : A.Idx) :
    probe X (F.map MvPolynomial.C) e = ∑ a, symbol F 0 a * A.shift X a e := by
  rw [← Matrix.mul_apply, symbol, center_mul_shift, probe]

theorem symbol_zero_row (F : Matrix B.Idx A.Idx R) (a : A.Idx) :
    symbol F 0 a =
    ∑ c : A.Idx, ∑ d : B.Idx, monomial d.val (F d c) * A.shift (-X) c a := by
  rw [symbol, center, Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun c _ ↦ by rw [← Finset.sum_mul, ← probe_poly, probe])

theorem shift_neg_X (A : Clock I C Y) (c a : A.Idx) :
    A.shift (-X) c a =
      monomial (a.val - c.val) (A.shift (fun _ ↦ (-1 : R)) c a) := by
  let v : Alphabet I C Y → R := fun _ ↦ -1
  have he : -X = (MvPolynomial.C ∘ v) * X := funext fun x ↦ by simp [v]
  rw [he, shift_apply, monoEval_mul, monoEval_X, Function.comp_def,
    ← map_monoEval, C_mul_monomial, mul_one,
    ← map_natCast MvPolynomial.C, C_mul_monomial, shift_apply]

theorem symbol_support_rise (h : Routed RiseRel F) {a : A.Idx} {e : Mon I C Y}
    (he : e ∈ (symbol F 0 a).support) : RiseOK B A e a.val := by
  rw [symbol_zero_row] at he
  obtain ⟨c, -, he⟩ := mem_support_sum he
  obtain ⟨d, -, he⟩ := mem_support_sum he
  have hF : F d c ≠ 0 := by
    intro hn
    rw [hn, map_zero, zero_mul] at he
    simp at he
  have hle : c.val ≤ a.val := by
    by_contra hn
    rw [shift_eq_zero _ _ hn, mul_zero] at he
    simp at he
  rw [shift_neg_X, monomial_mul_monomial] at he
  rw [eq_of_mem_support_monomial he]
  simpa only [add_tsub_cancel_of_le hle] using
    (RiseOK.add_iff (f := a.val - c.val)).mpr (h hF)

theorem symbol_weylCoeff (h : Routed RiseRel F) (a : A.Idx) :
    symbol F 0 a = ∑ b : B.Idx, monomial b.val (weylCoeff F a b) :=
  (sum_monomial_coeff_on Idx.val Idx.val_injective _
    (fun _ he ↦ ⟨⟨_, (symbol_support_rise h he).allows a.mem⟩, rfl⟩)).symm

theorem rise_of_weylCoeff (h : Routed RiseRel F) (hne : weylCoeff F a b ≠ 0) :
    RiseRel b a :=
  symbol_support_rise h (mem_support_iff.mpr hne)

theorem Filtered.ok [Infinite R] [IsDomain R] (h : Filtered q F) (hne : weylCoeff F a b ≠ 0) :
    WeylOK q a b where
  rise := rise_of_weylCoeff h.rise hne
  bound i c := by
    have hs : symbol F 0 a ≠ 0 := by
      intro hz
      exact hne (by rw [weylCoeff, hz, coeff_zero_apply])
    simpa using h.drop_symbol hs i c

theorem mapMat_smul {m n : Type*} [CommRing S] (f : R →+* S) (r : R) (M : Matrix m n R) :
    (r • M).map f = f r • M.map f :=
  Matrix.ext fun i j ↦ map_mul f r (M i j)

private theorem probe_term (h : Routed RiseRel F) (a : A.Idx) (b : B.Idx) (e : A.Idx) :
    probe X ((weylCoeff F a b • weyl R a b).map MvPolynomial.C) e =
      monomial b.val (weylCoeff F a b) * A.shift X a e := by
  by_cases hz : weylCoeff F a b = 0
  · rw [hz, zero_smul, Matrix.map_zero _ (map_zero _), probe, Matrix.mul_zero,
      Matrix.zero_apply, map_zero, zero_mul]
  rw [mapMat_smul, probe_smul, weyl_map, probe_weyl _ (rise_of_weylCoeff h hz),
    monoEval_X, ← mul_assoc, C_mul_monomial, mul_one]

/-- Weyl reconstruction. Supporting the coefficients in-mask just
requires degree-rise limits. Drop further limits derivative orders
(`Filtered.ok`). -/
theorem sum_weyl (h : Routed RiseRel F) :
    ∑ a, ∑ b, weylCoeff F a b • weyl R a b = F := by
  apply Matrix.ext
  intro d e
  refine (coeff_probe _ d e).symm.trans (Eq.trans ?_ (coeff_probe F d e))
  simp only [Bridge.mapMat_sum, probe_sum, probe_term h]
  rw [probe_symbol]
  simp only [symbol_weylCoeff h, Finset.sum_mul]

/-! ## A retraction onto the filtered matrices -/

theorem filtered_project (q : I → ℕ) (F : Matrix B.Idx A.Idx R) : Filtered q (project q F) := by
  unfold project
  refine .sum fun a _ ↦ .sum fun b _ ↦ ?_
  split
  · rename_i h
    exact (filtered_weyl h).smul _
  · exact .zero

theorem Filtered.project_eq [Infinite R] [IsDomain R] (h : Filtered q F) :
    project q F = F := by
  refine Eq.trans ?_ (sum_weyl h.rise)
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split
  · rfl
  · rename_i hn
    rw [not_ne_iff.mp (mt h.ok hn), zero_smul]

theorem symbol_map [CommRing S] (F : Matrix B.Idx A.Idx R) (f : R →+* S) :
    symbol (F.map f) = (symbol F).map (map f) := by
  rw [symbol, symbol, center_map, show map f ∘ X = (X : Alphabet I C Y → _) from
    funext fun _ ↦ map_X _ _]
  exact congrArg (center X) (Matrix.ext fun i j ↦ (map_C f (F i j)).symm)

theorem weylCoeff_map [CommRing S] (F : Matrix B.Idx A.Idx R)
    (f : R →+* S) (a : A.Idx) (b : B.Idx) :
    weylCoeff (F.map f) a b = f (weylCoeff F a b) := by
  rw [weylCoeff, symbol_map, Matrix.map_apply, coeff_map_apply, weylCoeff]

theorem project_map [CommRing S] (q : I → ℕ) (F : Matrix B.Idx A.Idx R) (f : R →+* S) :
    project q (F.map f) = (project q F).map f := by
  simp only [project, weylCoeff_map, Bridge.mapMat_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split
  · rw [mapMat_smul, weyl_map]
  · rw [Matrix.map_zero _ (map_zero _)]

theorem symbol_sub (F G : Matrix B.Idx A.Idx R) :
    symbol (F - G) = symbol F - symbol G := by
  simp only [symbol, center, Matrix.map_sub _ (map_sub _), Matrix.mul_sub, Matrix.sub_mul]

theorem weylCoeff_sub (F G : Matrix B.Idx A.Idx R) (a : A.Idx) (b : B.Idx) :
    weylCoeff (F - G) a b = weylCoeff F a b - weylCoeff G a b := by
  simp only [weylCoeff, symbol_sub, Matrix.sub_apply, coeff_sub]

theorem project_sub (q : I → ℕ) (F G : Matrix B.Idx A.Idx R) :
    project q (F - G) = project q F - project q G := by
  simp only [project, weylCoeff_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split
  · rw [sub_smul]
  · rw [sub_zero]

end

/-! ## Norms -/

open scoped Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxSynthPendingDepth 4

theorem overhead_nonneg (A : Clock I C Y) : 0 ≤ A.overhead := by
  unfold overhead
  positivity

variable [SeminormedCommRing R] [NormOneClass R]

theorem norm_shift_le_overhead (A : Clock I C Y)
    {u : Alphabet I C Y → R} (hu : ∀ x, ‖u x‖ ≤ 1) :
    ‖A.shift u‖ ≤ A.overhead := by
  rw [overhead, ← one_add_one_eq_two]
  exact norm_shift_le _ zero_le_one hu

theorem norm_weyl (a : A.Idx) (b : B.Idx) : ‖weyl R a b‖ ≤ A.overhead := by
  classical
  refine Matrix.opNorm_le_card (by positivity) fun d e ↦ ?_
  rw [weyl_apply]
  split
  · rw [← nsmul_one]
    refine norm_nsmul_le.trans ?_
    rw [norm_one, mul_one]
    exact_mod_cast (Finsupp.choose_le_two_pow ..).trans
      (Nat.pow_le_pow_right (by decide) e.degree_le)
  · rw [norm_zero]; positivity

theorem norm_symbol (F : Matrix B.Idx A.Idx R) :
    ‖symbol F‖ ≤ B.overhead * ‖F‖ * A.overhead := by
  have h : ‖F.map (MvPolynomial.C (σ := Alphabet I C Y))‖ ≤ ‖F‖ :=
    Matrix.opNorm_map_le _ _ fun _ ↦ by simp
  exact (Matrix.linfty_opNorm_mul ..).trans
    (mul_le_mul
      ((Matrix.linfty_opNorm_mul ..).trans
        (mul_le_mul (norm_shift_le_overhead _ (by simp)) h
          (norm_nonneg _) (overhead_nonneg _)))
      (norm_shift_le_overhead _ (by simp)) (norm_nonneg _)
      (mul_nonneg (overhead_nonneg _) (norm_nonneg _)))

theorem norm_weylCoeff (F : Matrix B.Idx A.Idx R) (a : A.Idx) (b : B.Idx) :
    ‖weylCoeff F a b‖ ≤ B.overhead * ‖F‖ * A.overhead :=
  (norm_coeff_le ..).trans (((symbol F).entry_le_opNorm ..).trans (norm_symbol F))

theorem norm_project (q : I → ℕ) (F : Matrix B.Idx A.Idx R) :
    ‖project q F‖ ≤ projectCost A B * ‖F‖ := by
  rw [projectCost, mul_assoc, mul_assoc (Fintype.card B.Idx : ℝ),
    show B.overhead * A.overhead * A.overhead * ‖F‖ =
      B.overhead * ‖F‖ * A.overhead * A.overhead by ac_rfl]
  refine (norm_sum_le ..).trans ?_
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro a _
  refine (norm_sum_le ..).trans ?_
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro b _
  split
  · exact (norm_smul_le ..).trans (mul_le_mul (norm_weylCoeff F a b)
      (norm_weyl a b) (norm_nonneg _) (by unfold overhead; positivity))
  · rw [norm_zero]; unfold overhead; positivity

/-! ## Comparison with seed operators -/

open Seed

theorem shift_prod {P : Type} [CommSemiring P] (u : Alphabet I C Y → P)
    (d e : A.Idx) :
    A.shift u d e = ∏ x, pascal (u x) (d.val x) (e.val x) := by
  classical
  rw [shift_eq, aff_apply, coeff_monoEval_affine_shift_prod]
  rfl

/-- Weyl term after translation: exact product formula with no truncation. -/
theorem weyl_shift_apply {P : Type} [CommSemiring P] (a : A.Idx) (b : B.Idx)
    (u : Alphabet I C Y → P) (d : B.Idx) (e : A.Idx) :
    (weyl P a b * A.shift u) d e =
      ∏ x, op (u x) (a.val x) (b.val x) (d.val x) (e.val x) := by
  classical
  rw [Matrix.mul_apply]
  by_cases hle : b.val ≤ d.val
  · let m := d.val - b.val + a.val
    have hm : m + b.val = d.val + a.val := by
      rw [show m = d.val - b.val + a.val from rfl, add_right_comm, tsub_add_cancel_of_le hle]
    have hw (f : A.Idx) : weyl P a b d f =
        if f.val = m then (f.val.choose a.val : P) else 0 := by
      simp only [weyl_apply, ← hm, add_left_inj]
    have hop (x) : op (u x) (a.val x) (b.val x) (d.val x) (e.val x) =
        ((m x).choose (a.val x) : P) * pascal (u x) (m x) (e.val x) := by
      rw [op, ite_eq_left (hle x)]
      simp [m]
    simp only [hop]
    by_cases hin : A.Allows m
    · rw [Finset.sum_eq_single (⟨m, hin⟩ : A.Idx)]
      · rw [hw, ite_eq_left rfl, shift_prod, Finsupp.choose_fintype, Nat.cast_prod,
          Finset.prod_mul_distrib]
      · intro f _ hf
        rw [hw, ite_eq_right (fun he ↦ hf (Idx.val_injective he)), zero_mul]
      · simp
    · rw [Finset.sum_eq_zero]
      · obtain ⟨x, hx⟩ := not_forall.mp (mt e.mem.mono hin)
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
        rw [pascal, Nat.choose_eq_zero_of_lt (lt_of_not_ge hx), Nat.cast_zero, zero_mul, mul_zero]
      intro f _
      have hne : f.val ≠ m := fun he ↦ hin (he ▸ f.mem)
      rw [hw, ite_eq_right hne, zero_mul]
  · rw [Finset.sum_eq_zero]
    · obtain ⟨x, hx⟩ := not_forall.mp hle
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ x) ?_
      rw [op, ite_eq_right hx]
    intro f _
    rw [show weyl P a b d f = 0 from by
      by_contra hn
      obtain ⟨m, -, he⟩ := of_weyl_ne hn
      exact hle (he ▸ le_self_add), zero_mul]

end OAI.NumberTheory.Transcendence.CurvePeriods.Clock
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Core_Pump
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

lemma sum_eq_block_add_off {A : Type*} [AddCommMonoid A] [Fintype ℓ] [DecidableEq ℓ]
    (e : ι ↪ ℓ) (f : ℓ → A) :
    ∑ l, f l = ∑ j, f (e j) + ∑ l ∈ (Finset.univ.map e)ᶜ, f l := by
  rw [← Finset.sum_add_sum_compl (Finset.univ.map e), Finset.sum_map]

variable {e : ι ↪ ℓ} {d d' : ℓ × σ →₀ ℕ}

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

end Pump

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Joint
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.score_nonempty _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.L_central _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.L_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.act_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.drift_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.drift_yStep _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joint clocks on the bend

On the high side of the bridge we must implement a given choice
of scalar and slow-clock operator. We pack both into a joint clock,
forming the desired operator by a Weyl term after translation.

At low, resulting joint operators between particular gauge frames
must be realizable using a resource: the **next** scalar seed,
and some slow-clock space (only slightly larger than the original).
The linear condition `Covered` will let us check such realizability.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Clock Filter MvPolynomial

/-! ## Packing clocks -/

variable {L : ℕ}

variable {p : Pace L} {Y : Type}

section
variable [Fintype Y]

theorem card_K₀ (p : Pace L) (Y : Type) [Fintype Y] :
    Fintype.card (K₀ p Y) ≤ Fintype.card (S₀ p × Env p Y) := by
  apply Fintype.card_le_of_injective (fun k ↦ (s₀ k, y₀ k))
  intro k k' h
  apply Idx.ext
  apply Finsupp.ext
  rintro ⟨c | y, i⟩
  · exact congrArg (fun z ↦ (z.1 c i).val) h
  · exact congrArg (fun z ↦ (z.2 i).val y) h

theorem card_K₁ (p : Pace L) (Y : Type) [Fintype Y] :
    Fintype.card (K₁ p Y) ≤ Fintype.card (S₁ p × Env p Y) := by
  apply Fintype.card_le_of_injective (fun k ↦ (s₁ k, y₁ k))
  intro k k' h
  apply Idx.ext
  apply Finsupp.ext
  rintro ⟨c | y, i⟩
  · exact congrArg (fun z ↦ (z.1 c i).val) h
  · exact congrArg (fun z ↦ (z.2 i).val y) h

end

/-! ## Splitting the translations -/

variable {n : Type} {s : ℕ}

variable [Fintype n]

section
variable (e : n ↪ Lane L)

theorem map_slip {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (ω : Offsets L s) :
    MvPolynomial.map f ∘ slip (Y := Y) e ω = slip e ω := by
  funext x; rcases x with ⟨c|y,i⟩ <;> simp [slip]

variable (T : Matrix n n ℂ)

theorem jog_inl (ω : Offsets L s) (c i) :
    jog (Y := Y) e T ω (.inl c, i) = step (pump e (fun _ ↦ T) ∘ X) (ω c) i := by
  rw [jog, Pi.add_apply, add_comm, slip, vector, step, sum_eq_block_add_off e]
  simp only [Function.comp_apply, pump_X]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => rfl) ?_
  apply Finset.sum_congr rfl
  intro l hl
  rw [pump_X_off _ _ (by simpa [Set.mem_range] using hl)]

theorem jog_inr (ω : Offsets L s) (y : Y) (i) :
    jog e T ω (.inr y, i) = 0 := zero_add _

theorem replace_jump (ω : Offsets L s) (z : Jump L (s+1) n) :
    ∃ ω' : Offsets L (s+1), slip e ω + vector (Y := Y) e T z = jog e T ω' := by
  let off : Offsets L (s+1) := fun c l ↦ ⟨(ω c l).val, by
    have h : (K L s : ℤ) ≤ K L (s+1) := by exact_mod_cast K_mono L (Nat.le_succ s)
    exact ⟨(neg_le_neg h).trans (ω c l).property.1, (ω c l).property.2.trans h⟩⟩
  let ω' : Offsets L (s+1) := fun c ↦ Function.extend e (z c) (off c)
  have hj : jump e ω' = z := by funext c j; exact e.injective.extend_apply ..
  refine ⟨ω', ?_⟩
  rw [jog, hj, add_left_inj]
  funext x
  rcases x with ⟨c|y,i⟩
  · rw [slip, slip]
    apply Finset.sum_congr rfl
    intro l hl
    have he : ω' c l = off c l := Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hl)
    rw [he]
  · rfl

end

/-! ## Bend orders -/

theorem eventually_room :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, ∀ s < depth L, Room p s := by
  have hcost : Tendsto (fun L ↦ (lam L)^3 * (m L : ℝ)^100 + (lam L)^2)
      atTop (nhds 0) := by
    simp only [pow_succ _ 2, mul_assoc (lam _ ^ 2)]
    simpa using (((tendsto_lam.pow 2).mul (lam_small 100)).add (tendsto_lam.pow 2))
  filter_upwards [eventually_growth, tendsto_lam.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hcost.eventually (ge_mem_nhds zero_lt_one)] with L hg hl hc
  filter_upwards [hg, rounded L] with p hg hr s hs
  have hd (t) (ht : t ≤ depth L) (i) : growth p t i < p.D i := by
    refine (hg t ht i).trans_lt ?_
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_mul, hr.extra_eq, ← mul_assoc, Nat.cast_ofNat]
    exact mul_lt_of_lt_one_left (by exact_mod_cast p.D_pos i) (by linarith)
  have hn (i) : growth p s i + slowGrowth p i + added p i ≤ growth p (s+1) i := by
    have ha : (added p i : ℝ) ≤ lam L ^ 4 * p.D i :=
      Nat.floor_le (by positivity)
    rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Nat.cast_add,
      hr.growth_eq, hr.growth_eq, hr.slowGrowth_eq, slowLen]
    push_cast
    linarith only [ha, mul_le_mul_of_nonneg_right hc
      (by positivity : 0 ≤ lam L ^ 2 * p.D i)]
  refine ⟨hd s hs.le, fun i ↦ ?_, hn⟩
  exact le_trans (le_trans (Nat.le_add_left ..) (Nat.le_add_right ..))
    ((hn i).trans (hd (s+1) hs i).le)

variable [Fintype Y]

namespace Room

variable (h : Room p s) (o : Key p s) (d : SlowOps p Y)

theorem ok : WeylOK (fee p s) (h.diff o d) (h.mon o d) where
  bound i c := by
    rw [flag_eq_sum, fee]
    exact Nat.add_le_add ((o c).2 i).deriv_le (d i).1.bound
  rise := by
    rintro i (_|c)
    · simp only [grade_none, diff, mon, pack₀, pack₁, pack_total, cap, aMask, cMask]
      have hs : ∑ c, ((o c).2 i).mul ≤ (∑ c, ((o c).2 i).deriv) + m L * p.D i := by
        have he c := ((o c).2 i).mul_le.trans (Nat.add_le_add_left (extra_le ..) _)
        simpa [Cells, Finset.sum_add_distrib] using Finset.sum_le_sum
          (fun c (_ : c ∈ Finset.univ) ↦ he c)
      have hy : ∑ y, (d i).2.val y ≤ m L * p.D i :=
        (d i).2.bound.trans ((h.slow i).trans (Nat.le_mul_of_pos_left _ (m_pos L)))
      rw [mul_assoc 3]
      omega
    · change ((o c).2 i).mul + (p.D i - 1) ≤
        ((o c).2 i).deriv + (p.D i + extra p i - 1)
      have := ((o c).2 i).mul_le
      have := p.D_pos i
      omega

theorem filtered : Filtered (fee p s) (h.knee o d) :=
  filtered_weyl (h.ok o d)

end Room

variable (e : n ↪ Lane L) (T : Matrix n n ℂ)

theorem raw_apply (i) :
    raw p s e T i = scalarAt p s (pump e (fun _ ↦ T) ∘ X) i :=
  map_scalarAt (pump e (fun _ ↦ T)).toRingHom p s X i

namespace Room

theorem high (h : Room p s) (o : Key p s) (d : SlowOps p Y) (a c y z) :
    h.swing e T o d (pack₁ c z) (pack₀ a y) = raw p s e T ((), a, o, c) * Seed.slow d z y := by
  rw [swing, knee, weyl_shift_apply, Fintype.prod_prod_type, Fintype.prod_sum_type, raw_apply]
  simp only [jog_inl, jog_inr]
  exact congrArg (_ * ·) Finset.prod_comm

end Room

/-! ## Recovering with the next scalar register -/

namespace Covered

variable {e T} {F G : Matrix (K₁ p Y) (K₀ p Y) (Poly L)}

theorem zero : Covered e T s (0 : Matrix (K₁ p Y) (K₀ p Y) (Poly L)) :=
  ⟨fun _ _ _ ↦ 0, by simp⟩

theorem add (h : Covered e T s F) (h' : Covered e T s G) : Covered e T s (F + G) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  exact ⟨u + v, by simp [hu, hv, add_mul, Finset.sum_add_distrib]⟩

theorem sum {ι : Type*} {w : Finset ι} {f : ι → Matrix (K₁ p Y) (K₀ p Y) (Poly L)}
    (h : ∀ i ∈ w, Covered e T s (f i)) : Covered e T s (∑ i ∈ w, f i) :=
  Finset.sum_induction _ (Covered e T s) (fun _ _ ↦ add) zero h

theorem smul (h : Covered e T s F) (c : Poly L) : Covered e T s (c • F) := by
  obtain ⟨u, hu⟩ := h
  exact ⟨c • u, by simp [hu, Finset.mul_sum, mul_assoc]⟩

variable (e T)

theorem single (o : Key p s) (d : Env p Y → Env p Y → Poly L)
    (h : ∀ k' k, F k' k = raw p s e T ((), s₀ k, o, s₁ k') * d (y₁ k') (y₀ k)) :
    Covered e T s F := by
  classical
  refine ⟨fun y z j ↦ if j = o then d y z else 0, fun k' k ↦ ?_⟩
  rw [h, mul_comm]
  simp [ite_mul]

theorem term {a : K₀ p Y} {b : K₁ p Y} (h : WeylOK (growth p s) a b) (ω : Offsets L s) :
    Covered e T s (weyl _ a b * (aMask p Y).shift (jog e T ω)) := by
  let ord (c i) : Orders (growth p s i) (extra p i) :=
    { deriv := a.val (.inl c, i)
      mul := b.val (.inl c, i)
      deriv_le := by
        apply le_trans _ (h.bound i c)
        rw [flag_eq_sum]
        exact Nat.le_add_right ..
      mul_le := by
        have hr : b.val (.inl c, i) + (p.D i - 1) ≤
            a.val (.inl c, i) + (p.D i + extra p i - 1) := h.rise i (some c)
        omega }
  apply single _ _ (fun c ↦ (ω c, ord c)) (fun y z ↦ ∏ j, ∏ i,
    op 0 (a.val (.inr j, i)) (b.val (.inr j, i)) ((y i).val j) ((z i).val j))
  intro k' k
  rw [weyl_shift_apply, Fintype.prod_prod_type, Fintype.prod_sum_type, raw_apply]
  simp only [jog_inl, jog_inr]
  rfl

theorem of_filtered (h : Filtered (growth p s) F) (ω : Offsets L s) :
    Covered e T s (F * (aMask p Y).shift (jog e T ω)) := by
  rw [← sum_weyl h.rise]
  simp only [Matrix.sum_mul, Matrix.smul_mul]
  refine sum fun a _ ↦ sum fun b _ ↦ ?_
  by_cases hz : weylCoeff F a b = 0
  · rw [hz, zero_smul]; exact zero
  · exact (term _ _ (h.ok hz) ω).smul _

end Covered

/-! ## Local gauge alignment

We pay a fixed toll for unboosted lanes in any embedded protocol.
After this translation apply a filtered operator, ending the bend on
the output mask. Express this transition `cross` between the gauge
frames selected before and after the move.

At high, the filtered operator is chosen to recover the target
exactly between frames. At low we only need filteredness and obtain
coverage, including the extra operator from low exchange.
-/

theorem toll_map {R S : Type} [CommRing R] [CommRing S] (p : Pace L) (Y : Type) [Fintype Y]
    (e : n ↪ Lane L) (ω : Offsets L s) (f : R →+* S) :
    (toll R p Y e ω).map (MvPolynomial.map f) = toll S p Y e ω := by
  rw [toll, shift_map, map_slip, toll]

variable [DecidableEq Y]

variable {e T} {t : Tiles} {G : t.Pos → StageGauge L Y} {x x' : t.Pos}

theorem Displaces.cross_eq {s' : ℕ} {z : Jump L s' n}
    (h : Displaces t p G x x' e T z) (ω : Offsets L s) (W : Matrix (K₁ p Y) (K₀ p Y) (Poly L)) :
    cross e ω W (G x') (G x) =
      ((G x').back (cMask p Y) * W * (G x').g (aMask p Y)) *
        (aMask p Y).shift (slip e ω + vector e T z) := by
  have hc := ((G x).comm_shift (aMask p Y) (v := slip e ω) (fun _ _ ↦ rfl))
  rw [cross, Matrix.mul_assoc, toll, ← hc, h]
  simp only [Matrix.mul_assoc, shift_mul]
  rw [add_comm]

namespace Room

theorem filtered_coat (h : Room p s) (o : Key p s) (d : SlowOps p Y) (G : StageGauge L Y) :
    Filtered (fee p s) (h.coat o d G) :=
  G.conj (h.filtered o d)

theorem high_cross (h : Room p s) {o : Key p s} (d : SlowOps p Y)
    (hmove : Displaces t p G x x' e T (jump e (offsets o))) :
    cross e (offsets o) (h.coat o d (G x')) (G x') (G x) = h.swing e T o d := by
  rw [hmove.cross_eq, coat, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Gauge.back_g, Matrix.one_mul,
    Matrix.mul_assoc (h.knee o d), Gauge.back_g, Matrix.mul_one]
  rfl

theorem low_cross (h : Room p s) (ω : Offsets L s) {W : Matrix (K₁ p Y) (K₀ p Y) (Poly L)}
    {F : Matrix (K₀ p Y) (K₀ p Y) (Poly L)}
    (hW : Filtered (fee p s) W) (hF : Filtered (added p) F)
    (hmove : ∃ z : Jump L (s+1) n, Displaces t p G x x' e T z) :
    Covered e T (s+1) (cross e ω W (G x') (G x) * F) := by
  obtain ⟨z, hz⟩ := hmove
  obtain ⟨ω', he⟩ := replace_jump (Y := Y) e T ω z
  rw [hz.cross_eq, he, Matrix.mul_assoc, ← center_mul_shift, ← Matrix.mul_assoc]
  exact Covered.of_filtered _ _ ((((G x').back_conj hW).mul (hF.center _)).mono h.next) ω'

end Room
end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Seed_ShapePrice
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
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

theorem layout_split (L : ℕ) (X Y : Shape) (s : Plane) (x y : (X.prod Y).Idx) :
    (layout L (X.prod Y)).rel s x y ↔
      ((layout L X).prod (layout L Y)).rel s (split X Y x) (split X Y y) := by
  simp only [Layout.rel_prod, layout_rel, split, Equiv.coe_fn_mk]
  simp only [Prod.ext_iff, forall_and]
  apply iff_of_eq
  ac_rfl

/-! ## Four-wire mesh -/

section
variable (WA WB AB BC : Type) [Fintype WA] [Fintype WB] [Fintype AB] [Fintype BC]

theorem map_meshTensorOver {R S : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x) :
    f (meshTensorOver WA WB AB BC R x) = meshTensorOver WA WB AB BC S x := by
  simp [meshTensorOver, apply_ite f]
end

end OAI.NumberTheory.Transcendence.CurvePeriods.Shape
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Game
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bridge protocol and its high and low readings

We now combine amplification, exchange, and local clock transitions.

A script calls an exchange gate once in each summand (active track).
After this call, the script follows up with a toll and a joint-clock
operation; movement on the deck in this follow-up must respect
prescribed position moves. A scripted run can be taken over any
polynomial coefficient ring.

Here we describe complex scripts reproducing the desired high-side
deformation up to an amplified fault remnant (when using the high
model of exchange). We also show how any suitably behaved script
composes with a regular low model of exchange for recovery via
the next scalar register.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

set_option maxSynthPendingDepth 4
open Pace Seed MvPolynomial Tiles
open scoped Matrix Kronecker

variable {L : ℕ} {t : Tiles} {p : Pace L} {Y n : Type} [Fintype Y] [DecidableEq Y]
variable [Fintype n] {e : n ↪ Lane L} {s : ℕ} {hi : Matrix n n ℂ}

/-! ## Script -/

local notation "GIdx" => t.GateIdx p Y
local notation "𝔹" => Call t p Y s
local notation "𝔻" => t.Deck p

section
variable {P U V : Type}

variable (p)

theorem localAt_mul [Semiring P] {V' : Type} [Fintype V] (j : Rep L)
    (A : t.Pos → Matrix U V P) (B : t.Pos → Matrix V V' P) :
    localAt p j A * localAt p j B = localAt p j (fun x ↦ A x * B x) :=
  (Matrix.blockDiagonal_mul ..).symm

theorem localAt_one [Semiring P] [DecidableEq U] (j : Rep L) :
    localAt p j (fun _ : t.Pos ↦ (1 : Matrix U U P)) = 1 :=
  Matrix.blockDiagonal_one

end


section
variable {P : Type} [CommSemiring P] (j : Rep L)

omit [Fintype Y] [DecidableEq Y] in
theorem play_add (A B : Matrix GIdx GIdx P) :
    play j (A + B) = play j A + play j B := by
  rw [play, Matrix.add_kronecker]; rfl

omit [Fintype Y] [DecidableEq Y] in
theorem play_apply (A : Matrix GIdx GIdx P) (x y) :
    play j A x y = if (activeSplit j x).2 = (activeSplit j y).2 then
      A (activeSplit j x).1 (activeSplit j y).1 else 0 := by
  simp [play, Matrix.one_apply]

omit [Fintype Y] [DecidableEq Y] in
theorem play_cut (A : Matrix GIdx GIdx P) (x y) :
    cut (play j A) x y = if (t.layer p j x).2 = (t.layer p j y).2 then
      cut A (t.layer p j x).1 (t.layer p j y).1 else 0 := by
  apply Matrix.ext
  intro k l
  rw [cut_apply, play_apply]
  change (if (t.layer p j x).2 = (t.layer p j y).2 then _ else _) = _
  split <;> rfl

omit [Fintype Y] in
theorem play_put (X : Matrix (t.Slot p) (t.Slot p) P) :
    play (Y := Y) j ((1 : Matrix (K₀ p Y) (K₀ p Y) P) ⊗ₖ X) =
      (1 : Matrix (K₀ p Y) (K₀ p Y) P) ⊗ₖ t.put j X := by
  apply Matrix.ext
  rintro ⟨k,x⟩ ⟨l,y⟩
  rw [play_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply, put_apply]
  change (if (t.layer p j x).2 = (t.layer p j y).2 then _ else _) = _
  split
  · rfl
  · rw [mul_zero]

end

section
variable {R : Type} [CommRing R]
local notation "𝕡" => MvPolynomial (Vars L) R

namespace Script
variable (S : Script t p Y s (MvPolynomial (Vars L) R))

theorem playOne_add (e : n ↪ Lane L) (A B : Matrix GIdx GIdx 𝕡) (j : Rep L) (b : 𝔹) :
    S.playOne e (A + B) j b = S.playOne e A j b + S.playOne e B j b := by
  simp only [playOne, play_add, Matrix.mul_add, Matrix.add_mul]

end Script
end

/-! ## Going into the gauge frames -/

local notation "𝕡" => Poly L
local notation "A₀" => aMask p Y
local notation "A₁" => cMask p Y

theorem play_gauged (j : Rep L) (G : t.Pos → StageGauge L Y)
    (F : Matrix GIdx GIdx 𝕡) :
    play j (gauged t p G F) =
      localAt p j (fun x ↦ (G x).g A₀) * play j F * localAt p j (fun x ↦ (G x).back A₀) := by
  apply cut_ext
  intro x y
  rw [localAt, localAt, cut_mul_diag, cut_diag_mul, play_cut, play_cut]
  split
  · rw [gauged, cut_mul_diag, cut_diag_mul]
    rfl
  · rw [Matrix.mul_zero, Matrix.zero_mul]

namespace Script
variable (S : Script t p Y s (Poly L))

section
variable (G : t.Pos → StageGauge L Y)

theorem gauged_one (F : Matrix GIdx GIdx 𝕡) (e : n ↪ Lane L) (j : Rep L) (b : 𝔹) :
    S.playOne e (gauged t p G F) j b =
      S.unload G j * (S.between G e j b * play j F) * localAt p j (S.loadAt G) * S.feed := by
  rw [playOne, play_gauged, unload, between]
  unfold loadAt
  rw [← localAt_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (localAt _ _ (fun x ↦ (G x).g A₁)), localAt_mul]
  simp only [Clock.Gauge.g_back, localAt_one, Matrix.one_mul]

theorem between_cut (e : n ↪ Lane L) (j : Rep L) (b : 𝔹) (x y : 𝔻) :
    cut (S.between G e j b) x y =
      S.follow j b x y • cross e (offsets b.1) (S.act b (t.whereAt j x))
        (G (t.whereAt j x)) (G (t.whereAt j y)) := by
  unfold between step localAt
  rw [cut_mul_diag, cut_diag_mul, cut_diag_mul, cut_kronecker, cross,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc]

end

end Script

namespace Exchange

variable (E : Exchange t p Y e s hi)

theorem scored (b : 𝔹) : t.Scored (E.ride b) :=
  E.score_move _

end Exchange

namespace Script

open Clock

theorem Legal.covered (h : Room p s) {S : Script t p Y s (Poly L)}
    {E : Exchange t p Y e s hi} (hS : S.Legal E)
    {T : Matrix n n ℂ} {G : t.Pos → StageGauge L Y} {F : Matrix GIdx GIdx 𝕡}
    (hG : ∀ z a d, ∃ z' : Jump L (s+1) n,
      Displaces t p G (t.start a, d) (E.move z a, d) e T z')
    (hF : ∀ i j, Filtered (added p) (cut F i j))
    (j : Rep L) (b : 𝔹) (x y : 𝔻) :
    Covered e T (s+1) (cut (S.between G e j b * play j F) x y) := by
  rw [cut_mul]
  refine .sum fun v _ ↦ ?_
  rw [between_cut, Matrix.smul_mul]
  by_cases hz : S.follow j b x v = 0
  · rw [hz, zero_smul]; exact .zero
  apply Covered.smul
  apply h.low_cross _ (hS.filtered ..)
  · rw [play_cut]; split
    · exact hF ..
    · exact .zero
  · obtain ⟨a, d, hv, hx⟩ := hS.routed j b hz
    rw [hv, hx]
    exact hG _ a d

end Script

/-! ## High script -/

namespace Exchange

variable (E : Exchange t p Y e s hi)

variable (h : Room p s) (ξ : ℂ)

theorem legal : (E.blueprint h ξ).Legal E where
  filtered _ _ := h.filtered_coat ..
  routed _ _ := (t.post_ride ..).map C (map_zero _)

theorem load (x : t.Pos) : (E.blueprint h ξ).loadAt E.G x = 1 :=
  (E.G x).back_g _

theorem unload (j : Rep L) :
    (E.blueprint h ξ).unload E.G j =
      (E.blueprint h ξ).drain * twist t p Y j 𝕡 := by
  rw [Script.unload, Script.finish, Matrix.mul_assoc, localAt_mul]
  have hg : (fun x ↦ (E.blueprint h ξ).exit x * (E.G x).g A₁) = fun _ ↦ 1 :=
    funext fun x ↦ (E.G x).back_g _
  rw [hg, localAt_one, Matrix.mul_one]

theorem between (j : Rep L) (b : 𝔹) :
    (E.blueprint h ξ).between E.G e j b =
      h.swing e hi b.1 b.2.1 ⊗ₖ (E.blueprint h ξ).follow j b := by
  apply cut_ext
  intro x y
  rw [Script.between_cut, cut_kronecker]
  by_cases hz : (E.blueprint h ξ).follow j b x y = 0
  · rw [hz, zero_smul, zero_smul]
  refine congrArg (_ • ·) (h.high_cross b.2.1 ?_)
  obtain ⟨a, d, hy, hx⟩ := (E.legal h ξ).routed j b hz
  rw [hy, hx]
  exact E.displaces _ a d

theorem perfect_one (j : Rep L) (b : 𝔹) :
    (E.blueprint h ξ).playOne e E.perfect j b =
      E.response h ξ b (t.earned j E.X (E.order b)) := by
  rw [perfect, ideal, Script.gauged_one, funext (E.load h ξ), localAt_one, Matrix.mul_one,
    unload, between, play_put, twist, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.mul_assoc (E.blueprint h ξ).drain, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [response, AddMonoidHom.coe_mk, ZeroHom.coe_mk, earned, Matrix.map_mul, Matrix.map_mul,
    spin_map, put_map]
  rfl

theorem perfect_all (b : 𝔹) :
    (E.blueprint h ξ).playAll e E.perfect b - E.response h ξ b (E.order b) =
      -E.response h ξ b (t.remnant E.X (E.order b) (Fin.last _)) := by
  simp only [Script.playAll, perfect_one, ← map_sum, telescope, map_sub]
  abel

variable {ξ}

theorem order_response (hξ : ξ ≠ 0) (b : 𝔹) :
    E.response h ξ b (E.order b) =
      h.swing e hi b.1 b.2.1 ⊗ₖ
        (t.unitMat b.2.2 ⊗ₖ (translateMat (t.wire L) (t.wire L)
          (ξ * t.stepCode L (E.ride b)))ᵀ).map (C (σ := Vars L)) := by
  rw [response, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Script.drain, Script.feed,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    order, Tiles.order, mapMat_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, ← (E.scored b).code _ hξ, mapMat_kronecker,
    Matrix.map_mul, Matrix.map_mul]
  rfl

variable [NeZero (M p)]

private theorem eval_pascal (x : Polynomial 𝕡) (j k) (y) :
    (pascal x j k).eval y = pascal (x.eval y) j k :=
  map_pascal (Polynomial.evalRingHom y) x j k

theorem path_order (hξ : ξ ≠ 0) (x) :
    (E.path h x).eval (C ξ) = exportTensor (fun b ↦ E.response h ξ b (E.order b)) x := by
  rw [exportTensor, E.order_response h hξ]
  simp only [path, Polynomial.eval_mul, eval_pascal, Polynomial.eval_C, Polynomial.eval_X,
    Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.transpose_apply,
    translateMat_eq_pascal, map_mul, map_pascal]

theorem path_zero (x) :
    (E.path h x).eval 0 = pump e (fun _ ↦ hi) (stock p s Y (t.bundle p) x) := by
  simp only [path, Polynomial.eval_mul, Polynomial.eval_C, eval_pascal, Polynomial.eval_X,
    zero_mul, pascal_zero, front, rear, h.high, stock, Shape.tmul, map_mul,
    Function.comp_apply, pump_C, Bundle.tensor]
  rw [mul_assoc, Bundle.map_tensorOver]
  refine congrArg₂ (· * ·) rfl ?_
  simp only [Bundle.tensorOver, Shape.split, Equiv.coe_fn_mk, unitMat, Matrix.single,
    Matrix.of_apply, apply_ite C, map_one, map_zero, ← Fin.ext_iff]
  simp only [ite_mul, one_mul, zero_mul]
  simp only [mul_ite, mul_one, mul_zero, ← ite_and]
  simp only [and_assoc, and_comm, eq_comm]

end Exchange
end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_Einstein_Certificates
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certificates for the `einstein` tactic

We elaborate a contraction (iterated sums, multiplications, etc.) to a
variable-assignment combinatorics. A world is a valid assignment — satisfying
all filters, deltas, etc. `Rep` asserts that the contraction equals the total
weight of this finite world type. It composes easily; the types are finite by
construction, not requiring inference of any new finite instances in the tactic.

To compare two contractions, it suffices to build a weight-preserving bijection.
`certify` uses the following certificate format. We parameterize the graph of
the bijection, via its universal quantifier `G`. Provide maps assigning the
other world, with correctness w.r.t. `G`, and computation rules on the graph
to ensure they are inverses. Provide also weight equality on the graph.

This is designed for `G p = (∀ parameters, conditions → p (worldL ...) (worldR ...))`
where the maps are defined via dependent pattern matching with definitional
computation rule.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.Einstein

universe u v w

variable (R : Type u) [CommSemiring R]

theorem repAtom (x : R) : Rep Unit (fun _ => x) x := ⟨inferInstance, by simp⟩

theorem repMul
    (X : Type v) (f : X → R) (x : R) (hx : Rep X f x)
    (Y : Type w) (g : Y → R) (y : R) (hy : Rep Y g y) :
    Rep (X × Y) (fun p => f p.1 * g p.2) (x * y) := by
  obtain ⟨_, rfl⟩ := hx
  obtain ⟨_, rfl⟩ := hy
  exact ⟨inferInstance, by rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]⟩

theorem repGuard
    (p : Prop) [Decidable p]
    (X : Type v) (f : X → R) (x : R) (hx : Rep X f x) :
    Rep ({_z : X // p}) (fun t => f t.val) (if p then x else 0) := by
  obtain ⟨_, rfl⟩ := hx
  refine ⟨inferInstance, ?_⟩
  split
  · rename_i hp
    exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ => hp)) _ _ (fun _ => rfl)).symm
  · rename_i hp
    have : IsEmpty {_z : X // p} := ⟨fun t => hp t.property⟩
    simp

theorem repSumUniv
    (I : Type v) [Fintype I]
    (X : I → Type w) (f : ∀ i, X i → R) (x : I → R)
    (hx : ∀ i, Rep (X i) (f i) (x i)) :
    Rep (Sigma X) (fun p => f p.1 p.2) (∑ i, x i) := by
  obtain ⟨_, h⟩ := Classical.axiomOfChoice hx
  exact ⟨inferInstance, by simp_rw [Fintype.sum_sigma, h]⟩

/-- Reduction of a contraction identity to a bijection certificate. -/
theorem certify
    (X : Type v) (f : X → R) (x : R) (hx : Rep X f x)
    (Y : Type w) (g : Y → R) (y : R) (hy : Rep Y g y)
    (G : (X → Y → Prop) → Prop)
    (F : ∀ a, RightPartner X Y G a)
    (B : ∀ b, LeftPartner X Y G b)
    (lawF : G fun a b => (F a).b = b)
    (lawB : G fun a b => (B b).a = a)
    (wt : G fun a b => f a = g b) :
    x = y := by
  obtain ⟨_, rfl⟩ := hx
  obtain ⟨_, rfl⟩ := hy
  let e : X ≃ Y :=
    { toFun := fun a => (F a).b
      invFun := fun b => (B b).a
      left_inv := fun a => (F a).spec _ lawB
      right_inv := fun b => (B b).spec _ lawF }
  exact Fintype.sum_equiv e f g (fun a => (F a).spec _ wt)

/- ### Helpers for the dependent eliminator -/

theorem swap (x y : R) : x * y = y * x := mul_comm _ _

theorem splitLeftLow (x y c d : R) (h : y = c * d) :
    x * y = (x * c) * d := by rw [h, mul_assoc]

theorem splitLeftHigh (x y c d : R) (h : y = c * d) :
    x * y = c * (x * d) := by rw [h, mul_left_comm]

theorem splitRightLow (x y a b : R) (h : x = a * b) :
    x * y = (a * y) * b := by rw [h, mul_right_comm]

theorem splitRightHigh (x y a b : R) (h : x = a * b) :
    x * y = a * (b * y) := by rw [h, mul_assoc]

theorem splitBoth (x y a b c d : R) (hx : x = a * b) (hy : y = c * d) :
    x * y = (a * c) * (b * d) := by rw [hx, hy, mul_mul_mul_comm]

theorem splitCheck (x y a b c d : R) (hx : x = a * b) (hy : y = c * d)
    (h1 : a = c) (h2 : b = d) : x = y := by rw [hx, hy, h1, h2]

theorem collapseL (x y c : R) (hx : x = 1) (hy : y = c) : x * y = c := by rw [hx, hy, one_mul]

theorem collapseR (x y c : R) (hx : x = c) (hy : y = 1) : x * y = c := by rw [hx, hy, mul_one]

omit [CommSemiring R] in
theorem collapseCheck (x y c : R) (hx : x = c) (hy : y = c) : x = y := hx.trans hy.symm

end OAI.NumberTheory.Transcendence.Shared.Einstein
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Recovery
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Paying for low-side recovery

Two protocols as tensor restrictions:

* When using a regular low gate, between the gauge frames the whole
  central part of the computation is obtained using the next scalar
  register. We need passive wires in addition; in particular, to let
  the input see its position, a coarse label for the active track
  takes a detour (W–A–B).
* When using a rank loss term, we send even the carrier for this track
  on that detour. Now the gate itself can be executed at the input,
  up to factoring, so this time our A–B wire is thin.

Both price estimates and asymptotics will be handled separately.
Here we check shapes and the tensor algebra.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

set_option maxSynthPendingDepth 4
open Pace Seed MvPolynomial Tiles
open scoped Matrix Kronecker

variable {L : ℕ} {t : Tiles} {p : Pace L} {Y n : Type} [Fintype Y] [DecidableEq Y]
variable [Fintype n] {e : n ↪ Lane L} {s : ℕ} {hi : Matrix n n ℂ}

open Shape

/-! ## Paying for a sum with broadcast from B -/

private theorem ec20782_2128_1_4 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (X : Type) (f : X → P) (x : P), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 X f x → ∀ (Y : Type) (g : Y → P) (y : P), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 Y g y → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 (Prod X Y) (fun (p : Prod X Y) ↦ @HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) (f (@Prod.fst X Y p)) (g (@Prod.snd X Y p))) (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) x y) :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.repMul P ec_h0

private theorem ec20782_2128_1_5 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (x y a b c d : P), @Eq P x (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) a b) → @Eq P y (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) c d) → @Eq P a c → @Eq P b d → @Eq P x y :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.splitCheck P ec_h0

private theorem ec20782_2128_1_9 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (p : Prop) [inst : Decidable p] (X : Type) (f : X → P) (x : P), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 X f x → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 (@Subtype X fun (_z : X) ↦ p) (fun (t : @Subtype X fun (_z : X) ↦ p) ↦ f (@Subtype.val X (fun (_z : X) ↦ p) t)) (@ite P p inst x (@OfNat.ofNat P (nat_lit 0) (@Zero.toOfNat0 P (@MulZeroClass.toZero P (@instMulZeroClassOfSemiring P (@CommSemiring.toSemiring P ec_h0)))))) :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.repGuard P ec_h0

private theorem ec20782_2128_1_11 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (x y a b : P), @Eq P x (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) a b) → @Eq P (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) x y) (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) a (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) b y)) :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.splitRightHigh P ec_h0

private theorem ec20782_2128_1_13 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (x y c d : P), @Eq P y (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) c d) → @Eq P (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) x y) (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) x c) d) :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.splitLeftLow P ec_h0

private theorem ec20782_2128_1_17 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (I : Type) [inst : Fintype I] (X : I → Type) (f : (i : I) → X i → P) (x : I → P), (∀ (i : I), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 (X i) (f i) (x i)) → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 (@Sigma I X) (fun (p : @Sigma I X) ↦ f (@Sigma.fst I X p) (@Sigma.snd I X p)) (@Finset.sum I P (@Semiring.toAddCommMonoid P (@CommSemiring.toSemiring P ec_h0)) (@Finset.univ I inst) fun (i : I) ↦ x i) :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.repSumUniv P ec_h0

private theorem ec20782_2128_1_19 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (x : P), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 Unit (fun (x_1 : Unit) ↦ x) x :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.repAtom P ec_h0

private theorem ec20782_2128_1_29 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (f : Unit → P) (x : P), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 Unit f x → ∀ (Y : Type) (g : Y → P) (y : P), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 Y g y → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 (Prod Unit Y) (fun (p : Prod Unit Y) ↦ @HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) (f (@Prod.fst Unit Y p)) (g (@Prod.snd Unit Y p))) (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) x y) :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_4 P ec_h0 Unit

private theorem ec20782_2128_1_45 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (f : Prod Unit Unit → P) (x : P), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 (Prod Unit Unit) f x → ∀ (Y : Type) (g : Y → P) (y : P), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 Y g y → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 (Prod (Prod Unit Unit) Y) (fun (p : Prod (Prod Unit Unit) Y) ↦ @HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) (f (@Prod.fst (Prod Unit Unit) Y p)) (g (@Prod.snd (Prod Unit Unit) Y p))) (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) x y) :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_4 P ec_h0 (Prod Unit Unit)

private theorem ec20782_2128_1_110 :
    ∀ (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X), @Eq (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (ec20782_2128_1_91 X J ec_h1 (ec20782_2128_1_99 X J ec_h1 c x1 x21 x221 x222) (@Prod.mk (Prod Unit (@Subtype Unit (ec20782_2128_1_109 X J ec_h1 c x1 x21 x221 x222))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_108 X J ec_h1 c x1 x21 x221 x222))) Unit) (@Prod.mk Unit (@Subtype Unit (ec20782_2128_1_109 X J ec_h1 c x1 x21 x221 x222)) Unit.unit (@Subtype.mk Unit (ec20782_2128_1_109 X J ec_h1 c x1 x21 x221 x222) Unit.unit (@And.intro True (ec20782_2128_1_96 J c (ec20782_2128_1_96 J c (@Eq J c c))) True.intro (@ec20782_2128_1_97 J c (ec20782_2128_1_96 J c (@Eq J c c)) (ec20782_2128_1_94 J c) (ec20782_2128_1_98 J c))))) (@Prod.mk (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_108 X J ec_h1 c x1 x21 x221 x222))) Unit (@ec20782_2128_1_31 (@Subtype Unit (ec20782_2128_1_108 X J ec_h1 c x1 x21 x221 x222)) ec20782_2128_1_38 (@Subtype.mk Unit (ec20782_2128_1_108 X J ec_h1 c x1 x21 x221 x222) Unit.unit (ec20782_2128_1_98 J c))) Unit.unit))) (ec20782_2128_1_91 X J ec_h1 (ec20782_2128_1_99 X J ec_h1 c x1 x21 x221 x222) (@Prod.mk (Prod Unit (@Subtype Unit (ec20782_2128_1_109 X J ec_h1 c x1 x21 x221 x222))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_108 X J ec_h1 c x1 x21 x221 x222))) Unit) (@Prod.mk Unit (@Subtype Unit (ec20782_2128_1_109 X J ec_h1 c x1 x21 x221 x222)) Unit.unit (@Subtype.mk Unit (ec20782_2128_1_109 X J ec_h1 c x1 x21 x221 x222) Unit.unit (@And.intro True (ec20782_2128_1_96 J c (ec20782_2128_1_96 J c (@Eq J c c))) True.intro (@ec20782_2128_1_97 J c (ec20782_2128_1_96 J c (@Eq J c c)) (ec20782_2128_1_94 J c) (ec20782_2128_1_98 J c))))) (@Prod.mk (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_108 X J ec_h1 c x1 x21 x221 x222))) Unit (@ec20782_2128_1_31 (@Subtype Unit (ec20782_2128_1_108 X J ec_h1 c x1 x21 x221 x222)) ec20782_2128_1_38 (@Subtype.mk Unit (ec20782_2128_1_108 X J ec_h1 c x1 x21 x221 x222) Unit.unit (ec20782_2128_1_98 J c))) Unit.unit))) :=
  fun (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ @Eq.refl (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (ec20782_2128_1_91 X J ec_h1 (ec20782_2128_1_99 X J ec_h1 c x1 x21 x221 x222) (@Prod.mk (Prod Unit (@Subtype Unit (ec20782_2128_1_109 X J ec_h1 c x1 x21 x221 x222))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_108 X J ec_h1 c x1 x21 x221 x222))) Unit) (@Prod.mk Unit (@Subtype Unit (ec20782_2128_1_109 X J ec_h1 c x1 x21 x221 x222)) Unit.unit (@Subtype.mk Unit (ec20782_2128_1_109 X J ec_h1 c x1 x21 x221 x222) Unit.unit (@And.intro True (ec20782_2128_1_96 J c (ec20782_2128_1_96 J c (@Eq J c c))) True.intro (@ec20782_2128_1_97 J c (ec20782_2128_1_96 J c (@Eq J c c)) (ec20782_2128_1_94 J c) (ec20782_2128_1_98 J c))))) (@Prod.mk (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_108 X J ec_h1 c x1 x21 x221 x222))) Unit (@ec20782_2128_1_31 (@Subtype Unit (ec20782_2128_1_108 X J ec_h1 c x1 x21 x221 x222)) ec20782_2128_1_38 (@Subtype.mk Unit (ec20782_2128_1_108 X J ec_h1 c x1 x21 x221 x222) Unit.unit (ec20782_2128_1_98 J c))) Unit.unit)))

private theorem ec20782_2128_1_122 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z), (∀ (i : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 (ec20782_2128_1_90 X J ec_h1 i) (ec20782_2128_1_93 P ec_h0 X Z J ec_h1 f F x i) (ec20782_2128_1_92 P ec_h0 X Z J ec_h1 f F x i)) → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (fun (p : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ ec20782_2128_1_93 P ec_h0 X Z J ec_h1 f F x (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) p) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) p)) (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) P (@Semiring.toAddCommMonoid P (@CommSemiring.toSemiring P ec_h0)) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_87 X J ec_h1)) fun (i : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_92 P ec_h0 X Z J ec_h1 f F x i) :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) ↦ @ec20782_2128_1_17 P ec_h0 (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_87 X J ec_h1) (ec20782_2128_1_90 X J ec_h1) (ec20782_2128_1_93 P ec_h0 X Z J ec_h1 f F x) (ec20782_2128_1_92 P ec_h0 X Z J ec_h1 f F x)

private theorem ec20782_2128_1_124 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (f : Unit → P) (x : P), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 Unit f x → ∀ (Y : Type) (g : Y → P) (y : P), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 Y g y → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 (Prod Unit Y) (fun (p : Prod Unit Y) ↦ @HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) (f (@Prod.fst Unit Y p)) (g (@Prod.snd Unit Y p))) (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) x y) :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_29 P ec_h0

private theorem ec20782_2128_1_129 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (x : P), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 Unit (fun (x_1 : Unit) ↦ x) x :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_19 P ec_h0

private theorem ec20782_2128_1_145 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (f : Unit → P) (x : P), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 Unit f x → ∀ (Y : Type) (g : Y → P) (y : P), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 Y g y → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 (Prod Unit Y) (fun (p : Prod Unit Y) ↦ @HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) (f (@Prod.fst Unit Y p)) (g (@Prod.snd Unit Y p))) (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) x y) :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_124 P ec_h0

private theorem ec20782_2128_1_146 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (x : P), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 Unit (fun (x_1 : Unit) ↦ x) x :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_129 P ec_h0

private theorem ec20782_2128_1_162 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (y : P), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (fun (p : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ ec20782_2128_1_93 P ec_h0 X Z J ec_h1 f F x (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_161 X J ec_h1) p) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_161 X J ec_h1) p)) y → ∀ (G : (@Sigma J (ec20782_2128_1_70 X J) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) → Prop) → Prop) (F_1 : (a : @Sigma J (ec20782_2128_1_70 X J)) → OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) G a) (B : (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) → OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) G b), (G fun (a : @Sigma J (ec20782_2128_1_70 X J)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ @Eq (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.b (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) G a (F_1 a)) b) → (G fun (a : @Sigma J (ec20782_2128_1_70 X J)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ @Eq (@Sigma J (ec20782_2128_1_70 X J)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) G b (B b)) a) → (G fun (a : @Sigma J (ec20782_2128_1_70 X J)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ @Eq P (ec20782_2128_1_89 P ec_h0 X Z J f F x (@Sigma.fst J (ec20782_2128_1_123 X J) a) (@Sigma.snd J (ec20782_2128_1_123 X J) a)) (ec20782_2128_1_93 P ec_h0 X Z J ec_h1 f F x (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_161 X J ec_h1) b) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_161 X J ec_h1) b))) → @Eq P (@Finset.sum J P (ec20782_2128_1_39 P ec_h0) (@Finset.univ J ec_h1) (ec20782_2128_1_88 P ec_h0 X Z J f F x)) y :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.certify P ec_h0 (@Sigma J (ec20782_2128_1_70 X J)) (fun (p : @Sigma J (ec20782_2128_1_70 X J)) ↦ ec20782_2128_1_89 P ec_h0 X Z J f F x (@Sigma.fst J (ec20782_2128_1_123 X J) p) (@Sigma.snd J (ec20782_2128_1_123 X J) p)) (@Finset.sum J P (ec20782_2128_1_39 P ec_h0) (@Finset.univ J ec_h1) (ec20782_2128_1_88 P ec_h0 X Z J f F x)) (@ec20782_2128_1_17 P ec_h0 J ec_h1 (ec20782_2128_1_70 X J) (ec20782_2128_1_89 P ec_h0 X Z J f F x) (ec20782_2128_1_88 P ec_h0 X Z J f F x) fun (c : J) ↦ @ec20782_2128_1_17 P ec_h0 (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) (ec20782_2128_1_84 X) (ec20782_2128_1_55 X) (fun (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) (p : Prod Unit (Prod (ec20782_2128_1_23 Unit) Unit)) ↦ ec20782_2128_1_135 P ec_h0 (f x_1) (ec20782_2128_1_139 P ec_h0 (ec20782_2128_1_140 P ec_h0 (ec20782_2128_1_140 P ec_h0 (ec20782_2128_1_133 P X Z J F c (ec20782_2128_1_58 X x_1) (ec20782_2128_1_128 Z x)) (ec20782_2128_1_134 P X Z J F c (ec20782_2128_1_48 X (ec20782_2128_1_136 X x_1)) (ec20782_2128_1_127 Z x))) (ec20782_2128_1_131 P X Z J F c (ec20782_2128_1_37 X (ec20782_2128_1_138 X x_1)) (ec20782_2128_1_126 Z x))) (ec20782_2128_1_132 P X Z J F c (ec20782_2128_1_40 X (ec20782_2128_1_138 X x_1)) (ec20782_2128_1_125 Z x)))) (fun (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) ↦ ec20782_2128_1_141 P ec_h0 (f x_1) (ec20782_2128_1_141 P ec_h0 (ec20782_2128_1_141 P ec_h0 (ec20782_2128_1_141 P ec_h0 (ec20782_2128_1_133 P X Z J F c (ec20782_2128_1_58 X x_1) (ec20782_2128_1_128 Z x)) (ec20782_2128_1_134 P X Z J F c (ec20782_2128_1_48 X (ec20782_2128_1_142 X x_1)) (ec20782_2128_1_127 Z x))) (ec20782_2128_1_131 P X Z J F c (ec20782_2128_1_37 X (ec20782_2128_1_143 X x_1)) (ec20782_2128_1_126 Z x))) (ec20782_2128_1_132 P X Z J F c (ec20782_2128_1_40 X (ec20782_2128_1_143 X x_1)) (ec20782_2128_1_125 Z x)))) fun (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X) ↦ ec20782_2128_1_145 P ec_h0 (fun (x : Unit) ↦ f x_1) (f x_1) (ec20782_2128_1_146 P ec_h0 (f x_1)) (Prod (ec20782_2128_1_23 Unit) Unit) (fun (p : Prod (ec20782_2128_1_23 Unit) Unit) ↦ ec20782_2128_1_144 P ec_h0 (ec20782_2128_1_160 P ec_h0 X Z J F x c x_1 (@Prod.fst (ec20782_2128_1_23 Unit) Unit p)) (ec20782_2128_1_155 P X Z J F x c x_1 (@Prod.snd (ec20782_2128_1_23 Unit) Unit p))) (ec20782_2128_1_144 P ec_h0 (ec20782_2128_1_159 P ec_h0 X Z J F x c x_1) (ec20782_2128_1_153 P X Z J F x c x_1)) (ec20782_2128_1_4 P ec_h0 (ec20782_2128_1_23 Unit) (ec20782_2128_1_160 P ec_h0 X Z J F x c x_1) (ec20782_2128_1_159 P ec_h0 X Z J F x c x_1) (ec20782_2128_1_45 P ec_h0 (ec20782_2128_1_158 P ec_h0 X Z J F x c x_1) (ec20782_2128_1_157 P ec_h0 X Z J F x c x_1) (ec20782_2128_1_145 P ec_h0 (ec20782_2128_1_150 P X Z J F x c x_1) (ec20782_2128_1_149 P X Z J F x c x_1) (ec20782_2128_1_146 P ec_h0 (ec20782_2128_1_149 P X Z J F x c x_1)) Unit (ec20782_2128_1_152 P X Z J F x c x_1) (ec20782_2128_1_151 P X Z J F x c x_1) (ec20782_2128_1_146 P ec_h0 (ec20782_2128_1_151 P X Z J F x c x_1))) Unit (ec20782_2128_1_156 P X Z J F x c x_1) (ec20782_2128_1_154 P X Z J F x c x_1) (ec20782_2128_1_146 P ec_h0 (ec20782_2128_1_154 P X Z J F x c x_1))) Unit (ec20782_2128_1_155 P X Z J F x c x_1) (ec20782_2128_1_153 P X Z J F x c x_1) (ec20782_2128_1_146 P ec_h0 (ec20782_2128_1_153 P X Z J F x c x_1)))) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) fun (p : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ ec20782_2128_1_93 P ec_h0 X Z J ec_h1 f F x (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_161 X J ec_h1) p) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_161 X J ec_h1) p)

private theorem ec20782_2128_1_163 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (fun (p : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ ec20782_2128_1_93 P ec_h0 X Z J ec_h1 f F x (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_161 X J ec_h1) p) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_161 X J ec_h1) p)) (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) P (ec20782_2128_1_39 P ec_h0) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_87 X J ec_h1)) (ec20782_2128_1_92 P ec_h0 X Z J ec_h1 f F x)) → ∀ (G : (@Sigma J (ec20782_2128_1_70 X J) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) → Prop) → Prop) (F_1 : (a : @Sigma J (ec20782_2128_1_70 X J)) → OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) G a) (B : (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) → OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) G b), (G fun (a : @Sigma J (ec20782_2128_1_70 X J)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ @Eq (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.b (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) G a (F_1 a)) b) → (G fun (a : @Sigma J (ec20782_2128_1_70 X J)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ @Eq (@Sigma J (ec20782_2128_1_70 X J)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) G b (B b)) a) → (G fun (a : @Sigma J (ec20782_2128_1_70 X J)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ @Eq P (ec20782_2128_1_89 P ec_h0 X Z J f F x (@Sigma.fst J (ec20782_2128_1_123 X J) a) (@Sigma.snd J (ec20782_2128_1_123 X J) a)) (ec20782_2128_1_93 P ec_h0 X Z J ec_h1 f F x (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_161 X J ec_h1) b) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_161 X J ec_h1) b))) → @Eq P (@Finset.sum J P (ec20782_2128_1_39 P ec_h0) (@Finset.univ J ec_h1) (ec20782_2128_1_88 P ec_h0 X Z J f F x)) (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) P (ec20782_2128_1_39 P ec_h0) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_87 X J ec_h1)) (ec20782_2128_1_92 P ec_h0 X Z J ec_h1 f F x)) :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) ↦ ec20782_2128_1_162 P ec_h0 X Z J ec_h1 f F x (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) P (ec20782_2128_1_39 P ec_h0) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_87 X J ec_h1)) (ec20782_2128_1_92 P ec_h0 X Z J ec_h1 f F x))

private theorem ec20782_2128_1_164 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (p : Prop) [inst : Decidable p] (X : Type) (f : X → P) (x : P), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 X f x → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 (@Subtype X fun (_z : X) ↦ p) (fun (t : @Subtype X fun (_z : X) ↦ p) ↦ f (@Subtype.val X (fun (_z : X) ↦ p) t)) (@ite P p inst x (@OfNat.ofNat P (nat_lit 0) (@Zero.toOfNat0 P (@MulZeroClass.toZero P (@instMulZeroClassOfSemiring P (@CommSemiring.toSemiring P ec_h0)))))) :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_9 P ec_h0

private theorem ec20782_2128_1_167 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (X : Type) (f : X → P) (x : P), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 X f x → ∀ (Y : Type) (g : Y → P) (y : P), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 Y g y → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 (Prod X Y) (fun (p : Prod X Y) ↦ @HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) (f (@Prod.fst X Y p)) (g (@Prod.snd X Y p))) (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) x y) :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_4 P ec_h0

private theorem ec20782_2128_1_170 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (x : P), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 Unit (fun (x_1 : Unit) ↦ x) x :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_19 P ec_h0

private theorem ec20782_2128_1_171 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (f : Unit → P) (x : P), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 Unit f x → ∀ (Y : Type) (g : Y → P) (y : P), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 Y g y → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 (Prod Unit Y) (fun (p : Prod Unit Y) ↦ @HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) (f (@Prod.fst Unit Y p)) (g (@Prod.snd Unit Y p))) (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) x y) :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_29 P ec_h0

private theorem ec20782_2128_1_213 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 (Prod (Prod Unit (@Subtype Unit (ec20782_2128_1_204 X J ec_h1 x_1))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_203 X J ec_h1 x_1))) Unit)) (fun (p : Prod (Prod Unit (@Subtype Unit (ec20782_2128_1_204 X J ec_h1 x_1))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_203 X J ec_h1 x_1))) Unit)) ↦ @HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) (ec20782_2128_1_165 P ec_h0 (ec20782_2128_1_200 P X J ec_h1 f x_1 (@Prod.fst Unit (@Subtype Unit (ec20782_2128_1_204 X J ec_h1 x_1)) (@Prod.fst (Prod Unit (@Subtype Unit (ec20782_2128_1_204 X J ec_h1 x_1))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_203 X J ec_h1 x_1))) Unit) p))) (ec20782_2128_1_207 P ec_h0 X J ec_h1 x_1 (@Prod.snd Unit (@Subtype Unit (ec20782_2128_1_204 X J ec_h1 x_1)) (@Prod.fst (Prod Unit (@Subtype Unit (ec20782_2128_1_204 X J ec_h1 x_1))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_203 X J ec_h1 x_1))) Unit) p)))) (ec20782_2128_1_165 P ec_h0 (ec20782_2128_1_212 P ec_h0 X Z J ec_h1 F x x_1 (@Prod.fst (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_203 X J ec_h1 x_1))) Unit (@Prod.snd (Prod Unit (@Subtype Unit (ec20782_2128_1_204 X J ec_h1 x_1))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_203 X J ec_h1 x_1))) Unit) p))) (ec20782_2128_1_196 P X Z J ec_h1 F x x_1 (@Prod.snd (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_203 X J ec_h1 x_1))) Unit (@Prod.snd (Prod Unit (@Subtype Unit (ec20782_2128_1_204 X J ec_h1 x_1))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_203 X J ec_h1 x_1))) Unit) p))))) (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) (ec20782_2128_1_165 P ec_h0 (ec20782_2128_1_199 P X J ec_h1 f x_1) (ec20782_2128_1_211 P ec_h0 X J ec_h1 x_1)) (ec20782_2128_1_165 P ec_h0 (ec20782_2128_1_209 P ec_h0 X Z J ec_h1 F x x_1) (ec20782_2128_1_195 P X Z J ec_h1 F x x_1))) :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (x_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_167 P ec_h0 (Prod Unit (@Subtype Unit (ec20782_2128_1_204 X J ec_h1 x_1))) (fun (p : Prod Unit (@Subtype Unit (ec20782_2128_1_204 X J ec_h1 x_1))) ↦ ec20782_2128_1_165 P ec_h0 (ec20782_2128_1_200 P X J ec_h1 f x_1 (@Prod.fst Unit (@Subtype Unit (ec20782_2128_1_204 X J ec_h1 x_1)) p)) (ec20782_2128_1_207 P ec_h0 X J ec_h1 x_1 (@Prod.snd Unit (@Subtype Unit (ec20782_2128_1_204 X J ec_h1 x_1)) p))) (ec20782_2128_1_165 P ec_h0 (ec20782_2128_1_199 P X J ec_h1 f x_1) (ec20782_2128_1_211 P ec_h0 X J ec_h1 x_1)) (ec20782_2128_1_171 P ec_h0 (ec20782_2128_1_200 P X J ec_h1 f x_1) (ec20782_2128_1_199 P X J ec_h1 f x_1) (ec20782_2128_1_170 P ec_h0 (ec20782_2128_1_199 P X J ec_h1 f x_1)) (@Subtype Unit (ec20782_2128_1_204 X J ec_h1 x_1)) (ec20782_2128_1_207 P ec_h0 X J ec_h1 x_1) (ec20782_2128_1_211 P ec_h0 X J ec_h1 x_1) (@ec20782_2128_1_164 P ec_h0 (And True (And (@Eq J (ec20782_2128_1_177 X J ec_h1 x_1) (ec20782_2128_1_188 X J ec_h1 x_1)) (And (@Eq J (ec20782_2128_1_181 X J ec_h1 x_1) (ec20782_2128_1_186 X J ec_h1 x_1)) (@Eq J (ec20782_2128_1_190 X J ec_h1 x_1) (ec20782_2128_1_183 X J ec_h1 x_1))))) (ec20782_2128_1_210 X J ec_h1 x_1) Unit (ec20782_2128_1_166 P ec_h0) (ec20782_2128_1_168 P ec_h0) (ec20782_2128_1_170 P ec_h0 (ec20782_2128_1_168 P ec_h0)))) (Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_203 X J ec_h1 x_1))) Unit) (fun (p : Prod (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_203 X J ec_h1 x_1))) Unit) ↦ ec20782_2128_1_165 P ec_h0 (ec20782_2128_1_212 P ec_h0 X Z J ec_h1 F x x_1 (@Prod.fst (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_203 X J ec_h1 x_1))) Unit p)) (ec20782_2128_1_196 P X Z J ec_h1 F x x_1 (@Prod.snd (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_203 X J ec_h1 x_1))) Unit p))) (ec20782_2128_1_165 P ec_h0 (ec20782_2128_1_209 P ec_h0 X Z J ec_h1 F x x_1) (ec20782_2128_1_195 P X Z J ec_h1 F x x_1)) (ec20782_2128_1_167 P ec_h0 (ec20782_2128_1_23 (@Subtype Unit (ec20782_2128_1_203 X J ec_h1 x_1))) (ec20782_2128_1_212 P ec_h0 X Z J ec_h1 F x x_1) (ec20782_2128_1_209 P ec_h0 X Z J ec_h1 F x x_1) (ec20782_2128_1_45 P ec_h0 (ec20782_2128_1_202 P ec_h0 X Z J ec_h1 F x x_1) (ec20782_2128_1_201 P ec_h0 X Z J ec_h1 F x x_1) (ec20782_2128_1_171 P ec_h0 (ec20782_2128_1_192 P X Z J ec_h1 F x x_1) (ec20782_2128_1_191 P X Z J ec_h1 F x x_1) (ec20782_2128_1_170 P ec_h0 (ec20782_2128_1_191 P X Z J ec_h1 F x x_1)) Unit (ec20782_2128_1_194 P X Z J ec_h1 F x x_1) (ec20782_2128_1_193 P X Z J ec_h1 F x x_1) (ec20782_2128_1_170 P ec_h0 (ec20782_2128_1_193 P X Z J ec_h1 F x x_1))) (@Subtype Unit (ec20782_2128_1_203 X J ec_h1 x_1)) (ec20782_2128_1_206 P X Z J ec_h1 F x x_1) (ec20782_2128_1_208 P ec_h0 X Z J ec_h1 F x x_1) (@ec20782_2128_1_164 P ec_h0 (And (ec20782_2128_1_189 X J ec_h1 x_1 (ec20782_2128_1_188 X J ec_h1 x_1)) (ec20782_2128_1_189 X J ec_h1 x_1 (ec20782_2128_1_190 X J ec_h1 x_1))) (ec20782_2128_1_205 X J ec_h1 x_1) Unit (ec20782_2128_1_198 P X Z J ec_h1 F x x_1) (ec20782_2128_1_197 P X Z J ec_h1 F x x_1) (ec20782_2128_1_170 P ec_h0 (ec20782_2128_1_197 P X Z J ec_h1 F x x_1)))) Unit (ec20782_2128_1_196 P X Z J ec_h1 F x x_1) (ec20782_2128_1_195 P X Z J ec_h1 F x x_1) (ec20782_2128_1_170 P ec_h0 (ec20782_2128_1_195 P X Z J ec_h1 F x x_1)))

private theorem ec20782_2128_1_233 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep P ec_h0 (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (fun (p : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ ec20782_2128_1_93 P ec_h0 X Z J ec_h1 f F x (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) p) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) p)) (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) P (@Semiring.toAddCommMonoid P (@CommSemiring.toSemiring P ec_h0)) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_87 X J ec_h1)) fun (i : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) ↦ ec20782_2128_1_92 P ec_h0 X Z J ec_h1 f F x i) :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) ↦ ec20782_2128_1_122 P ec_h0 X Z J ec_h1 f F x (ec20782_2128_1_213 P ec_h0 X Z J ec_h1 f F x)

private theorem ec20782_2128_1_234 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (G : (@Sigma J (ec20782_2128_1_70 X J) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1) → Prop) → Prop) (F_1 : (a : @Sigma J (ec20782_2128_1_70 X J)) → OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) G a) (B : (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) → OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) G b), (G fun (a : @Sigma J (ec20782_2128_1_70 X J)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ @Eq (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.b (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) G a (F_1 a)) b) → (G fun (a : @Sigma J (ec20782_2128_1_70 X J)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ @Eq (@Sigma J (ec20782_2128_1_70 X J)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) G b (B b)) a) → (G fun (a : @Sigma J (ec20782_2128_1_70 X J)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ @Eq P (ec20782_2128_1_89 P ec_h0 X Z J f F x (@Sigma.fst J (ec20782_2128_1_123 X J) a) (@Sigma.snd J (ec20782_2128_1_123 X J) a)) (ec20782_2128_1_93 P ec_h0 X Z J ec_h1 f F x (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_161 X J ec_h1) b) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_161 X J ec_h1) b))) → @Eq P (@Finset.sum J P (ec20782_2128_1_39 P ec_h0) (@Finset.univ J ec_h1) (ec20782_2128_1_88 P ec_h0 X Z J f F x)) (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) P (ec20782_2128_1_39 P ec_h0) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_87 X J ec_h1)) (ec20782_2128_1_92 P ec_h0 X Z J ec_h1 f F x)) :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) ↦ ec20782_2128_1_163 P ec_h0 X Z J ec_h1 f F x (ec20782_2128_1_233 P ec_h0 X Z J ec_h1 f F x)

private theorem ec20782_2128_1_235 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (F_1 : (a : @Sigma J (ec20782_2128_1_70 X J)) → OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (ec20782_2128_1_118 X J ec_h1) a) (B : (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) → OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (ec20782_2128_1_118 X J ec_h1) b), (ec20782_2128_1_118 X J ec_h1 fun (a : @Sigma J (ec20782_2128_1_70 X J)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ @Eq (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.b (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (ec20782_2128_1_118 X J ec_h1) a (F_1 a)) b) → (ec20782_2128_1_118 X J ec_h1 fun (a : @Sigma J (ec20782_2128_1_70 X J)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ @Eq (@Sigma J (ec20782_2128_1_70 X J)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (ec20782_2128_1_118 X J ec_h1) b (B b)) a) → (ec20782_2128_1_118 X J ec_h1 fun (a : @Sigma J (ec20782_2128_1_70 X J)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ @Eq P (ec20782_2128_1_89 P ec_h0 X Z J f F x (@Sigma.fst J (ec20782_2128_1_123 X J) a) (@Sigma.snd J (ec20782_2128_1_123 X J) a)) (ec20782_2128_1_93 P ec_h0 X Z J ec_h1 f F x (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_161 X J ec_h1) b) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_161 X J ec_h1) b))) → @Eq P (@Finset.sum J P (ec20782_2128_1_39 P ec_h0) (@Finset.univ J ec_h1) (ec20782_2128_1_88 P ec_h0 X Z J f F x)) (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) P (ec20782_2128_1_39 P ec_h0) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_87 X J ec_h1)) (ec20782_2128_1_92 P ec_h0 X Z J ec_h1 f F x)) :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) ↦ ec20782_2128_1_234 P ec_h0 X Z J ec_h1 f F x (ec20782_2128_1_118 X J ec_h1)

private theorem ec20782_2128_1_236 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (B : (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) → OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (ec20782_2128_1_118 X J ec_h1) b), (ec20782_2128_1_118 X J ec_h1 fun (a : @Sigma J (ec20782_2128_1_70 X J)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ @Eq (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.b (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (ec20782_2128_1_118 X J ec_h1) a (ec20782_2128_1_232 X J ec_h1 a)) b) → (ec20782_2128_1_118 X J ec_h1 fun (a : @Sigma J (ec20782_2128_1_70 X J)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ @Eq (@Sigma J (ec20782_2128_1_70 X J)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (ec20782_2128_1_118 X J ec_h1) b (B b)) a) → (ec20782_2128_1_118 X J ec_h1 fun (a : @Sigma J (ec20782_2128_1_70 X J)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ @Eq P (ec20782_2128_1_89 P ec_h0 X Z J f F x (@Sigma.fst J (ec20782_2128_1_123 X J) a) (@Sigma.snd J (ec20782_2128_1_123 X J) a)) (ec20782_2128_1_93 P ec_h0 X Z J ec_h1 f F x (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_161 X J ec_h1) b) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_161 X J ec_h1) b))) → @Eq P (@Finset.sum J P (ec20782_2128_1_39 P ec_h0) (@Finset.univ J ec_h1) (ec20782_2128_1_88 P ec_h0 X Z J f F x)) (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) P (ec20782_2128_1_39 P ec_h0) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_87 X J ec_h1)) (ec20782_2128_1_92 P ec_h0 X Z J ec_h1 f F x)) :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) ↦ ec20782_2128_1_235 P ec_h0 X Z J ec_h1 f F x (ec20782_2128_1_232 X J ec_h1)

private theorem ec20782_2128_1_440 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z), (ec20782_2128_1_118 X J ec_h1 fun (a : @Sigma J (ec20782_2128_1_70 X J)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ @Eq (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.b (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (ec20782_2128_1_118 X J ec_h1) a (ec20782_2128_1_232 X J ec_h1 a)) b) → (ec20782_2128_1_118 X J ec_h1 fun (a : @Sigma J (ec20782_2128_1_70 X J)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ @Eq (@Sigma J (ec20782_2128_1_70 X J)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (ec20782_2128_1_118 X J ec_h1) b (ec20782_2128_1_439 X J ec_h1 b)) a) → (ec20782_2128_1_118 X J ec_h1 fun (a : @Sigma J (ec20782_2128_1_70 X J)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ @Eq P (ec20782_2128_1_89 P ec_h0 X Z J f F x (@Sigma.fst J (ec20782_2128_1_123 X J) a) (@Sigma.snd J (ec20782_2128_1_123 X J) a)) (ec20782_2128_1_93 P ec_h0 X Z J ec_h1 f F x (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_161 X J ec_h1) b) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_161 X J ec_h1) b))) → @Eq P (@Finset.sum J P (ec20782_2128_1_39 P ec_h0) (@Finset.univ J ec_h1) (ec20782_2128_1_88 P ec_h0 X Z J f F x)) (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) P (ec20782_2128_1_39 P ec_h0) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_87 X J ec_h1)) (ec20782_2128_1_92 P ec_h0 X Z J ec_h1 f F x)) :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) ↦ ec20782_2128_1_236 P ec_h0 X Z J ec_h1 f F x (ec20782_2128_1_439 X J ec_h1)

private theorem ec20782_2128_1_441 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z), (ec20782_2128_1_118 X J ec_h1 fun (a : @Sigma J (ec20782_2128_1_70 X J)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ @Eq (@Sigma J (ec20782_2128_1_70 X J)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma J (ec20782_2128_1_70 X J)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) (ec20782_2128_1_118 X J ec_h1) b (ec20782_2128_1_439 X J ec_h1 b)) a) → (ec20782_2128_1_118 X J ec_h1 fun (a : @Sigma J (ec20782_2128_1_70 X J)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ @Eq P (ec20782_2128_1_89 P ec_h0 X Z J f F x (@Sigma.fst J (ec20782_2128_1_123 X J) a) (@Sigma.snd J (ec20782_2128_1_123 X J) a)) (ec20782_2128_1_93 P ec_h0 X Z J ec_h1 f F x (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_161 X J ec_h1) b) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_161 X J ec_h1) b))) → @Eq P (@Finset.sum J P (ec20782_2128_1_39 P ec_h0) (@Finset.univ J ec_h1) (ec20782_2128_1_88 P ec_h0 X Z J f F x)) (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) P (ec20782_2128_1_39 P ec_h0) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_87 X J ec_h1)) (ec20782_2128_1_92 P ec_h0 X Z J ec_h1 f F x)) :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) ↦ ec20782_2128_1_440 P ec_h0 X Z J ec_h1 f F x (ec20782_2128_1_110 X J ec_h1)

private theorem ec20782_2128_1_442 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z), (ec20782_2128_1_118 X J ec_h1 fun (a : @Sigma J (ec20782_2128_1_70 X J)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_90 X J ec_h1)) ↦ @Eq P (ec20782_2128_1_89 P ec_h0 X Z J f F x (@Sigma.fst J (ec20782_2128_1_123 X J) a) (@Sigma.snd J (ec20782_2128_1_123 X J) a)) (ec20782_2128_1_93 P ec_h0 X Z J ec_h1 f F x (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_161 X J ec_h1) b) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_161 X J ec_h1) b))) → @Eq P (@Finset.sum J P (ec20782_2128_1_39 P ec_h0) (@Finset.univ J ec_h1) (ec20782_2128_1_88 P ec_h0 X Z J f F x)) (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) P (ec20782_2128_1_39 P ec_h0) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_2128_1_57 X J ec_h1)) (ec20782_2128_1_87 X J ec_h1)) (ec20782_2128_1_92 P ec_h0 X Z J ec_h1 f F x)) :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (ec_h1 : Fintype J) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) ↦ ec20782_2128_1_441 P ec_h0 X Z J ec_h1 f F x fun (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ @Eq.refl (@Sigma J (ec20782_2128_1_70 X J)) (ec20782_2128_1_73 X J c (ec20782_2128_1_69 X (ec20782_2128_1_56 X x1 (ec20782_2128_1_52 X x21 (ec20782_2128_1_42 X x221 x222))) ec20782_2128_1_83))

private theorem ec20782_2128_1_445 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (x y c d : P), @Eq P y (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) c d) → @Eq P (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) x y) (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) x c) d) :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_13 P ec_h0

private theorem ec20782_2128_1_446 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (x y a b : P), @Eq P x (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) a b) → @Eq P (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) x y) (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) a (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) b y)) :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_11 P ec_h0

private theorem ec20782_2128_1_447 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (x y a b c d : P), @Eq P x (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) a b) → @Eq P y (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) c d) → @Eq P a c → @Eq P b d → @Eq P x y :=
  fun (P : Type) (ec_h0 : CommSemiring P) ↦ ec20782_2128_1_5 P ec_h0

private theorem ec20782_2128_1_453 :
    ∀ (P : Type) (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X), @Eq P (ec20782_2128_1_452 P X f x1 x21 x221 x222) (ec20782_2128_1_452 P X f x1 x21 x221 x222) :=
  fun (P : Type) (X : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (f : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx X → P) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ @Eq.refl P (ec20782_2128_1_452 P X f x1 x21 x221 x222)

private theorem ec20782_2128_1_461 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X), @Eq P (ec20782_2128_1_457 P ec_h0 X Z J F x c x221 x222) (ec20782_2128_1_457 P ec_h0 X Z J F x c x221 x222) :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ @Eq.refl P (ec20782_2128_1_457 P ec_h0 X Z J F x c x221 x222)

private theorem ec20782_2128_1_466 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X), @Eq P (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) (ec20782_2128_1_459 P ec_h0 X Z J F x c x21 x221) (ec20782_2128_1_450 P X Z J F x c x222)) (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) (ec20782_2128_1_451 P X Z J F x c x21) (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) (ec20782_2128_1_449 P X Z J F x c x221) (ec20782_2128_1_450 P X Z J F x c x222))) :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_446 P ec_h0 (ec20782_2128_1_459 P ec_h0 X Z J F x c x21 x221) (ec20782_2128_1_450 P X Z J F x c x222) (ec20782_2128_1_451 P X Z J F x c x21) (ec20782_2128_1_449 P X Z J F x c x221) (@Eq.refl P (ec20782_2128_1_459 P ec_h0 X Z J F x c x21 x221))

private theorem ec20782_2128_1_467 :
    ∀ (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X), @Eq P (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) (ec20782_2128_1_464 P ec_h0 X Z J F x c x1 x21 x221) (ec20782_2128_1_450 P X Z J F x c x222)) (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) (ec20782_2128_1_448 P X Z J F x c x1) (@HMul.hMul P P P (@instHMul P (@Distrib.toMul P (@instDistribOfSemiring P (@CommSemiring.toSemiring P ec_h0)))) (ec20782_2128_1_459 P ec_h0 X Z J F x c x21 x221) (ec20782_2128_1_450 P X Z J F x c x222))) :=
  fun (P : Type) (ec_h0 : CommSemiring P) (X Z : OAI.NumberTheory.Transcendence.CurvePeriods.Shape) (J : Type) (F : J → OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Local X Z P) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx Z) (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_446 P ec_h0 (ec20782_2128_1_464 P ec_h0 X Z J F x c x1 x21 x221) (ec20782_2128_1_450 P X Z J F x c x222) (ec20782_2128_1_448 P X Z J F x c x1) (ec20782_2128_1_459 P ec_h0 X Z J F x c x21 x221) (ec20782_2128_1_446 P ec_h0 (ec20782_2128_1_458 P ec_h0 X Z J F x c x1 x21) (ec20782_2128_1_449 P X Z J F x c x221) (ec20782_2128_1_448 P X Z J F x c x1) (ec20782_2128_1_451 P X Z J F x c x21) (@Eq.refl P (ec20782_2128_1_458 P ec_h0 X Z J F x c x1 x21)))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem res_broadcast {P : Type} [CommSemiring P] {X Z : Shape} {J : Type} [Fintype J]
    {f : X.Idx → P} {g : J → Z.Idx → P}
    (φ : ℂ →+* P) (h : ∀ j, Res f (g j)) :
    Res (tmul f (φ ∘ broadcast J)) (∑ j, g j) := by
  classical
  choose F hF using h
  let q : (X.prod (mesh Unit J J J)).Local Z P := .mk
    (fun i ↦ (F i.2.2).w i.1)
    (fun i ↦ (F i.2.2).a i.1)
    (fun i k ↦ if i.2.1 = i.2.2.1 ∧ i.2.1 = i.2.2.2 then (F i.2.1).b i.1 k else 0)
    (fun i ↦ (F i.2).c i.1)
  refine ⟨q, funext fun x ↦ ?_⟩
  simp only [hF, Finset.sum_apply, act, tmul, split, Equiv.coe_fn_mk, Local.kernel, q,
    Local.w_mk, Local.a_mk, Local.b_mk, Local.c_mk, broadcast, Function.comp_apply, meshTensor,
    map_meshTensorOver]
  simp only [meshTensorOver]
  exact (by rename_i ec_h0 ec_h1; exact (ec20782_2128_1_442 P ec_h0 X Z J ec_h1 f F x fun (c : J) (x1 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W X) (x21 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A X) (x221 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B X) (x222 : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C X) ↦ ec20782_2128_1_447 P ec_h0 (ec20782_2128_1_454 P ec_h0 X f x1 x21 x221 x222 (ec20782_2128_1_465 P ec_h0 X Z J F x c x1 x21 x221 x222)) (ec20782_2128_1_456 P ec_h0 X f x1 x21 x221 x222 (ec20782_2128_1_465 P ec_h0 X Z J F x c x1 x21 x221 x222)) (ec20782_2128_1_460 P ec_h0 X Z J f F x c x1 x21 x221 x222) (ec20782_2128_1_463 P ec_h0 X Z J F x c x21 x221 x222) (ec20782_2128_1_462 P ec_h0 X Z J f F x c x1 x21 x221 x222) (ec20782_2128_1_463 P ec_h0 X Z J F x c x21 x221 x222) (ec20782_2128_1_445 P ec_h0 (ec20782_2128_1_452 P X f x1 x21 x221 x222) (ec20782_2128_1_465 P ec_h0 X Z J F x c x1 x21 x221 x222) (ec20782_2128_1_448 P X Z J F x c x1) (ec20782_2128_1_463 P ec_h0 X Z J F x c x21 x221 x222) (ec20782_2128_1_467 P ec_h0 X Z J F x c x1 x21 x221 x222)) (ec20782_2128_1_445 P ec_h0 (ec20782_2128_1_455 P ec_h0 X f x1 x21 x221 x222) (ec20782_2128_1_465 P ec_h0 X Z J F x c x1 x21 x221 x222) (ec20782_2128_1_448 P X Z J F x c x1) (ec20782_2128_1_463 P ec_h0 X Z J F x c x21 x221 x222) (ec20782_2128_1_467 P ec_h0 X Z J F x c x1 x21 x221 x222)) (ec20782_2128_1_447 P ec_h0 (ec20782_2128_1_460 P ec_h0 X Z J f F x c x1 x21 x221 x222) (ec20782_2128_1_462 P ec_h0 X Z J f F x c x1 x21 x221 x222) (ec20782_2128_1_452 P X f x1 x21 x221 x222) (ec20782_2128_1_448 P X Z J F x c x1) (ec20782_2128_1_455 P ec_h0 X f x1 x21 x221 x222) (ec20782_2128_1_448 P X Z J F x c x1) (@Eq.refl P (ec20782_2128_1_460 P ec_h0 X Z J f F x c x1 x21 x221 x222)) (@Eq.refl P (ec20782_2128_1_462 P ec_h0 X Z J f F x c x1 x21 x221 x222)) (OAI.NumberTheory.Transcendence.Shared.Einstein.collapseCheck P (ec20782_2128_1_452 P X f x1 x21 x221 x222) (ec20782_2128_1_455 P ec_h0 X f x1 x21 x221 x222) (ec20782_2128_1_452 P X f x1 x21 x221 x222) (ec20782_2128_1_453 P X f x1 x21 x221 x222) (@OAI.NumberTheory.Transcendence.Shared.Einstein.collapseR P ec_h0 (ec20782_2128_1_452 P X f x1 x21 x221 x222) (ec20782_2128_1_444 P ec_h0) (ec20782_2128_1_452 P X f x1 x21 x221 x222) (ec20782_2128_1_453 P X f x1 x21 x221 x222) (@Eq.refl P (ec20782_2128_1_444 P ec_h0)))) (@Eq.refl P (ec20782_2128_1_448 P X Z J F x c x1))) (ec20782_2128_1_447 P ec_h0 (ec20782_2128_1_463 P ec_h0 X Z J F x c x21 x221 x222) (ec20782_2128_1_463 P ec_h0 X Z J F x c x21 x221 x222) (ec20782_2128_1_451 P X Z J F x c x21) (ec20782_2128_1_457 P ec_h0 X Z J F x c x221 x222) (ec20782_2128_1_451 P X Z J F x c x21) (ec20782_2128_1_457 P ec_h0 X Z J F x c x221 x222) (ec20782_2128_1_466 P ec_h0 X Z J F x c x21 x221 x222) (ec20782_2128_1_466 P ec_h0 X Z J F x c x21 x221 x222) (@Eq.refl P (ec20782_2128_1_451 P X Z J F x c x21)) (ec20782_2128_1_447 P ec_h0 (ec20782_2128_1_457 P ec_h0 X Z J F x c x221 x222) (ec20782_2128_1_457 P ec_h0 X Z J F x c x221 x222) (ec20782_2128_1_449 P X Z J F x c x221) (ec20782_2128_1_450 P X Z J F x c x222) (ec20782_2128_1_449 P X Z J F x c x221) (ec20782_2128_1_450 P X Z J F x c x222) (ec20782_2128_1_461 P ec_h0 X Z J F x c x221 x222) (ec20782_2128_1_461 P ec_h0 X Z J F x c x221 x222) (@Eq.refl P (ec20782_2128_1_449 P X Z J F x c x221)) (@Eq.refl P (ec20782_2128_1_450 P X Z J F x c x222))))))

/-! ## Resources -/

/-! ## Expand one term of the script -/

namespace Script
variable (S : Script t p Y s (Poly L)) (j : Rep L)

local notation "GIdx" => t.GateIdx p Y

local notation "fmt" => Format t p Y s
local notation "𝕡" => Poly L

section
variable (load : t.Pos → Matrix (K₀ p Y) (K₀ p Y) (Poly L))
  (mid : Call t p Y s → Matrix (Aft t p Y) (Fore t p Y) (Poly L))
  (out : Matrix (Rear t p Y) (Aft t p Y) (Poly L))

variable [NeZero (M p)]

private theorem ec20782_4384_1_7 :
    ∀ (L : Nat) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) a a :=
  fun (L : Nat) ↦ @Eq.refl (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)

private theorem ec20782_4384_1_77 :
    ∀ (L : Nat) (x y a b : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) x (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L))))) a b) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L))))) x y) (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L))))) (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L))))) a y) b) :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.splitRightLow (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L)

private theorem ec20782_4384_1_78 :
    ∀ (L : Nat) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) Unit (fun (x_1 : Unit) ↦ x) x :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.repAtom (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L)

private theorem ec20782_4384_1_79 :
    ∀ (L : Nat) (I : Type) [inst : Fintype I] (X : I → Type) (f : (i : I) → X i → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (x : I → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), (∀ (i : I), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) (X i) (f i) (x i)) → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) (@Sigma I X) (fun (p : @Sigma I X) ↦ f (@Sigma.fst I X p) (@Sigma.snd I X p)) (@Finset.sum I (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Semiring.toAddCommMonoid (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L))) (@Finset.univ I inst) fun (i : I) ↦ x i) :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.repSumUniv (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L)

private theorem ec20782_4384_1_80 :
    ∀ (L : Nat) (p : Prop) [inst : Decidable p] (X : Type) (f : X → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) X f x → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) (@Subtype X fun (_z : X) ↦ p) (fun (t : @Subtype X fun (_z : X) ↦ p) ↦ f (@Subtype.val X (fun (_z : X) ↦ p) t)) (@ite (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) p inst x (@OfNat.ofNat (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (nat_lit 0) (@Zero.toOfNat0 (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@MulZeroClass.toZero (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instMulZeroClassOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L))))))) :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.repGuard (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L)

private theorem ec20782_4384_1_81 :
    ∀ (L : Nat) (x y a b c d : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) x (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L))))) a b) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) y (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L))))) c d) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) a c → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) b d → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) x y :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.splitCheck (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L)

private theorem ec20782_4384_1_83 :
    ∀ (L : Nat) (X : Type) (f : X → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) X f x → ∀ (Y : Type) (g : Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (y : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) Y g y → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) (Prod X Y) (fun (p : Prod X Y) ↦ @HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L))))) (f (@Prod.fst X Y p)) (g (@Prod.snd X Y p))) (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L))))) x y) :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.repMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L)

private theorem ec20782_4384_1_84 :
    ∀ (L : Nat) (x y : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L))))) x y) (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L))))) y x) :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.swap (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L)

private theorem ec20782_4384_1_86 :
    ∀ (L : Nat) (f : Unit → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) Unit f x → ∀ (Y : Type) (g : Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (y : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) Y g y → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) (Prod Unit Y) (fun (p : Prod Unit Y) ↦ @HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L))))) (f (@Prod.fst Unit Y p)) (g (@Prod.snd Unit Y p))) (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L))))) x y) :=
  fun (L : Nat) ↦ ec20782_4384_1_83 L Unit

private theorem ec20782_4384_1_104 :
    ∀ (L : Nat), @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_98 L) (ec20782_4384_1_98 L) :=
  fun (L : Nat) ↦ ec20782_4384_1_7 L (ec20782_4384_1_98 L)

private theorem ec20782_4384_1_112 :
    ∀ (L : Nat), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) Unit (fun (x : Unit) ↦ ec20782_4384_1_100 L) (ec20782_4384_1_100 L) :=
  fun (L : Nat) ↦ ec20782_4384_1_78 L (ec20782_4384_1_100 L)

private theorem ec20782_4384_1_122 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (X : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y → Type) (f : (i : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) → X i → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), (∀ (i : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) (X i) (f i) (x i)) → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) X) (fun (p_1 : @Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) X) ↦ f (@Sigma.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) X p_1) (@Sigma.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) X p_1)) (@Finset.sum (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Semiring.toAddCommMonoid (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L))) (@Finset.univ (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (ec20782_4384_1_116 L t p Y ec_h0)) fun (i : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) ↦ x i) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) ↦ @ec20782_4384_1_79 L (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (ec20782_4384_1_116 L t p Y ec_h0)

private theorem ec20782_4384_1_179 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (ec_h1 : DecidableEq Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (mid : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (fun (p_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) ↦ ec20782_4384_1_132 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a) p_1) (@Sigma.snd (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a) p_1)) (@Finset.sum (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Semiring.toAddCommMonoid (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L))) (@Finset.univ (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_117 L t p Y ec_h0)) fun (i : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) ↦ ec20782_4384_1_131 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c i) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (ec_h1 : DecidableEq Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (mid : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) ↦ @ec20782_4384_1_79 L (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_117 L t p Y ec_h0) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a) (ec20782_4384_1_132 L t p Y ec_h0 s S j load mid out ec_h2 w a b c) (ec20782_4384_1_131 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c) fun (j_1 : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) ↦ ec20782_4384_1_83 L (ec20782_4384_1_46 L t p Y (ec20782_4384_1_154 L t p Y j_1)) (fun (p_1 : ec20782_4384_1_46 L t p Y (ec20782_4384_1_154 L t p Y j_1)) ↦ ec20782_4384_1_164 L t p Y ec_h0 s j load mid out ec_h2 b c j_1 (@ec20782_4384_1_35 L t p Y (ec20782_4384_1_165 L t p Y j_1) p_1) (@ec20782_4384_1_47 L t p Y (ec20782_4384_1_165 L t p Y j_1) p_1)) (@Finset.sum (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_66 L) (@Finset.univ (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (ec20782_4384_1_144 L t p Y ec_h0)) (ec20782_4384_1_163 L t p Y ec_h0 s j load mid out ec_h2 b c j_1)) (@ec20782_4384_1_79 L (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (ec20782_4384_1_144 L t p Y ec_h0) (ec20782_4384_1_154 L t p Y j_1) (ec20782_4384_1_164 L t p Y ec_h0 s j load mid out ec_h2 b c j_1) (ec20782_4384_1_163 L t p Y ec_h0 s j load mid out ec_h2 b c j_1) fun (j_2 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) ↦ ec20782_4384_1_83 L (ec20782_4384_1_39 L t p Y (ec20782_4384_1_166 L t p Y)) (fun (p_1 : ec20782_4384_1_39 L t p Y (ec20782_4384_1_166 L t p Y)) ↦ ec20782_4384_1_172 L t p Y ec_h0 s mid out ec_h2 b c j_2 (@ec20782_4384_1_34 L t p Y (ec20782_4384_1_176 L t p Y) p_1) (@ec20782_4384_1_37 L t p Y (ec20782_4384_1_176 L t p Y) p_1)) (ec20782_4384_1_123 L t p Y ec_h0 (ec20782_4384_1_171 L t p Y ec_h0 s mid out ec_h2 b c j_2)) (ec20782_4384_1_122 L t p Y ec_h0 (ec20782_4384_1_166 L t p Y) (ec20782_4384_1_172 L t p Y ec_h0 s mid out ec_h2 b c j_2) (ec20782_4384_1_171 L t p Y ec_h0 s mid out ec_h2 b c j_2) fun (j : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) ↦ ec20782_4384_1_86 L (fun (x : Unit) ↦ ec20782_4384_1_178 L t p Y ec_h0 s out ec_h2 c j) (ec20782_4384_1_178 L t p Y ec_h0 s out ec_h2 c j) (ec20782_4384_1_78 L (ec20782_4384_1_178 L t p Y ec_h0 s out ec_h2 c j)) Unit (fun (x : Unit) ↦ ec20782_4384_1_177 L t p Y ec_h0 s mid ec_h2 b j_2 j) (ec20782_4384_1_177 L t p Y ec_h0 s mid ec_h2 b j_2 j) (ec20782_4384_1_78 L (ec20782_4384_1_177 L t p Y ec_h0 s mid ec_h2 b j_2 j))) (@Subtype Unit (ec20782_4384_1_170 L t p Y j_1 j_2)) (fun (t_1 : @Subtype Unit (ec20782_4384_1_170 L t p Y j_1 j_2)) ↦ ec20782_4384_1_174 L t p Y j load j_1 j_2 (@Subtype.val Unit (ec20782_4384_1_170 L t p Y j_1 j_2) t_1)) (@ite (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_138 L t p (ec20782_4384_1_168 L t p Y j_2) (ec20782_4384_1_167 L t p Y j_1)) (ec20782_4384_1_175 L t p Y j_1 j_2) (ec20782_4384_1_173 L t p Y j load j_1 j_2) (@ec20782_4384_1_10 L (nat_lit 0) (@Zero.toOfNat0 (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@MulZeroClass.toZero (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instMulZeroClassOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@ec20782_4384_1_58 L ec20782_4384_1_3 (ec20782_4384_1_24 L))))))) (@ec20782_4384_1_80 L (ec20782_4384_1_138 L t p (ec20782_4384_1_168 L t p Y j_2) (ec20782_4384_1_167 L t p Y j_1)) (ec20782_4384_1_175 L t p Y j_1 j_2) Unit (ec20782_4384_1_174 L t p Y j load j_1 j_2) (ec20782_4384_1_173 L t p Y j load j_1 j_2) (ec20782_4384_1_78 L (ec20782_4384_1_173 L t p Y j load j_1 j_2)))) (Prod (@Subtype Unit (ec20782_4384_1_150 L t p Y ec_h0 s ec_h2 a j_1)) (Prod (@Subtype Unit (ec20782_4384_1_151 L t p Y ec_h0 s ec_h2 a j_1)) Unit)) (fun (p_1 : Prod (@Subtype Unit (ec20782_4384_1_150 L t p Y ec_h0 s ec_h2 a j_1)) (Prod (@Subtype Unit (ec20782_4384_1_151 L t p Y ec_h0 s ec_h2 a j_1)) Unit)) ↦ ec20782_4384_1_95 L (ec20782_4384_1_156 L t p Y ec_h0 s ec_h2 a j_1 (@Prod.fst (@Subtype Unit (ec20782_4384_1_150 L t p Y ec_h0 s ec_h2 a j_1)) (Prod (@Subtype Unit (ec20782_4384_1_151 L t p Y ec_h0 s ec_h2 a j_1)) Unit) p_1)) (ec20782_4384_1_162 L t p Y ec_h0 s S ec_h2 w a j_1 (@Prod.snd (@Subtype Unit (ec20782_4384_1_150 L t p Y ec_h0 s ec_h2 a j_1)) (Prod (@Subtype Unit (ec20782_4384_1_151 L t p Y ec_h0 s ec_h2 a j_1)) Unit) p_1))) (ec20782_4384_1_110 L (ec20782_4384_1_161 L t p Y ec_h0 ec_h1 s ec_h2 w a j_1) (ec20782_4384_1_160 L t p Y ec_h0 s S ec_h2 w a j_1)) (ec20782_4384_1_83 L (@Subtype Unit (ec20782_4384_1_150 L t p Y ec_h0 s ec_h2 a j_1)) (ec20782_4384_1_156 L t p Y ec_h0 s ec_h2 a j_1) (ec20782_4384_1_161 L t p Y ec_h0 ec_h1 s ec_h2 w a j_1) (@ec20782_4384_1_80 L (ec20782_4384_1_23 L p Y (ec20782_4384_1_143 L t p Y j_1) (ec20782_4384_1_146 L t p Y ec_h0 s ec_h2 a)) (ec20782_4384_1_159 L t p Y ec_h0 ec_h1 s ec_h2 w a j_1) Unit (ec20782_4384_1_101 L) (ec20782_4384_1_100 L) (ec20782_4384_1_112 L)) (Prod (@Subtype Unit (ec20782_4384_1_151 L t p Y ec_h0 s ec_h2 a j_1)) Unit) (ec20782_4384_1_162 L t p Y ec_h0 s S ec_h2 w a j_1) (ec20782_4384_1_160 L t p Y ec_h0 s S ec_h2 w a j_1) (ec20782_4384_1_83 L (@Subtype Unit (ec20782_4384_1_151 L t p Y ec_h0 s ec_h2 a j_1)) (ec20782_4384_1_157 L t p Y ec_h0 s ec_h2 a j_1) (ec20782_4384_1_158 L t p Y ec_h0 s ec_h2 w a j_1) (@ec20782_4384_1_80 L (ec20782_4384_1_29 L t p (ec20782_4384_1_148 L t p Y j_1) (ec20782_4384_1_94 L t p Y ec_h0 s ec_h2 a)) (ec20782_4384_1_155 L t p Y ec_h0 s ec_h2 w a j_1) Unit (ec20782_4384_1_101 L) (ec20782_4384_1_100 L) (ec20782_4384_1_112 L)) Unit (ec20782_4384_1_153 L t p Y ec_h0 s S ec_h2 w j_1) (ec20782_4384_1_152 L t p Y ec_h0 s S ec_h2 w j_1) (ec20782_4384_1_78 L (ec20782_4384_1_152 L t p Y ec_h0 s S ec_h2 w j_1))))

private theorem ec20782_4384_1_197 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (ec_h1 : DecidableEq Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (mid : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (Y_1 : Type) (g : Y_1 → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (y : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) Y_1 g y → ∀ (G : (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a) → Y_1 → Prop) → Prop) (F : (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) → OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) Y_1 G a_1) (B : (b : Y_1) → OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) Y_1 G b), (G fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b : Y_1) ↦ @Eq Y_1 (@OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.b (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) Y_1 G a_1 (F a_1)) b) → (G fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b : Y_1) ↦ @Eq (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) Y_1 G b (B b)) a_1) → (G fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b_1 : Y_1) ↦ @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_132 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_196 L t p Y ec_h0 s ec_h2 a) a_1) (@Sigma.snd (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_196 L t p Y ec_h0 s ec_h2 a) a_1)) (g b_1)) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Finset.sum (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_66 L) (@Finset.univ (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_117 L t p Y ec_h0)) (ec20782_4384_1_131 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c)) y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (ec_h1 : DecidableEq Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (mid : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.certify (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (fun (p_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) ↦ ec20782_4384_1_132 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_196 L t p Y ec_h0 s ec_h2 a) p_1) (@Sigma.snd (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_196 L t p Y ec_h0 s ec_h2 a) p_1)) (@Finset.sum (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_66 L) (@Finset.univ (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_117 L t p Y ec_h0)) (ec20782_4384_1_131 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c)) (ec20782_4384_1_179 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c)

private theorem ec20782_4384_1_198 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (ec_h1 : DecidableEq Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (mid : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (g : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (y : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) g y → ∀ (G : (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y) → Prop) → Prop) (F : (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) → OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) G a_1) (B : (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) → OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) G b), (G fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.b (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) G a_1 (F a_1)) b) → (G fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) G b (B b)) a_1) → (G fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_132 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_196 L t p Y ec_h0 s ec_h2 a) a_1) (@Sigma.snd (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_196 L t p Y ec_h0 s ec_h2 a) a_1)) (g b_1)) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Finset.sum (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_66 L) (@Finset.univ (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_117 L t p Y ec_h0)) (ec20782_4384_1_131 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c)) y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (ec_h1 : DecidableEq Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (mid : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) ↦ ec20782_4384_1_197 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y))

private theorem ec20782_4384_1_200 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (ec_h1 : DecidableEq Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (mid : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (y : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) (fun (p_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ ec20782_4384_1_130 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_199 L t p Y) p_1) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_199 L t p Y) p_1)) y → ∀ (G : (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y) → Prop) → Prop) (F : (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) → OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) G a_1) (B : (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) → OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) G b), (G fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.b (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) G a_1 (F a_1)) b) → (G fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) G b (B b)) a_1) → (G fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_132 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_196 L t p Y ec_h0 s ec_h2 a) a_1) (@Sigma.snd (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_196 L t p Y ec_h0 s ec_h2 a) a_1)) (ec20782_4384_1_130 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_199 L t p Y) b_1) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_199 L t p Y) b_1))) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Finset.sum (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_66 L) (@Finset.univ (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_117 L t p Y ec_h0)) (ec20782_4384_1_131 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c)) y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (ec_h1 : DecidableEq Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (mid : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) ↦ ec20782_4384_1_198 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c fun (p_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ ec20782_4384_1_130 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_199 L t p Y) p_1) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_199 L t p Y) p_1)

private theorem ec20782_4384_1_201 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (ec_h1 : DecidableEq Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (mid : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) (fun (p_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ ec20782_4384_1_130 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_199 L t p Y) p_1) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_199 L t p Y) p_1)) (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_66 L) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_90 L t)) (ec20782_4384_1_129 L t p Y ec_h0 s S j load mid out ec_h2 w a b c)) → ∀ (G : (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y) → Prop) → Prop) (F : (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) → OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) G a_1) (B : (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) → OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) G b), (G fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.b (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) G a_1 (F a_1)) b) → (G fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) G b (B b)) a_1) → (G fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_132 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_196 L t p Y ec_h0 s ec_h2 a) a_1) (@Sigma.snd (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_196 L t p Y ec_h0 s ec_h2 a) a_1)) (ec20782_4384_1_130 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_199 L t p Y) b_1) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_199 L t p Y) b_1))) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Finset.sum (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_66 L) (@Finset.univ (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_117 L t p Y ec_h0)) (ec20782_4384_1_131 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c)) (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_66 L) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_90 L t)) (ec20782_4384_1_129 L t p Y ec_h0 s S j load mid out ec_h2 w a b c)) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (ec_h1 : DecidableEq Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (mid : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) ↦ ec20782_4384_1_200 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_66 L) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_90 L t)) (ec20782_4384_1_129 L t p Y ec_h0 s S j load mid out ec_h2 w a b c))

private theorem ec20782_4384_1_226 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (ec_h1 : DecidableEq Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (mid : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (G : (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y) → Prop) → Prop) (F : (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) → OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) G a_1) (B : (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) → OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) G b), (G fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.b (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) G a_1 (F a_1)) b) → (G fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) G b (B b)) a_1) → (G fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_132 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_196 L t p Y ec_h0 s ec_h2 a) a_1) (@Sigma.snd (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_196 L t p Y ec_h0 s ec_h2 a) a_1)) (ec20782_4384_1_130 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_199 L t p Y) b_1) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_199 L t p Y) b_1))) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Finset.sum (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_66 L) (@Finset.univ (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_117 L t p Y ec_h0)) (ec20782_4384_1_131 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c)) (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_66 L) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_90 L t)) (ec20782_4384_1_129 L t p Y ec_h0 s S j load mid out ec_h2 w a b c)) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (ec_h1 : DecidableEq Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (mid : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) ↦ ec20782_4384_1_201 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c (@ec20782_4384_1_79 L (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_90 L t) (ec20782_4384_1_93 L t p Y) (ec20782_4384_1_130 L t p Y ec_h0 s S j load mid out ec_h2 w a b c) (ec20782_4384_1_129 L t p Y ec_h0 s S j load mid out ec_h2 w a b c) fun (v : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) ↦ @ec20782_4384_1_79 L (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (ec20782_4384_1_76 L p Y ec_h0) (ec20782_4384_1_89 L t p Y) (fun (k : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (p_1 : ec20782_4384_1_39 L t p Y (ec20782_4384_1_202 L t p Y)) ↦ ec20782_4384_1_95 L (ec20782_4384_1_95 L (ec20782_4384_1_95 L (ec20782_4384_1_209 L t p Y ec_h0 s S ec_h2 w v (@Prod.fst Unit Unit (@Prod.fst (Prod Unit Unit) Unit (@Prod.fst (Prod (Prod Unit Unit) Unit) Unit (@ec20782_4384_1_37 L t p Y (ec20782_4384_1_210 L t p Y) p_1))))) (ec20782_4384_1_207 L t p Y ec_h0 s j load ec_h2 a v k (ec20782_4384_1_204 L t p Y ec_h0 s ec_h2 a))) (mid b (@ec20782_4384_1_34 L t p Y (ec20782_4384_1_210 L t p Y) p_1) (ec20782_4384_1_203 L t p Y k (ec20782_4384_1_205 L t p Y ec_h0 s ec_h2 a v)))) (ec20782_4384_1_206 L t p Y ec_h0 s out ec_h2 c (@ec20782_4384_1_34 L t p Y (ec20782_4384_1_210 L t p Y) p_1))) (fun (k : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) ↦ ec20782_4384_1_123 L t p Y ec_h0 fun (y : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) ↦ ec20782_4384_1_92 L (ec20782_4384_1_92 L (ec20782_4384_1_92 L (ec20782_4384_1_208 L t p Y ec_h0 s S ec_h2 w v) (ec20782_4384_1_207 L t p Y ec_h0 s j load ec_h2 a v k (ec20782_4384_1_204 L t p Y ec_h0 s ec_h2 a))) (mid b y (ec20782_4384_1_203 L t p Y k (ec20782_4384_1_205 L t p Y ec_h0 s ec_h2 a v)))) (ec20782_4384_1_206 L t p Y ec_h0 s out ec_h2 c y)) fun (k : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) ↦ ec20782_4384_1_122 L t p Y ec_h0 (ec20782_4384_1_202 L t p Y) (fun (y : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (p_1 : Prod (Prod (Prod Unit Unit) Unit) Unit) ↦ ec20782_4384_1_95 L (ec20782_4384_1_95 L (ec20782_4384_1_218 L t p Y ec_h0 s S j load ec_h2 w a v k (@Prod.fst (Prod Unit Unit) Unit (@Prod.fst (Prod (Prod Unit Unit) Unit) Unit p_1))) (mid b y (ec20782_4384_1_214 L t p Y ec_h0 s ec_h2 a v k))) (ec20782_4384_1_211 L t p Y ec_h0 s out ec_h2 c y)) (fun (y : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) ↦ ec20782_4384_1_92 L (ec20782_4384_1_92 L (ec20782_4384_1_217 L t p Y ec_h0 s S j load ec_h2 w a v k) (mid b y (ec20782_4384_1_214 L t p Y ec_h0 s ec_h2 a v k))) (ec20782_4384_1_211 L t p Y ec_h0 s out ec_h2 c y)) fun (y : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) ↦ ec20782_4384_1_83 L (Prod (Prod Unit Unit) Unit) (fun (p_1 : Prod (Prod Unit Unit) Unit) ↦ ec20782_4384_1_95 L (ec20782_4384_1_224 L t p Y ec_h0 s S j load ec_h2 w a v k (@Prod.fst (Prod Unit Unit) Unit p_1)) (ec20782_4384_1_223 L t p Y ec_h0 s mid ec_h2 a b v k y (@Prod.snd (Prod Unit Unit) Unit p_1))) (ec20782_4384_1_92 L (ec20782_4384_1_225 L t p Y ec_h0 s S j load ec_h2 w a v k) (ec20782_4384_1_222 L t p Y ec_h0 s mid ec_h2 a b v k y)) (ec20782_4384_1_83 L (Prod Unit Unit) (ec20782_4384_1_224 L t p Y ec_h0 s S j load ec_h2 w a v k) (ec20782_4384_1_225 L t p Y ec_h0 s S j load ec_h2 w a v k) (ec20782_4384_1_86 L (ec20782_4384_1_213 L t p Y ec_h0 s S ec_h2 w v) (ec20782_4384_1_220 L t p Y ec_h0 s S ec_h2 w v) (ec20782_4384_1_78 L (ec20782_4384_1_220 L t p Y ec_h0 s S ec_h2 w v)) Unit (ec20782_4384_1_216 L t p Y ec_h0 s j load ec_h2 a v k) (ec20782_4384_1_221 L t p Y ec_h0 s j load ec_h2 a v k) (ec20782_4384_1_78 L (ec20782_4384_1_221 L t p Y ec_h0 s j load ec_h2 a v k))) Unit (ec20782_4384_1_223 L t p Y ec_h0 s mid ec_h2 a b v k y) (ec20782_4384_1_222 L t p Y ec_h0 s mid ec_h2 a b v k y) (ec20782_4384_1_78 L (ec20782_4384_1_222 L t p Y ec_h0 s mid ec_h2 a b v k y))) Unit (fun (x : Unit) ↦ ec20782_4384_1_219 L t p Y ec_h0 s out ec_h2 c y) (ec20782_4384_1_219 L t p Y ec_h0 s out ec_h2 c y) (ec20782_4384_1_78 L (ec20782_4384_1_219 L t p Y ec_h0 s out ec_h2 c y)))

private theorem ec20782_4384_1_227 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (ec_h1 : DecidableEq Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (mid : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (F : (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) → OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a) a_1) (B : (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) → OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a) b), (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.b (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a) a_1 (F a_1)) b) → (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a) b (B b)) a_1) → (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_132 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_196 L t p Y ec_h0 s ec_h2 a) a_1) (@Sigma.snd (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_196 L t p Y ec_h0 s ec_h2 a) a_1)) (ec20782_4384_1_130 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_199 L t p Y) b_1) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_199 L t p Y) b_1))) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Finset.sum (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_66 L) (@Finset.univ (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_117 L t p Y ec_h0)) (ec20782_4384_1_131 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c)) (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_66 L) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_90 L t)) (ec20782_4384_1_129 L t p Y ec_h0 s S j load mid out ec_h2 w a b c)) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (ec_h1 : DecidableEq Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (mid : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) ↦ ec20782_4384_1_226 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a)

private theorem ec20782_4384_1_396 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (ec_h1 : DecidableEq Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (mid : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (B : (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) → OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a) b), (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.b (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a) a_1 (ec20782_4384_1_395 L t p Y ec_h0 s ec_h2 a a_1)) b) → (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a) b (B b)) a_1) → (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_132 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_196 L t p Y ec_h0 s ec_h2 a) a_1) (@Sigma.snd (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_196 L t p Y ec_h0 s ec_h2 a) a_1)) (ec20782_4384_1_130 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_199 L t p Y) b_1) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_199 L t p Y) b_1))) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Finset.sum (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_66 L) (@Finset.univ (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_117 L t p Y ec_h0)) (ec20782_4384_1_131 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c)) (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_66 L) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_90 L t)) (ec20782_4384_1_129 L t p Y ec_h0 s S j load mid out ec_h2 w a b c)) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (ec_h1 : DecidableEq Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (mid : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) ↦ ec20782_4384_1_227 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c (ec20782_4384_1_395 L t p Y ec_h0 s ec_h2 a)

private theorem ec20782_4384_1_397 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (ec_h1 : DecidableEq Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (mid : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)), (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.b (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a) a_1 (ec20782_4384_1_395 L t p Y ec_h0 s ec_h2 a a_1)) b) → (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a) b (ec20782_4384_1_195 L t p Y ec_h0 s ec_h2 a b)) a_1) → (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_132 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_196 L t p Y ec_h0 s ec_h2 a) a_1) (@Sigma.snd (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_196 L t p Y ec_h0 s ec_h2 a) a_1)) (ec20782_4384_1_130 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_199 L t p Y) b_1) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_199 L t p Y) b_1))) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Finset.sum (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_66 L) (@Finset.univ (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_117 L t p Y ec_h0)) (ec20782_4384_1_131 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c)) (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_66 L) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_90 L t)) (ec20782_4384_1_129 L t p Y ec_h0 s S j load mid out ec_h2 w a b c)) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (ec_h1 : DecidableEq Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (mid : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) ↦ ec20782_4384_1_396 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c (ec20782_4384_1_195 L t p Y ec_h0 s ec_h2 a)

private theorem ec20782_4384_1_398 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (ec_h1 : DecidableEq Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (mid : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)), (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a) b (ec20782_4384_1_195 L t p Y ec_h0 s ec_h2 a b)) a_1) → (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_132 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_196 L t p Y ec_h0 s ec_h2 a) a_1) (@Sigma.snd (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_196 L t p Y ec_h0 s ec_h2 a) a_1)) (ec20782_4384_1_130 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_199 L t p Y) b_1) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_199 L t p Y) b_1))) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Finset.sum (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_66 L) (@Finset.univ (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_117 L t p Y ec_h0)) (ec20782_4384_1_131 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c)) (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_66 L) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_90 L t)) (ec20782_4384_1_129 L t p Y ec_h0 s S j load mid out ec_h2 w a b c)) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (ec_h1 : DecidableEq Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (mid : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) ↦ ec20782_4384_1_397 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c fun (j22 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (j1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (j1_1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (j211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (j212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (j22_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) ↦ @Eq.refl (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) (ec20782_4384_1_96 L t p Y j22 (ec20782_4384_1_91 L t p Y j1 (ec20782_4384_1_85 L t p Y (ec20782_4384_1_62 L t p Y j1_1 (ec20782_4384_1_56 L t p (ec20782_4384_1_42 L t p j211 j212) j22_1)) ec20782_4384_1_87)))

private theorem ec20782_4384_1_409 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (ec_h1 : DecidableEq Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (mid : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)), (ec20782_4384_1_133 L t p Y ec_h0 s ec_h2 a fun (a_1 : @Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (b_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_93 L t p Y)) ↦ @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_132 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_196 L t p Y ec_h0 s ec_h2 a) a_1) (@Sigma.snd (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_196 L t p Y ec_h0 s ec_h2 a) a_1)) (ec20782_4384_1_130 L t p Y ec_h0 s S j load mid out ec_h2 w a b c (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_199 L t p Y) b_1) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_199 L t p Y) b_1))) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Finset.sum (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_66 L) (@Finset.univ (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_117 L t p Y ec_h0)) (ec20782_4384_1_131 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c)) (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_66 L) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (ec20782_4384_1_90 L t)) (ec20782_4384_1_129 L t p Y ec_h0 s S j load mid out ec_h2 w a b c)) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (ec_h1 : DecidableEq Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (mid : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Fore L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) ↦ ec20782_4384_1_398 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c fun (j22 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (j1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (j1_1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (j211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (j212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (j22_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) ↦ @Eq.refl (@Sigma (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p)) (ec20782_4384_1_126 L t p Y ec_h0 s ec_h2 a)) (ec20782_4384_1_127 L t p Y ec_h0 s ec_h2 a (ec20782_4384_1_403 L t p Y ec_h0 s ec_h2 a j22) (@Prod.mk (ec20782_4384_1_46 L t p Y (ec20782_4384_1_407 L t p Y ec_h0 s ec_h2 a j22)) (Prod (@Subtype Unit (ec20782_4384_1_405 L t p Y ec_h0 s ec_h2 a j22)) (Prod (@Subtype Unit (ec20782_4384_1_406 L t p Y ec_h0 s ec_h2 a j22)) Unit)) (@ec20782_4384_1_36 L t p Y (ec20782_4384_1_407 L t p Y ec_h0 s ec_h2 a j22) (ec20782_4384_1_402 L t p Y ec_h0 s ec_h2 a j22 j1) (@ec20782_4384_1_73 L t p Y (@Subtype Unit (ec20782_4384_1_408 L t p Y ec_h0 s ec_h2 a j22 j1)) (ec20782_4384_1_69 L t p Y (ec20782_4384_1_62 L t p Y j1_1 (ec20782_4384_1_56 L t p (ec20782_4384_1_42 L t p j211 j212) j22_1)) ec20782_4384_1_21) (@Subtype.mk Unit (ec20782_4384_1_408 L t p Y ec_h0 s ec_h2 a j22 j1) Unit.unit (@ec20782_4384_1_53 L t p (ec20782_4384_1_401 L t p Y ec_h0 s ec_h2 a j22) (ec20782_4384_1_401 L t p Y ec_h0 s ec_h2 a j22) (ec20782_4384_1_128 L t p Y ec_h0 s ec_h2 a) (ec20782_4384_1_19 L t j22))))) (@Prod.mk (@Subtype Unit (ec20782_4384_1_405 L t p Y ec_h0 s ec_h2 a j22)) (Prod (@Subtype Unit (ec20782_4384_1_406 L t p Y ec_h0 s ec_h2 a j22)) Unit) (@Subtype.mk Unit (ec20782_4384_1_405 L t p Y ec_h0 s ec_h2 a j22) Unit.unit (ec20782_4384_1_114 L t p Y ec_h0 s ec_h2 a)) (@Prod.mk (@Subtype Unit (ec20782_4384_1_406 L t p Y ec_h0 s ec_h2 a j22)) Unit (@Subtype.mk Unit (ec20782_4384_1_406 L t p Y ec_h0 s ec_h2 a j22) Unit.unit (ec20782_4384_1_125 L t p Y ec_h0 s ec_h2 a)) Unit.unit))))

private theorem ec20782_4384_1_420 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (j1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (j211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (j212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (j22 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L), @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_419 L t p Y ec_h0 s out ec_h2 c j1 j211 j212 j22) (ec20782_4384_1_419 L t p Y ec_h0 s out ec_h2 c j1 j211 j212 j22) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h2 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h2)) (j1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (j211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (j212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (j22 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) ↦ ec20782_4384_1_7 L (ec20782_4384_1_419 L t p Y ec_h0 s out ec_h2 c j1 j211 j212 j22)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem expansion (w a b c) :
    S.output j load mid out (w, a, b, c) =
      ∑ v, ∑ k, ∑ y, S.send v w.2 * source load a k (v j).1 *
        mid b y (k, a.2.2, v) * out (rear c) y := by
  simp only [output, exportTensor, Matrix.mul_apply, localAt, Matrix.blockDiagonal_apply,
    feed, front, Matrix.kroneckerMap_apply, Matrix.one_apply, source, whereAt]
  exact (by rename_i ec_h0 ec_h1 ec_h2; exact (ec20782_4384_1_409 L t p Y ec_h0 ec_h1 s S j load mid out ec_h2 w a b c fun (j22 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (j1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (j1_1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (j211 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (j212 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (j22_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) ↦ ec20782_4384_1_81 L (ec20782_4384_1_95 L (ec20782_4384_1_432 L t p Y ec_h0 s j load mid out ec_h2 a b c j22 j1 j1_1 j211 j212 j22_1) (ec20782_4384_1_417 L t p Y ec_h0 s S ec_h2 w j22)) (ec20782_4384_1_95 L (ec20782_4384_1_431 L t p Y ec_h0 s S j load mid ec_h2 w a b j22 j1 j1_1 j211 j212 j22_1) (ec20782_4384_1_419 L t p Y ec_h0 s out ec_h2 c j1_1 j211 j212 j22_1)) (ec20782_4384_1_430 L t p Y ec_h0 s mid out ec_h2 a b c j22 j1 j1_1 j211 j212 j22_1) (ec20782_4384_1_426 L t p Y ec_h0 s S j load ec_h2 w a j22 j1) (ec20782_4384_1_428 L t p Y ec_h0 s mid out ec_h2 a b c j22 j1 j1_1 j211 j212 j22_1) (ec20782_4384_1_425 L t p Y ec_h0 s S j load ec_h2 w a j22 j1) (@OAI.NumberTheory.Transcendence.Shared.Einstein.splitBoth (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) (ec20782_4384_1_432 L t p Y ec_h0 s j load mid out ec_h2 a b c j22 j1 j1_1 j211 j212 j22_1) (ec20782_4384_1_417 L t p Y ec_h0 s S ec_h2 w j22) (ec20782_4384_1_427 L t p Y ec_h0 s mid out ec_h2 a b c j22 j1 j1_1 j211 j212 j22_1) (ec20782_4384_1_418 L t p Y ec_h0 s j load ec_h2 a j22 j1) (ec20782_4384_1_124 L) (ec20782_4384_1_414 L t p Y ec_h0 s S ec_h2 w j22) (ec20782_4384_1_7 L (ec20782_4384_1_432 L t p Y ec_h0 s j load mid out ec_h2 a b c j22 j1 j1_1 j211 j212 j22_1)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.splitLeftLow (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) (ec20782_4384_1_98 L) (ec20782_4384_1_416 L t p Y ec_h0 s S ec_h2 w j22) (ec20782_4384_1_98 L) (ec20782_4384_1_414 L t p Y ec_h0 s S ec_h2 w j22) (ec20782_4384_1_7 L (ec20782_4384_1_416 L t p Y ec_h0 s S ec_h2 w j22)))) (ec20782_4384_1_77 L (ec20782_4384_1_431 L t p Y ec_h0 s S j load mid ec_h2 w a b j22 j1 j1_1 j211 j212 j22_1) (ec20782_4384_1_419 L t p Y ec_h0 s out ec_h2 c j1_1 j211 j212 j22_1) (ec20782_4384_1_423 L t p Y ec_h0 s mid ec_h2 a b j22 j1 j1_1 j211 j212 j22_1) (ec20782_4384_1_425 L t p Y ec_h0 s S j load ec_h2 w a j22 j1) (ec20782_4384_1_84 L (ec20782_4384_1_425 L t p Y ec_h0 s S j load ec_h2 w a j22 j1) (ec20782_4384_1_423 L t p Y ec_h0 s mid ec_h2 a b j22 j1 j1_1 j211 j212 j22_1))) (ec20782_4384_1_81 L (ec20782_4384_1_430 L t p Y ec_h0 s mid out ec_h2 a b c j22 j1 j1_1 j211 j212 j22_1) (ec20782_4384_1_428 L t p Y ec_h0 s mid out ec_h2 a b c j22 j1 j1_1 j211 j212 j22_1) (ec20782_4384_1_422 L t p Y ec_h0 s out ec_h2 c j1_1 j211 j212 j22_1) (ec20782_4384_1_424 L t p Y ec_h0 s mid ec_h2 a b j22 j1 j1_1 j211 j212 j22_1) (ec20782_4384_1_419 L t p Y ec_h0 s out ec_h2 c j1_1 j211 j212 j22_1) (ec20782_4384_1_423 L t p Y ec_h0 s mid ec_h2 a b j22 j1 j1_1 j211 j212 j22_1) (ec20782_4384_1_77 L (ec20782_4384_1_427 L t p Y ec_h0 s mid out ec_h2 a b c j22 j1 j1_1 j211 j212 j22_1) (ec20782_4384_1_124 L) (ec20782_4384_1_419 L t p Y ec_h0 s out ec_h2 c j1_1 j211 j212 j22_1) (ec20782_4384_1_424 L t p Y ec_h0 s mid ec_h2 a b j22 j1 j1_1 j211 j212 j22_1) (ec20782_4384_1_7 L (ec20782_4384_1_427 L t p Y ec_h0 s mid out ec_h2 a b c j22 j1 j1_1 j211 j212 j22_1))) (ec20782_4384_1_84 L (ec20782_4384_1_423 L t p Y ec_h0 s mid ec_h2 a b j22 j1 j1_1 j211 j212 j22_1) (ec20782_4384_1_419 L t p Y ec_h0 s out ec_h2 c j1_1 j211 j212 j22_1)) (OAI.NumberTheory.Transcendence.Shared.Einstein.collapseCheck (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_422 L t p Y ec_h0 s out ec_h2 c j1_1 j211 j212 j22_1) (ec20782_4384_1_419 L t p Y ec_h0 s out ec_h2 c j1_1 j211 j212 j22_1) (ec20782_4384_1_419 L t p Y ec_h0 s out ec_h2 c j1_1 j211 j212 j22_1) (@OAI.NumberTheory.Transcendence.Shared.Einstein.collapseR (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) (ec20782_4384_1_419 L t p Y ec_h0 s out ec_h2 c j1_1 j211 j212 j22_1) (ec20782_4384_1_124 L) (ec20782_4384_1_419 L t p Y ec_h0 s out ec_h2 c j1_1 j211 j212 j22_1) (ec20782_4384_1_420 L t p Y ec_h0 s out ec_h2 c j1_1 j211 j212 j22_1) (@OAI.NumberTheory.Transcendence.Shared.Einstein.collapseL (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_4384_1_75 L) (ec20782_4384_1_98 L) (ec20782_4384_1_98 L) (ec20782_4384_1_98 L) (ec20782_4384_1_104 L) (ec20782_4384_1_104 L))) (ec20782_4384_1_420 L t p Y ec_h0 s out ec_h2 c j1_1 j211 j212 j22_1)) (ec20782_4384_1_7 L (ec20782_4384_1_424 L t p Y ec_h0 s mid ec_h2 a b j22 j1 j1_1 j211 j212 j22_1))) (ec20782_4384_1_81 L (ec20782_4384_1_426 L t p Y ec_h0 s S j load ec_h2 w a j22 j1) (ec20782_4384_1_425 L t p Y ec_h0 s S j load ec_h2 w a j22 j1) (ec20782_4384_1_418 L t p Y ec_h0 s j load ec_h2 a j22 j1) (ec20782_4384_1_414 L t p Y ec_h0 s S ec_h2 w j22) (ec20782_4384_1_418 L t p Y ec_h0 s j load ec_h2 a j22 j1) (ec20782_4384_1_413 L t p Y ec_h0 s S ec_h2 w j22) (ec20782_4384_1_7 L (ec20782_4384_1_426 L t p Y ec_h0 s S j load ec_h2 w a j22 j1)) (ec20782_4384_1_84 L (ec20782_4384_1_413 L t p Y ec_h0 s S ec_h2 w j22) (ec20782_4384_1_418 L t p Y ec_h0 s j load ec_h2 a j22 j1)) (ec20782_4384_1_7 L (ec20782_4384_1_418 L t p Y ec_h0 s j load ec_h2 a j22 j1)) (ec20782_4384_1_7 L (ec20782_4384_1_414 L t p Y ec_h0 s S ec_h2 w j22)))))

theorem expose_symm (σ : t.Track × t.Rest L) :
    (t.expose j).symm σ j = σ.1 := by
  exact congrArg Prod.fst ((t.expose j).apply_symm_apply σ)

/-- Expansion with the active track singled out. -/
theorem expansion' (w a b c) :
    S.output j load mid out (w, a, b, c) =
      ∑ σ : t.Track × t.Rest L, ∑ k, ∑ y,
        S.send ((t.expose j).symm σ) w.2 * source load a k σ.1.1 *
        mid b y (k, a.2.2, (t.expose j).symm σ) * out (rear c) y := by
  rw [expansion, ← (t.expose j).symm.sum_comp]
  simp only [expose_symm]

private theorem ec20782_6214_1_1 :
    ∀ (L : Nat) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) a a :=
  fun (L : Nat) ↦ @Eq.refl (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)

private theorem ec20782_6214_1_138 :
    ∀ (L : Nat) (p : Prop) [inst : Decidable p] (X : Type) (f : X → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) X f x → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (@Subtype X fun (_z : X) ↦ p) (fun (t : @Subtype X fun (_z : X) ↦ p) ↦ f (@Subtype.val X (fun (_z : X) ↦ p) t)) (@ite (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) p inst x (@OfNat.ofNat (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (nat_lit 0) (@Zero.toOfNat0 (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@MulZeroClass.toZero (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instMulZeroClassOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))))) :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.repGuard (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L)

private theorem ec20782_6214_1_139 :
    ∀ (L : Nat) (x y a b c d : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) x (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) a b) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) y (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) c d) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) a c → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) b d → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) x y :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.splitCheck (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L)

private theorem ec20782_6214_1_141 :
    ∀ (L : Nat) (X : Type) (f : X → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) X f x → ∀ (Y : Type) (g : Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (y : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) Y g y → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (Prod X Y) (fun (p : Prod X Y) ↦ @HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) (f (@Prod.fst X Y p)) (g (@Prod.snd X Y p))) (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) x y) :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.repMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L)

private theorem ec20782_6214_1_143 :
    ∀ (L : Nat) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) Unit (fun (x_1 : Unit) ↦ x) x :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.repAtom (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L)

private theorem ec20782_6214_1_144 :
    ∀ (L : Nat) (I : Type) [inst : Fintype I] (X : I → Type) (f : (i : I) → X i → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (x : I → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), (∀ (i : I), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (X i) (f i) (x i)) → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (@Sigma I X) (fun (p : @Sigma I X) ↦ f (@Sigma.fst I X p) (@Sigma.snd I X p)) (@Finset.sum I (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Semiring.toAddCommMonoid (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))) (@Finset.univ I inst) fun (i : I) ↦ x i) :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.repSumUniv (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L)

private theorem ec20782_6214_1_145 :
    ∀ (L : Nat) (x y a b : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) x (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) a b) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) x y) (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) a (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) b y)) :=
  fun (L : Nat) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.splitRightHigh (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L)

private theorem ec20782_6214_1_146 :
    ∀ (L : Nat) (f : Unit → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) Unit f x → ∀ (Y : Type) (g : Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (y : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) Y g y → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (Prod Unit Y) (fun (p : Prod Unit Y) ↦ @HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) (f (@Prod.fst Unit Y p)) (g (@Prod.snd Unit Y p))) (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) x y) :=
  fun (L : Nat) ↦ ec20782_6214_1_141 L Unit

private theorem ec20782_6214_1_171 :
    ∀ (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (X : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y → Type) (f : (i : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) → X i → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), (∀ (i : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (X i) (f i) (x i)) → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) X) (fun (p_1 : @Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) X) ↦ f (@Sigma.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) X p_1) (@Sigma.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) X p_1)) (@Finset.sum (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Semiring.toAddCommMonoid (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))) (@Finset.univ (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (ec20782_6214_1_134 L p Y ec_h0)) fun (i : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) ↦ x i) :=
  fun (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) ↦ @ec20782_6214_1_144 L (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (ec20782_6214_1_134 L p Y ec_h0)

private theorem ec20782_6214_1_172 :
    ∀ (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (X : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y → Type) (f : (i : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) → X i → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), (∀ (i : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (X i) (f i) (x i)) → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) X) (fun (p_1 : @Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) X) ↦ f (@Sigma.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) X p_1) (@Sigma.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) X p_1)) (@Finset.sum (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Semiring.toAddCommMonoid (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))) (@Finset.univ (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (ec20782_6214_1_132 L p Y ec_h0)) fun (i : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) ↦ x i) :=
  fun (L : Nat) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) ↦ @ec20782_6214_1_144 L (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (ec20782_6214_1_132 L p Y ec_h0)

private theorem ec20782_6214_1_317 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x : Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (ec20782_6214_1_191 L t p Y s)) (fun (p_1 : @Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (ec20782_6214_1_191 L t p Y s)) ↦ ec20782_6214_1_161 L (ec20782_6214_1_161 L (ec20782_6214_1_161 L (ec20782_6214_1_245 L t p Y ec_h0 s S j ec_h3 w x (@Prod.fst Unit Unit (@Prod.fst (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_252 L p s)) (@Prod.fst (Prod (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_251 L p s))) Unit (@Sigma.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_250 L t p s) (@ec20782_6214_1_46 L p Y (ec20782_6214_1_248 L t p Y s) (@Sigma.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (ec20782_6214_1_191 L t p Y s) p_1))))))) (ec20782_6214_1_242 L t p Y ec_h0 s load ec_h3 a (@Sigma.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (ec20782_6214_1_191 L t p Y s) p_1) (ec20782_6214_1_238 L t x))) (ec20782_6214_1_161 L (ec20782_6214_1_243 L t p Y ec_h0 s j ec_h3 coeff a b x (@Sigma.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_250 L t p s) (@ec20782_6214_1_46 L p Y (ec20782_6214_1_248 L t p Y s) (@Sigma.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (ec20782_6214_1_191 L t p Y s) p_1))) (ec20782_6214_1_237 L p Y ec_h0 (@ec20782_6214_1_53 L p Y (ec20782_6214_1_248 L t p Y s) (@Sigma.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (ec20782_6214_1_191 L t p Y s) p_1))) (ec20782_6214_1_235 L p Y ec_h0 (@Sigma.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (ec20782_6214_1_191 L t p Y s) p_1)) (@Sigma.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_253 L p s) (@Prod.snd (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_252 L p s)) (@Prod.fst (Prod (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_251 L p s))) Unit (@Sigma.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_250 L t p s) (@ec20782_6214_1_46 L p Y (ec20782_6214_1_248 L t p Y s) (@Sigma.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (ec20782_6214_1_191 L t p Y s) p_1))))))) (ec20782_6214_1_240 L p n ec_h2 e s lo (ec20782_6214_1_226 L p s (ec20782_6214_1_225 L p s (ec20782_6214_1_231 L p Y (@Sigma.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (ec20782_6214_1_191 L t p Y s) p_1)) (ec20782_6214_1_230 L p s (@Sigma.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_253 L p s) (@Prod.snd (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_252 L p s)) (@Prod.fst (Prod (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_251 L p s))) Unit (@Sigma.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_250 L t p s) (@ec20782_6214_1_46 L p Y (ec20782_6214_1_248 L t p Y s) (@Sigma.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (ec20782_6214_1_191 L t p Y s) p_1)))))) (ec20782_6214_1_232 L p Y (@ec20782_6214_1_53 L p Y (ec20782_6214_1_248 L t p Y s) (@Sigma.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (ec20782_6214_1_191 L t p Y s) p_1))))))))) (ec20782_6214_1_241 L t p Y ec_h0 s out ec_h3 c (ec20782_6214_1_236 L t p Y (@ec20782_6214_1_53 L p Y (ec20782_6214_1_248 L t p Y s) (@Sigma.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (ec20782_6214_1_191 L t p Y s) p_1)) (@Sigma.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_250 L t p s) (@ec20782_6214_1_46 L p Y (ec20782_6214_1_248 L t p Y s) (@Sigma.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (ec20782_6214_1_191 L t p Y s) p_1)))))) (@Finset.sum (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Semiring.toAddCommMonoid (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))) (@Finset.univ (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (ec20782_6214_1_132 L p Y ec_h0)) fun (i : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) ↦ ec20782_6214_1_177 L p Y ec_h0 fun (x_1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) ↦ @Finset.sum (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_119 L) (@Finset.univ (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_229 L t p)) fun (x_2 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) ↦ ec20782_6214_1_157 L (ec20782_6214_1_157 L (ec20782_6214_1_157 L (ec20782_6214_1_244 L t p Y ec_h0 s S j ec_h3 w x) (ec20782_6214_1_242 L t p Y ec_h0 s load ec_h3 a i (ec20782_6214_1_238 L t x))) (@Finset.sum (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_119 L) (@Finset.univ (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_227 L p s)) fun (x_3 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) ↦ @ec20782_6214_1_12 L (@MvPolynomial (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L) (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L)) Complex Complex.instCommSemiring) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_153 L) (ec20782_6214_1_243 L t p Y ec_h0 s j ec_h3 coeff a b x x_2 (ec20782_6214_1_237 L p Y ec_h0 x_1) (ec20782_6214_1_235 L p Y ec_h0 i) x_3) (ec20782_6214_1_240 L p n ec_h2 e s lo (ec20782_6214_1_226 L p s (ec20782_6214_1_225 L p s (ec20782_6214_1_231 L p Y i) (ec20782_6214_1_230 L p s x_3 (ec20782_6214_1_232 L p Y x_1))))))) (ec20782_6214_1_241 L t p Y ec_h0 s out ec_h3 c (ec20782_6214_1_236 L t p Y x_1 x_2))) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x : Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) ↦ ec20782_6214_1_172 L p Y ec_h0 (ec20782_6214_1_191 L t p Y s) (fun (x_1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (p_1 : ec20782_6214_1_47 L p Y (ec20782_6214_1_239 L t p Y s)) ↦ ec20782_6214_1_161 L (ec20782_6214_1_161 L (ec20782_6214_1_161 L (ec20782_6214_1_245 L t p Y ec_h0 s S j ec_h3 w x (@Prod.fst Unit Unit (@Prod.fst (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_252 L p s)) (@Prod.fst (Prod (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_251 L p s))) Unit (@Sigma.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_250 L t p s) (@ec20782_6214_1_46 L p Y (ec20782_6214_1_248 L t p Y s) p_1)))))) (ec20782_6214_1_242 L t p Y ec_h0 s load ec_h3 a x_1 (ec20782_6214_1_238 L t x))) (ec20782_6214_1_161 L (ec20782_6214_1_243 L t p Y ec_h0 s j ec_h3 coeff a b x (@Sigma.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_250 L t p s) (@ec20782_6214_1_46 L p Y (ec20782_6214_1_248 L t p Y s) p_1)) (ec20782_6214_1_237 L p Y ec_h0 (@ec20782_6214_1_53 L p Y (ec20782_6214_1_248 L t p Y s) p_1)) (ec20782_6214_1_235 L p Y ec_h0 x_1) (@Sigma.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_253 L p s) (@Prod.snd (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_252 L p s)) (@Prod.fst (Prod (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_251 L p s))) Unit (@Sigma.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_250 L t p s) (@ec20782_6214_1_46 L p Y (ec20782_6214_1_248 L t p Y s) p_1)))))) (ec20782_6214_1_240 L p n ec_h2 e s lo (ec20782_6214_1_226 L p s (ec20782_6214_1_225 L p s (ec20782_6214_1_231 L p Y x_1) (ec20782_6214_1_230 L p s (@Sigma.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_253 L p s) (@Prod.snd (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_252 L p s)) (@Prod.fst (Prod (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_251 L p s))) Unit (@Sigma.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_250 L t p s) (@ec20782_6214_1_46 L p Y (ec20782_6214_1_248 L t p Y s) p_1))))) (ec20782_6214_1_232 L p Y (@ec20782_6214_1_53 L p Y (ec20782_6214_1_248 L t p Y s) p_1)))))))) (ec20782_6214_1_241 L t p Y ec_h0 s out ec_h3 c (ec20782_6214_1_236 L t p Y (@ec20782_6214_1_53 L p Y (ec20782_6214_1_248 L t p Y s) p_1) (@Sigma.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_250 L t p s) (@ec20782_6214_1_46 L p Y (ec20782_6214_1_248 L t p Y s) p_1))))) (fun (x_1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) ↦ ec20782_6214_1_177 L p Y ec_h0 fun (x_2 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) ↦ @Finset.sum (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_119 L) (@Finset.univ (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_229 L t p)) fun (x_3 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) ↦ ec20782_6214_1_157 L (ec20782_6214_1_157 L (ec20782_6214_1_157 L (ec20782_6214_1_244 L t p Y ec_h0 s S j ec_h3 w x) (ec20782_6214_1_242 L t p Y ec_h0 s load ec_h3 a x_1 (ec20782_6214_1_238 L t x))) (@Finset.sum (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_119 L) (@Finset.univ (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_227 L p s)) fun (x_4 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) ↦ @ec20782_6214_1_12 L (@MvPolynomial (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L) (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L)) Complex Complex.instCommSemiring) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_153 L) (ec20782_6214_1_243 L t p Y ec_h0 s j ec_h3 coeff a b x x_3 (ec20782_6214_1_237 L p Y ec_h0 x_2) (ec20782_6214_1_235 L p Y ec_h0 x_1) x_4) (ec20782_6214_1_240 L p n ec_h2 e s lo (ec20782_6214_1_226 L p s (ec20782_6214_1_225 L p s (ec20782_6214_1_231 L p Y x_1) (ec20782_6214_1_230 L p s x_4 (ec20782_6214_1_232 L p Y x_2))))))) (ec20782_6214_1_241 L t p Y ec_h0 s out ec_h3 c (ec20782_6214_1_236 L t p Y x_2 x_3))) fun (x_1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) ↦ ec20782_6214_1_171 L p Y ec_h0 (ec20782_6214_1_239 L t p Y s) (fun (x_2 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (p_1 : @Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_260 L t p s)) ↦ ec20782_6214_1_161 L (ec20782_6214_1_161 L (ec20782_6214_1_273 L t p Y ec_h0 s S j load ec_h3 w a x x_1 (@Prod.fst (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_277 L p s)) (@Prod.fst (Prod (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_276 L p s))) Unit (@Sigma.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_275 L t p s) p_1)))) (ec20782_6214_1_161 L (ec20782_6214_1_269 L t p Y ec_h0 s j ec_h3 coeff a b x (@Sigma.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_275 L t p s) p_1) (ec20782_6214_1_262 L p Y ec_h0 x_2) (ec20782_6214_1_263 L p Y ec_h0 x_1) (@Sigma.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_278 L p s) (@Prod.snd (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_277 L p s)) (@Prod.fst (Prod (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_276 L p s))) Unit (@Sigma.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_275 L t p s) p_1))))) (ec20782_6214_1_264 L p n ec_h2 e s lo (ec20782_6214_1_259 L p s (ec20782_6214_1_265 L p Y s x_1 (ec20782_6214_1_256 L p s (@Sigma.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_278 L p s) (@Prod.snd (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_277 L p s)) (@Prod.fst (Prod (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_276 L p s))) Unit (@Sigma.snd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_275 L t p s) p_1)))) (ec20782_6214_1_257 L p Y x_2))))))) (ec20782_6214_1_266 L t p Y ec_h0 s out ec_h3 c (ec20782_6214_1_261 L t p Y x_2 (@Sigma.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_275 L t p s) p_1)))) (fun (x_2 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) ↦ @Finset.sum (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_119 L) (@Finset.univ (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_254 L t p)) fun (x_3 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) ↦ ec20782_6214_1_157 L (ec20782_6214_1_157 L (ec20782_6214_1_272 L t p Y ec_h0 s S j load ec_h3 w a x x_1) (@Finset.sum (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_119 L) (@Finset.univ (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_258 L p s)) fun (x_4 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) ↦ @ec20782_6214_1_12 L (@MvPolynomial (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L) (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L)) Complex Complex.instCommSemiring) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_153 L) (ec20782_6214_1_269 L t p Y ec_h0 s j ec_h3 coeff a b x x_3 (ec20782_6214_1_262 L p Y ec_h0 x_2) (ec20782_6214_1_263 L p Y ec_h0 x_1) x_4) (ec20782_6214_1_264 L p n ec_h2 e s lo (ec20782_6214_1_259 L p s (ec20782_6214_1_265 L p Y s x_1 (ec20782_6214_1_256 L p s x_4 (ec20782_6214_1_257 L p Y x_2))))))) (ec20782_6214_1_266 L t p Y ec_h0 s out ec_h3 c (ec20782_6214_1_261 L t p Y x_2 x_3))) fun (x_2 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) ↦ @ec20782_6214_1_144 L (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (ec20782_6214_1_254 L t p) (ec20782_6214_1_260 L t p s) (fun (x_3 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) (p_1 : Prod (Prod (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_280 L p s))) Unit) ↦ ec20782_6214_1_161 L (ec20782_6214_1_161 L (ec20782_6214_1_293 L t p Y ec_h0 s S j load ec_h3 w a x x_1 (@Prod.fst (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_296 L p s)) (@Prod.fst (Prod (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_295 L p s))) Unit p_1))) (ec20782_6214_1_161 L (ec20782_6214_1_292 L t p Y ec_h0 s j ec_h3 coeff a b x x_3 (ec20782_6214_1_285 L p Y ec_h0 x_2) (ec20782_6214_1_284 L p Y ec_h0 x_1) (@Sigma.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_297 L p s) (@Prod.snd (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_296 L p s)) (@Prod.fst (Prod (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_295 L p s))) Unit p_1)))) (ec20782_6214_1_288 L p n ec_h2 e s lo (ec20782_6214_1_282 L p s (ec20782_6214_1_287 L p Y s x_1 (ec20782_6214_1_279 L p s (@Sigma.fst (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_297 L p s) (@Prod.snd (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_296 L p s)) (@Prod.fst (Prod (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_295 L p s))) Unit p_1))) (ec20782_6214_1_283 L p Y x_2))))))) (ec20782_6214_1_289 L t p Y ec_h0 s out ec_h3 c (ec20782_6214_1_286 L t p Y x_2 x_3))) (fun (x_3 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) ↦ ec20782_6214_1_157 L (ec20782_6214_1_157 L (ec20782_6214_1_294 L t p Y ec_h0 s S j load ec_h3 w a x x_1) (@Finset.sum (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_119 L) (@Finset.univ (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_281 L p s)) fun (x_4 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) ↦ @ec20782_6214_1_12 L (@MvPolynomial (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L) (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L)) Complex Complex.instCommSemiring) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_153 L) (ec20782_6214_1_292 L t p Y ec_h0 s j ec_h3 coeff a b x x_3 (ec20782_6214_1_285 L p Y ec_h0 x_2) (ec20782_6214_1_284 L p Y ec_h0 x_1) x_4) (ec20782_6214_1_288 L p n ec_h2 e s lo (ec20782_6214_1_282 L p s (ec20782_6214_1_287 L p Y s x_1 (ec20782_6214_1_279 L p s x_4 (ec20782_6214_1_283 L p Y x_2))))))) (ec20782_6214_1_289 L t p Y ec_h0 s out ec_h3 c (ec20782_6214_1_286 L t p Y x_2 x_3))) fun (x_3 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p) ↦ ec20782_6214_1_141 L (Prod (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_299 L p s))) (fun (p_1 : Prod (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_299 L p s))) ↦ ec20782_6214_1_161 L (ec20782_6214_1_308 L t p Y ec_h0 s S j load ec_h3 w a x x_1 (@Prod.fst (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_299 L p s)) p_1)) (ec20782_6214_1_314 L t p Y n ec_h0 ec_h2 e s j ec_h3 lo coeff a b x x_1 x_2 x_3 (@Prod.snd (Prod Unit Unit) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_299 L p s)) p_1))) (ec20782_6214_1_157 L (ec20782_6214_1_307 L t p Y ec_h0 s S j load ec_h3 w a x x_1) (ec20782_6214_1_313 L t p Y n ec_h0 ec_h2 e s j ec_h3 lo coeff a b x x_1 x_2 x_3)) (ec20782_6214_1_141 L (Prod Unit Unit) (ec20782_6214_1_308 L t p Y ec_h0 s S j load ec_h3 w a x x_1) (ec20782_6214_1_307 L t p Y ec_h0 s S j load ec_h3 w a x x_1) (ec20782_6214_1_146 L (ec20782_6214_1_268 L t p Y ec_h0 s S j ec_h3 w x) (ec20782_6214_1_305 L t p Y ec_h0 s S j ec_h3 w x) (ec20782_6214_1_143 L (ec20782_6214_1_305 L t p Y ec_h0 s S j ec_h3 w x)) Unit (ec20782_6214_1_271 L t p Y ec_h0 s load ec_h3 a x x_1) (ec20782_6214_1_306 L t p Y ec_h0 s load ec_h3 a x x_1) (ec20782_6214_1_143 L (ec20782_6214_1_306 L t p Y ec_h0 s load ec_h3 a x x_1))) (@Sigma (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_299 L p s)) (ec20782_6214_1_314 L t p Y n ec_h0 ec_h2 e s j ec_h3 lo coeff a b x x_1 x_2 x_3) (ec20782_6214_1_313 L t p Y n ec_h0 ec_h2 e s j ec_h3 lo coeff a b x x_1 x_2 x_3) (@ec20782_6214_1_144 L (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) (ec20782_6214_1_301 L p s) (ec20782_6214_1_299 L p s) (ec20782_6214_1_312 L t p Y n ec_h0 ec_h2 e s j ec_h3 lo coeff a b x x_1 x_2 x_3) (ec20782_6214_1_311 L t p Y n ec_h0 ec_h2 e s j ec_h3 lo coeff a b x x_1 x_2 x_3) fun (x_4 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) ↦ ec20782_6214_1_146 L (fun (x_5 : Unit) ↦ ec20782_6214_1_315 L t p Y ec_h0 s j ec_h3 coeff a b x x_1 x_2 x_3 x_4) (ec20782_6214_1_315 L t p Y ec_h0 s j ec_h3 coeff a b x x_1 x_2 x_3 x_4) (ec20782_6214_1_143 L (ec20782_6214_1_315 L t p Y ec_h0 s j ec_h3 coeff a b x x_1 x_2 x_3 x_4)) Unit (fun (x : Unit) ↦ ec20782_6214_1_316 L p Y n ec_h2 e s lo x_1 x_2 x_4) (ec20782_6214_1_316 L p Y n ec_h2 e s lo x_1 x_2 x_4) (ec20782_6214_1_143 L (ec20782_6214_1_316 L p Y n ec_h2 e s lo x_1 x_2 x_4)))) Unit (fun (x : Unit) ↦ ec20782_6214_1_309 L t p Y ec_h0 s out ec_h3 c x_2 x_3) (ec20782_6214_1_309 L t p Y ec_h0 s out ec_h3 c x_2 x_3) (ec20782_6214_1_143 L (ec20782_6214_1_309 L t p Y ec_h0 s out ec_h3 c x_2 x_3))

private theorem ec20782_6214_1_329 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L), @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_327 L t p Y ec_h0 s S j ec_h3 w x11 x12 x2) (ec20782_6214_1_327 L t p Y ec_h0 s S j ec_h3 w x11 x12 x2) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) ↦ ec20782_6214_1_1 L (ec20782_6214_1_327 L t p Y ec_h0 s S j ec_h3 w x11 x12 x2)

private theorem ec20782_6214_1_335 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y), @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_334 L t p Y ec_h0 s S j load ec_h3 w a x11 x12 x2 x) (ec20782_6214_1_334 L t p Y ec_h0 s S j load ec_h3 w a x11 x12 x2 x) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) ↦ ec20782_6214_1_1 L (ec20782_6214_1_334 L t p Y ec_h0 s S j load ec_h3 w a x11 x12 x2 x)

private theorem ec20782_6214_1_349 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (x_1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x11_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12_1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x_2 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)), @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_161 L (ec20782_6214_1_347 L t p Y n ec_h0 ec_h2 e s S j load ec_h3 lo coeff w a b x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2) (ec20782_6214_1_326 L t p Y ec_h0 s out ec_h3 c x_1 x11_1 x12_1 x2_1)) (ec20782_6214_1_161 L (ec20782_6214_1_333 L p Y n ec_h2 e s lo x x_1 x_2) (ec20782_6214_1_348 L t p Y ec_h0 s S j load out ec_h3 coeff w a b c x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2)) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (x_1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x11_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12_1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x_2 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) ↦ ec20782_6214_1_139 L (ec20782_6214_1_161 L (ec20782_6214_1_347 L t p Y n ec_h0 ec_h2 e s S j load ec_h3 lo coeff w a b x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2) (ec20782_6214_1_326 L t p Y ec_h0 s out ec_h3 c x_1 x11_1 x12_1 x2_1)) (ec20782_6214_1_161 L (ec20782_6214_1_333 L p Y n ec_h2 e s lo x x_1 x_2) (ec20782_6214_1_348 L t p Y ec_h0 s S j load out ec_h3 coeff w a b c x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2)) (ec20782_6214_1_334 L t p Y ec_h0 s S j load ec_h3 w a x11 x12 x2 x) (ec20782_6214_1_345 L t p Y n ec_h0 ec_h2 e s j out ec_h3 lo coeff a b c x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2) (ec20782_6214_1_337 L t p Y ec_h0 s S j load ec_h3 w a x11 x12 x2 x) (ec20782_6214_1_346 L t p Y n ec_h0 ec_h2 e s j out ec_h3 lo coeff a b c x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2) (ec20782_6214_1_145 L (ec20782_6214_1_347 L t p Y n ec_h0 ec_h2 e s S j load ec_h3 lo coeff w a b x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2) (ec20782_6214_1_326 L t p Y ec_h0 s out ec_h3 c x_1 x11_1 x12_1 x2_1) (ec20782_6214_1_334 L t p Y ec_h0 s S j load ec_h3 w a x11 x12 x2 x) (ec20782_6214_1_342 L t p Y n ec_h0 ec_h2 e s j ec_h3 lo coeff a b x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2) (ec20782_6214_1_1 L (ec20782_6214_1_347 L t p Y n ec_h0 ec_h2 e s S j load ec_h3 lo coeff w a b x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2))) (@OAI.NumberTheory.Transcendence.Shared.Einstein.splitBoth (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (ec20782_6214_1_333 L p Y n ec_h2 e s lo x x_1 x_2) (ec20782_6214_1_348 L t p Y ec_h0 s S j load out ec_h3 coeff w a b c x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2) (ec20782_6214_1_166 L) (ec20782_6214_1_331 L p Y n ec_h2 e s lo x x_1 x_2) (ec20782_6214_1_334 L t p Y ec_h0 s S j load ec_h3 w a x11 x12 x2 x) (ec20782_6214_1_343 L t p Y ec_h0 s j out ec_h3 coeff a b c x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2) (@OAI.NumberTheory.Transcendence.Shared.Einstein.swap (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (ec20782_6214_1_331 L p Y n ec_h2 e s lo x x_1 x_2) (ec20782_6214_1_166 L)) (ec20782_6214_1_145 L (ec20782_6214_1_344 L t p Y ec_h0 s S j load ec_h3 coeff w a b x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2) (ec20782_6214_1_326 L t p Y ec_h0 s out ec_h3 c x_1 x11_1 x12_1 x2_1) (ec20782_6214_1_334 L t p Y ec_h0 s S j load ec_h3 w a x11 x12 x2 x) (ec20782_6214_1_339 L t p Y ec_h0 s j ec_h3 coeff a b x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2) (ec20782_6214_1_1 L (ec20782_6214_1_344 L t p Y ec_h0 s S j load ec_h3 coeff w a b x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2)))) (ec20782_6214_1_139 L (ec20782_6214_1_334 L t p Y ec_h0 s S j load ec_h3 w a x11 x12 x2 x) (ec20782_6214_1_337 L t p Y ec_h0 s S j load ec_h3 w a x11 x12 x2 x) (ec20782_6214_1_327 L t p Y ec_h0 s S j ec_h3 w x11 x12 x2) (ec20782_6214_1_323 L t p Y ec_h0 s load ec_h3 a x11 x) (ec20782_6214_1_330 L t p Y ec_h0 s S j ec_h3 w x11 x12 x2) (ec20782_6214_1_323 L t p Y ec_h0 s load ec_h3 a x11 x) (ec20782_6214_1_335 L t p Y ec_h0 s S j load ec_h3 w a x11 x12 x2 x) (@OAI.NumberTheory.Transcendence.Shared.Einstein.splitLeftLow (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (ec20782_6214_1_166 L) (ec20782_6214_1_334 L t p Y ec_h0 s S j load ec_h3 w a x11 x12 x2 x) (ec20782_6214_1_327 L t p Y ec_h0 s S j ec_h3 w x11 x12 x2) (ec20782_6214_1_323 L t p Y ec_h0 s load ec_h3 a x11 x) (ec20782_6214_1_335 L t p Y ec_h0 s S j load ec_h3 w a x11 x12 x2 x)) (OAI.NumberTheory.Transcendence.Shared.Einstein.collapseCheck (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_327 L t p Y ec_h0 s S j ec_h3 w x11 x12 x2) (ec20782_6214_1_330 L t p Y ec_h0 s S j ec_h3 w x11 x12 x2) (ec20782_6214_1_327 L t p Y ec_h0 s S j ec_h3 w x11 x12 x2) (ec20782_6214_1_329 L t p Y ec_h0 s S j ec_h3 w x11 x12 x2) (@OAI.NumberTheory.Transcendence.Shared.Einstein.collapseL (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (ec20782_6214_1_166 L) (ec20782_6214_1_327 L t p Y ec_h0 s S j ec_h3 w x11 x12 x2) (ec20782_6214_1_327 L t p Y ec_h0 s S j ec_h3 w x11 x12 x2) (ec20782_6214_1_1 L (ec20782_6214_1_166 L)) (ec20782_6214_1_329 L t p Y ec_h0 s S j ec_h3 w x11 x12 x2))) (ec20782_6214_1_1 L (ec20782_6214_1_323 L t p Y ec_h0 s load ec_h3 a x11 x))) (ec20782_6214_1_139 L (ec20782_6214_1_345 L t p Y n ec_h0 ec_h2 e s j out ec_h3 lo coeff a b c x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2) (ec20782_6214_1_346 L t p Y n ec_h0 ec_h2 e s j out ec_h3 lo coeff a b c x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2) (ec20782_6214_1_338 L t p Y ec_h0 s j ec_h3 coeff a b x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2) (ec20782_6214_1_340 L t p Y n ec_h0 ec_h2 e s out ec_h3 lo c x x_1 x11_1 x12_1 x2_1 x_2) (ec20782_6214_1_339 L t p Y ec_h0 s j ec_h3 coeff a b x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2) (ec20782_6214_1_341 L t p Y n ec_h0 ec_h2 e s out ec_h3 lo c x x_1 x11_1 x12_1 x2_1 x_2) (ec20782_6214_1_145 L (ec20782_6214_1_342 L t p Y n ec_h0 ec_h2 e s j ec_h3 lo coeff a b x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2) (ec20782_6214_1_326 L t p Y ec_h0 s out ec_h3 c x_1 x11_1 x12_1 x2_1) (ec20782_6214_1_338 L t p Y ec_h0 s j ec_h3 coeff a b x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2) (ec20782_6214_1_328 L p Y n ec_h2 e s lo x x_1 x_2) (ec20782_6214_1_1 L (ec20782_6214_1_342 L t p Y n ec_h0 ec_h2 e s j ec_h3 lo coeff a b x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2))) (@OAI.NumberTheory.Transcendence.Shared.Einstein.splitLeftHigh (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (ec20782_6214_1_331 L p Y n ec_h2 e s lo x x_1 x_2) (ec20782_6214_1_343 L t p Y ec_h0 s j out ec_h3 coeff a b c x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2) (ec20782_6214_1_339 L t p Y ec_h0 s j ec_h3 coeff a b x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2) (ec20782_6214_1_326 L t p Y ec_h0 s out ec_h3 c x_1 x11_1 x12_1 x2_1) (ec20782_6214_1_1 L (ec20782_6214_1_343 L t p Y ec_h0 s j out ec_h3 coeff a b c x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2))) (ec20782_6214_1_1 L (ec20782_6214_1_338 L t p Y ec_h0 s j ec_h3 coeff a b x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2)) (ec20782_6214_1_139 L (ec20782_6214_1_340 L t p Y n ec_h0 ec_h2 e s out ec_h3 lo c x x_1 x11_1 x12_1 x2_1 x_2) (ec20782_6214_1_341 L t p Y n ec_h0 ec_h2 e s out ec_h3 lo c x x_1 x11_1 x12_1 x2_1 x_2) (ec20782_6214_1_328 L p Y n ec_h2 e s lo x x_1 x_2) (ec20782_6214_1_326 L t p Y ec_h0 s out ec_h3 c x_1 x11_1 x12_1 x2_1) (ec20782_6214_1_331 L p Y n ec_h2 e s lo x x_1 x_2) (ec20782_6214_1_326 L t p Y ec_h0 s out ec_h3 c x_1 x11_1 x12_1 x2_1) (ec20782_6214_1_1 L (ec20782_6214_1_340 L t p Y n ec_h0 ec_h2 e s out ec_h3 lo c x x_1 x11_1 x12_1 x2_1 x_2)) (ec20782_6214_1_1 L (ec20782_6214_1_341 L t p Y n ec_h0 ec_h2 e s out ec_h3 lo c x x_1 x11_1 x12_1 x2_1 x_2)) (ec20782_6214_1_1 L (ec20782_6214_1_328 L p Y n ec_h2 e s lo x x_1 x_2)) (ec20782_6214_1_1 L (ec20782_6214_1_326 L t p Y ec_h0 s out ec_h3 c x_1 x11_1 x12_1 x2_1))))

private theorem ec20782_6214_1_350 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (fun (p_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) ↦ ec20782_6214_1_221 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (@Sigma.fst (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s) p_1) (@Sigma.snd (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s) p_1)) (@Finset.sum (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Semiring.toAddCommMonoid (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))) (@Finset.univ (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_180 L t)) fun (i : Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) ↦ ec20782_6214_1_219 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c i) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) ↦ @ec20782_6214_1_144 L (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_180 L t) (ec20782_6214_1_198 L t p Y s) (ec20782_6214_1_221 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c) (ec20782_6214_1_219 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c) (ec20782_6214_1_317 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c)

private theorem ec20782_6214_1_352 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (Y_1 : Type) (g : Y_1 → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (y : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) Y_1 g y → ∀ (G : (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s) → Y_1 → Prop) → Prop) (F : (a : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) → OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) Y_1 G a) (B : (b : Y_1) → OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) Y_1 G b), (G fun (a : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b : Y_1) ↦ @Eq Y_1 (@OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.b (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) Y_1 G a (F a)) b) → (G fun (a : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b : Y_1) ↦ @Eq (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) Y_1 G b (B b)) a) → (G fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b_1 : Y_1) ↦ @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_221 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (@Sigma.fst (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_351 L t p Y s) a_1) (@Sigma.snd (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_351 L t p Y s) a_1)) (g b_1)) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Finset.sum (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_119 L) (@Finset.univ (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_180 L t)) (ec20782_6214_1_219 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c)) y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) ↦ @OAI.NumberTheory.Transcendence.Shared.Einstein.certify (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (fun (p_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) ↦ ec20782_6214_1_221 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (@Sigma.fst (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_351 L t p Y s) p_1) (@Sigma.snd (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_351 L t p Y s) p_1)) (@Finset.sum (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_119 L) (@Finset.univ (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_180 L t)) (ec20782_6214_1_219 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c)) (ec20782_6214_1_350 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c)

private theorem ec20782_6214_1_353 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (g : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (y : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) g y → ∀ (G : (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a) → Prop) → Prop) (F : (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) → OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) G a_1) (B : (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) → OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) G b), (G fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.b (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) G a_1 (F a_1)) b) → (G fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) G b (B b)) a_1) → (G fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_221 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (@Sigma.fst (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_351 L t p Y s) a_1) (@Sigma.snd (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_351 L t p Y s) a_1)) (g b_1)) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Finset.sum (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_119 L) (@Finset.univ (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_180 L t)) (ec20782_6214_1_219 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c)) y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) ↦ ec20782_6214_1_352 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a))

private theorem ec20782_6214_1_456 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), (∀ (i : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a i) (ec20782_6214_1_455 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c i) (x i)) → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (fun (p_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ ec20782_6214_1_455 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a) p_1) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a) p_1)) (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Semiring.toAddCommMonoid (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_223 L t p Y ec_h0 s)) fun (i : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) ↦ x i) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) ↦ @ec20782_6214_1_144 L (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_223 L t p Y ec_h0 s) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a) (ec20782_6214_1_455 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c)

private theorem ec20782_6214_1_459 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (y : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (ec20782_6214_1_458 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c) y → ∀ (G : (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a) → Prop) → Prop) (F : (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) → OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) G a_1) (B : (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) → OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) G b), (G fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.b (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) G a_1 (F a_1)) b) → (G fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) G b (B b)) a_1) → (G fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_221 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (@Sigma.fst (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_351 L t p Y s) a_1) (@Sigma.snd (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_351 L t p Y s) a_1)) (ec20782_6214_1_458 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c b_1)) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Finset.sum (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_119 L) (@Finset.univ (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_180 L t)) (ec20782_6214_1_219 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c)) y :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) ↦ ec20782_6214_1_353 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (ec20782_6214_1_458 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c)

private theorem ec20782_6214_1_520 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)), (∀ (i : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a i) (ec20782_6214_1_455 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c i) (ec20782_6214_1_518 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c i)) → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (fun (p_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ ec20782_6214_1_455 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a) p_1) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a) p_1)) (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Semiring.toAddCommMonoid (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_223 L t p Y ec_h0 s)) fun (i : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) ↦ ec20782_6214_1_518 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c i) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) ↦ ec20782_6214_1_456 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (ec20782_6214_1_518 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c)

private theorem ec20782_6214_1_521 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (ec20782_6214_1_458 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c) (ec20782_6214_1_519 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c) → ∀ (G : (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a) → Prop) → Prop) (F : (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) → OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) G a_1) (B : (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) → OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) G b), (G fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.b (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) G a_1 (F a_1)) b) → (G fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) G b (B b)) a_1) → (G fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_221 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (@Sigma.fst (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_351 L t p Y s) a_1) (@Sigma.snd (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_351 L t p Y s) a_1)) (ec20782_6214_1_458 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c b_1)) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Finset.sum (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_119 L) (@Finset.univ (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_180 L t)) (ec20782_6214_1_219 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c)) (ec20782_6214_1_519 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) ↦ ec20782_6214_1_459 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (ec20782_6214_1_519 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c)

private theorem ec20782_6214_1_575 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (x_1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x11_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12_1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x_2 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)), @Eq (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (ec20782_6214_1_574 L t p Y ec_h0 s ec_h3 a x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2) (ec20782_6214_1_574 L t p Y ec_h0 s ec_h3 a x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (x_1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x11_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12_1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x_2 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) ↦ @Eq.refl (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (ec20782_6214_1_574 L t p Y ec_h0 s ec_h3 a x11 x12 x2 x x_1 x11_1 x12_1 x2_1 x_2)

private theorem ec20782_6214_1_713 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) (fun (p_1 : Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) ↦ @HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) (ec20782_6214_1_704 L t p Y ec_h0 s S j load ec_h3 coeff w a b x (@Prod.fst (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)) p_1)) (ec20782_6214_1_699 L t p Y ec_h0 s out ec_h3 c x (@Prod.snd (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)) p_1))) (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) (ec20782_6214_1_702 L t p Y ec_h0 s S j load ec_h3 coeff w a b x) (ec20782_6214_1_693 L t p Y ec_h0 s out ec_h3 c x)) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y : Type) (ec_h0 : Fintype Y) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) ↦ ec20782_6214_1_141 L (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_704 L t p Y ec_h0 s S j load ec_h3 coeff w a b x) (ec20782_6214_1_702 L t p Y ec_h0 s S j load ec_h3 coeff w a b x) (ec20782_6214_1_141 L (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) (ec20782_6214_1_703 L t p Y ec_h0 s S j load ec_h3 w a x) (ec20782_6214_1_700 L t p Y ec_h0 s S j load ec_h3 w a x) (ec20782_6214_1_146 L (ec20782_6214_1_677 L t p Y ec_h0 s S j ec_h3 w x) (ec20782_6214_1_676 L t p Y ec_h0 s S j ec_h3 w x) (ec20782_6214_1_143 L (ec20782_6214_1_676 L t p Y ec_h0 s S j ec_h3 w x)) (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x)) (ec20782_6214_1_701 L t p Y ec_h0 s load ec_h3 a x) (ec20782_6214_1_697 L t p Y ec_h0 s load ec_h3 a x) (ec20782_6214_1_172 L p Y ec_h0 (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x) (ec20782_6214_1_691 L t p Y ec_h0 s load ec_h3 a x) (ec20782_6214_1_696 L t p Y ec_h0 s load ec_h3 a x) fun (x_1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) ↦ @ec20782_6214_1_138 L (And (ec20782_6214_1_658 L t p Y ec_h0 s x (ec20782_6214_1_707 L p Y x_1)) (ec20782_6214_1_666 L t p Y ec_h0 s x (ec20782_6214_1_709 L t p Y ec_h0 s ec_h3 a x x_1))) (@instDecidableAnd (ec20782_6214_1_658 L t p Y ec_h0 s x (ec20782_6214_1_707 L p Y x_1)) (ec20782_6214_1_666 L t p Y ec_h0 s x (ec20782_6214_1_709 L t p Y ec_h0 s ec_h3 a x x_1)) (@ec20782_6214_1_10 L (fun (a : OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Cells L) ↦ (i : OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L) → Fin (@OAI.NumberTheory.Transcendence.CurvePeriods.Pace.D L p i)) (fun (a : OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Cells L) (a_1 b : (i : OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L) → Fin (@OAI.NumberTheory.Transcendence.CurvePeriods.Pace.D L p i)) ↦ @ec20782_6214_1_27 L (fun (a : OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L) ↦ Fin (@OAI.NumberTheory.Transcendence.CurvePeriods.Pace.D L p a)) (fun (a : OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L) ↦ instDecidableEqFin (@OAI.NumberTheory.Transcendence.CurvePeriods.Pace.D L p a)) (ec20782_6214_1_25 L) a_1 b) (ec20782_6214_1_25 L) (ec20782_6214_1_655 L t p Y ec_h0 s x) (ec20782_6214_1_707 L p Y x_1)) (@instDecidableEqProd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) (Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) (fun (a b : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0) ↦ ec20782_6214_1_629 L p Y ec_h0 a b) (fun (a b : Prod (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t)) ↦ @instDecidableEqProd (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (fun (a b : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head L t p) ↦ @instDecidableEqProd (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.decP t) (instDecidableEqFin (ec20782_6214_1_31 L p)) a b) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.decD t) a b) (ec20782_6214_1_659 L t p Y ec_h0 s x) (ec20782_6214_1_709 L t p Y ec_h0 s ec_h3 a x x_1))) Unit (fun (x_2 : Unit) ↦ ec20782_6214_1_708 L t p Y ec_h0 s load ec_h3 a x x_1) (ec20782_6214_1_708 L t p Y ec_h0 s load ec_h3 a x x_1) (ec20782_6214_1_143 L (ec20782_6214_1_708 L t p Y ec_h0 s load ec_h3 a x x_1)))) Unit (ec20782_6214_1_695 L t p Y ec_h0 s j ec_h3 coeff b x) (ec20782_6214_1_694 L t p Y ec_h0 s j ec_h3 coeff b x) (ec20782_6214_1_143 L (ec20782_6214_1_694 L t p Y ec_h0 s j ec_h3 coeff b x))) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)) (ec20782_6214_1_699 L t p Y ec_h0 s out ec_h3 c x) (ec20782_6214_1_693 L t p Y ec_h0 s out ec_h3 c x) (ec20782_6214_1_171 L p Y ec_h0 (ec20782_6214_1_678 L t p Y ec_h0 s x) (ec20782_6214_1_685 L t p Y ec_h0 s out ec_h3 c x) (ec20782_6214_1_692 L t p Y ec_h0 s out ec_h3 c x) fun (x_1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) ↦ @ec20782_6214_1_138 L (And (ec20782_6214_1_665 L t p Y ec_h0 s x (ec20782_6214_1_710 L p Y x_1)) (ec20782_6214_1_672 L t p Y ec_h0 s x (ec20782_6214_1_711 L p Y ec_h0 x_1))) (@instDecidableAnd (ec20782_6214_1_665 L t p Y ec_h0 s x (ec20782_6214_1_710 L p Y x_1)) (ec20782_6214_1_672 L t p Y ec_h0 s x (ec20782_6214_1_711 L p Y ec_h0 x_1)) (@ec20782_6214_1_10 L (fun (a : OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Cells L) ↦ (i : OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L) → Fin (@OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Dplus L p i)) (fun (a : OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Cells L) (a_1 b : (i : OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L) → Fin (@OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Dplus L p i)) ↦ @ec20782_6214_1_27 L (fun (a : OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L) ↦ Fin (@OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Dplus L p a)) (fun (a : OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L) ↦ instDecidableEqFin (@OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Dplus L p a)) (ec20782_6214_1_25 L) a_1 b) (ec20782_6214_1_25 L) (ec20782_6214_1_661 L t p Y ec_h0 s x) (ec20782_6214_1_710 L p Y x_1)) (ec20782_6214_1_629 L p Y ec_h0 (ec20782_6214_1_668 L t p Y ec_h0 s x) (ec20782_6214_1_711 L p Y ec_h0 x_1))) Unit (fun (x_2 : Unit) ↦ ec20782_6214_1_712 L t p Y ec_h0 s out ec_h3 c x x_1) (ec20782_6214_1_712 L t p Y ec_h0 s out ec_h3 c x x_1) (ec20782_6214_1_143 L (ec20782_6214_1_712 L t p Y ec_h0 s out ec_h3 c x x_1)))

private theorem ec20782_6214_1_714 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (lo : Matrix n n Complex) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (fun (p_1 : Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) ↦ @HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) (ec20782_6214_1_680 L t p Y n ec_h0 ec_h2 e s lo x (@Prod.fst Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x)) p_1)) (ec20782_6214_1_698 L t p Y ec_h0 s x (@Prod.snd Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x)) p_1))) (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) (ec20782_6214_1_679 L t p Y n ec_h0 ec_h2 e s lo x) (ec20782_6214_1_706 L t p Y ec_h0 s x)) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (lo : Matrix n n Complex) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) ↦ ec20782_6214_1_146 L (ec20782_6214_1_680 L t p Y n ec_h0 ec_h2 e s lo x) (ec20782_6214_1_679 L t p Y n ec_h0 ec_h2 e s lo x) (ec20782_6214_1_143 L (ec20782_6214_1_679 L t p Y n ec_h0 ec_h2 e s lo x)) (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x)) (ec20782_6214_1_698 L t p Y ec_h0 s x) (ec20782_6214_1_706 L t p Y ec_h0 s x) (@ec20782_6214_1_138 L (And (ec20782_6214_1_17 t (ec20782_6214_1_651 L t p Y ec_h0 s x) (ec20782_6214_1_660 L t p Y ec_h0 s x)) (And (ec20782_6214_1_624 L t (ec20782_6214_1_650 L t p Y ec_h0 s x) (ec20782_6214_1_674 L t p Y ec_h0 s x)) (And (ec20782_6214_1_666 L t p Y ec_h0 s x (ec20782_6214_1_669 L t p Y ec_h0 s x)) (ec20782_6214_1_634 L t p Y ec_h0 (ec20782_6214_1_675 L t p Y ec_h0 s x) (ec20782_6214_1_662 L t p Y ec_h0 s x))))) (ec20782_6214_1_705 L t p Y ec_h0 s x) Unit (ec20782_6214_1_206 L) (ec20782_6214_1_204 L) (ec20782_6214_1_143 L (ec20782_6214_1_204 L)))

private theorem ec20782_6214_1_715 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (lo : Matrix n n Complex) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (Y_1 : Type) (g : Y_1 → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (y : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) Y_1 g y → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (Prod (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) Y_1) (fun (p_1 : Prod (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) Y_1) ↦ @HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) (ec20782_6214_1_161 L (ec20782_6214_1_680 L t p Y n ec_h0 ec_h2 e s lo x (@Prod.fst Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x)) (@Prod.fst (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) Y_1 p_1))) (ec20782_6214_1_698 L t p Y ec_h0 s x (@Prod.snd Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x)) (@Prod.fst (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) Y_1 p_1)))) (g (@Prod.snd (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) Y_1 p_1))) (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) (@ec20782_6214_1_154 L (@ec20782_6214_1_103 L (@AddMonoidAlgebra.instMul Complex (@Finsupp (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L) (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L)) Nat ec20782_6214_1_18) ec20782_6214_1_11 (@Finsupp.instAdd (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L) (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L)) Nat ec20782_6214_1_30))) (ec20782_6214_1_679 L t p Y n ec_h0 ec_h2 e s lo x) (ec20782_6214_1_706 L t p Y ec_h0 s x)) y) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (lo : Matrix n n Complex) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) ↦ ec20782_6214_1_141 L (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (fun (p_1 : Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) ↦ ec20782_6214_1_161 L (ec20782_6214_1_680 L t p Y n ec_h0 ec_h2 e s lo x (@Prod.fst Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x)) p_1)) (ec20782_6214_1_698 L t p Y ec_h0 s x (@Prod.snd Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x)) p_1))) (@ec20782_6214_1_154 L (@ec20782_6214_1_103 L (@AddMonoidAlgebra.instMul Complex (@Finsupp (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L) (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L)) Nat ec20782_6214_1_18) ec20782_6214_1_11 (@Finsupp.instAdd (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L) (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L)) Nat ec20782_6214_1_30))) (ec20782_6214_1_679 L t p Y n ec_h0 ec_h2 e s lo x) (ec20782_6214_1_706 L t p Y ec_h0 s x)) (ec20782_6214_1_714 L t p Y n ec_h0 ec_h2 e s lo x)

private theorem ec20782_6214_1_716 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (g : Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (y : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) g y → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (Prod (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)))) (fun (p_1 : Prod (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)))) ↦ @HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) (ec20782_6214_1_161 L (ec20782_6214_1_680 L t p Y n ec_h0 ec_h2 e s lo x (@Prod.fst Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x)) (@Prod.fst (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) p_1))) (ec20782_6214_1_698 L t p Y ec_h0 s x (@Prod.snd Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x)) (@Prod.fst (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) p_1)))) (g (@Prod.snd (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) p_1))) (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) (@ec20782_6214_1_154 L (@ec20782_6214_1_103 L (@AddMonoidAlgebra.instMul Complex (@Finsupp (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L) (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L)) Nat ec20782_6214_1_18) ec20782_6214_1_11 (@Finsupp.instAdd (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L) (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L)) Nat ec20782_6214_1_30))) (ec20782_6214_1_679 L t p Y n ec_h0 ec_h2 e s lo x) (ec20782_6214_1_706 L t p Y ec_h0 s x)) y) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) ↦ ec20782_6214_1_715 L t p Y n ec_h0 ec_h2 e s lo x (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)))

private theorem ec20782_6214_1_717 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (y : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) (fun (p_1 : Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) ↦ ec20782_6214_1_161 L (ec20782_6214_1_704 L t p Y ec_h0 s S j load ec_h3 coeff w a b x (@Prod.fst (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)) p_1)) (ec20782_6214_1_699 L t p Y ec_h0 s out ec_h3 c x (@Prod.snd (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)) p_1))) y → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (Prod (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)))) (fun (p_1 : Prod (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)))) ↦ @HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) (ec20782_6214_1_161 L (ec20782_6214_1_680 L t p Y n ec_h0 ec_h2 e s lo x (@Prod.fst Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x)) (@Prod.fst (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) p_1))) (ec20782_6214_1_698 L t p Y ec_h0 s x (@Prod.snd Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x)) (@Prod.fst (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) p_1)))) (ec20782_6214_1_161 L (ec20782_6214_1_704 L t p Y ec_h0 s S j load ec_h3 coeff w a b x (@Prod.fst (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)) (@Prod.snd (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) p_1))) (ec20782_6214_1_699 L t p Y ec_h0 s out ec_h3 c x (@Prod.snd (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)) (@Prod.snd (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) p_1))))) (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) (@ec20782_6214_1_154 L (@ec20782_6214_1_103 L (@AddMonoidAlgebra.instMul Complex (@Finsupp (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L) (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L)) Nat ec20782_6214_1_18) ec20782_6214_1_11 (@Finsupp.instAdd (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L) (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L)) Nat ec20782_6214_1_30))) (ec20782_6214_1_679 L t p Y n ec_h0 ec_h2 e s lo x) (ec20782_6214_1_706 L t p Y ec_h0 s x)) y) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) ↦ ec20782_6214_1_716 L t p Y n ec_h0 ec_h2 e s ec_h3 lo a x fun (p_1 : Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) ↦ ec20782_6214_1_161 L (ec20782_6214_1_704 L t p Y ec_h0 s S j load ec_h3 coeff w a b x (@Prod.fst (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)) p_1)) (ec20782_6214_1_699 L t p Y ec_h0 s out ec_h3 c x (@Prod.snd (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)) p_1))

private theorem ec20782_6214_1_718 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) (fun (p_1 : Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) ↦ ec20782_6214_1_161 L (ec20782_6214_1_704 L t p Y ec_h0 s S j load ec_h3 coeff w a b x (@Prod.fst (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)) p_1)) (ec20782_6214_1_699 L t p Y ec_h0 s out ec_h3 c x (@Prod.snd (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)) p_1))) (ec20782_6214_1_202 L (ec20782_6214_1_702 L t p Y ec_h0 s S j load ec_h3 coeff w a b x) (ec20782_6214_1_693 L t p Y ec_h0 s out ec_h3 c x)) → @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (Prod (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)))) (fun (p_1 : Prod (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)))) ↦ @HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) (ec20782_6214_1_161 L (ec20782_6214_1_680 L t p Y n ec_h0 ec_h2 e s lo x (@Prod.fst Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x)) (@Prod.fst (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) p_1))) (ec20782_6214_1_698 L t p Y ec_h0 s x (@Prod.snd Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x)) (@Prod.fst (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) p_1)))) (ec20782_6214_1_161 L (ec20782_6214_1_704 L t p Y ec_h0 s S j load ec_h3 coeff w a b x (@Prod.fst (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)) (@Prod.snd (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) p_1))) (ec20782_6214_1_699 L t p Y ec_h0 s out ec_h3 c x (@Prod.snd (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)) (@Prod.snd (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) p_1))))) (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) (@ec20782_6214_1_154 L (@ec20782_6214_1_103 L (@AddMonoidAlgebra.instMul Complex (@Finsupp (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L) (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L)) Nat ec20782_6214_1_18) ec20782_6214_1_11 (@Finsupp.instAdd (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L) (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L)) Nat ec20782_6214_1_30))) (ec20782_6214_1_679 L t p Y n ec_h0 ec_h2 e s lo x) (ec20782_6214_1_706 L t p Y ec_h0 s x)) (ec20782_6214_1_202 L (ec20782_6214_1_702 L t p Y ec_h0 s S j load ec_h3 coeff w a b x) (ec20782_6214_1_693 L t p Y ec_h0 s out ec_h3 c x))) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) ↦ ec20782_6214_1_717 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c x (ec20782_6214_1_202 L (ec20782_6214_1_702 L t p Y ec_h0 s S j load ec_h3 coeff w a b x) (ec20782_6214_1_693 L t p Y ec_h0 s out ec_h3 c x))

private theorem ec20782_6214_1_719 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (Prod (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)))) (fun (p_1 : Prod (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)))) ↦ @HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) (ec20782_6214_1_161 L (ec20782_6214_1_680 L t p Y n ec_h0 ec_h2 e s lo x (@Prod.fst Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x)) (@Prod.fst (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) p_1))) (ec20782_6214_1_698 L t p Y ec_h0 s x (@Prod.snd Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x)) (@Prod.fst (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) p_1)))) (ec20782_6214_1_161 L (ec20782_6214_1_704 L t p Y ec_h0 s S j load ec_h3 coeff w a b x (@Prod.fst (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)) (@Prod.snd (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) p_1))) (ec20782_6214_1_699 L t p Y ec_h0 s out ec_h3 c x (@Prod.snd (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x)) (@Prod.snd (Prod Unit (@Subtype Unit (ec20782_6214_1_688 L t p Y ec_h0 s x))) (Prod (Prod (Prod Unit (ec20782_6214_1_58 L p Y (ec20782_6214_1_681 L t p Y ec_h0 s ec_h3 a x))) Unit) (ec20782_6214_1_47 L p Y (ec20782_6214_1_678 L t p Y ec_h0 s x))) p_1))))) (@HMul.hMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instHMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Distrib.toMul (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@instDistribOfSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))))) (@ec20782_6214_1_154 L (@ec20782_6214_1_103 L (@AddMonoidAlgebra.instMul Complex (@Finsupp (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L) (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L)) Nat ec20782_6214_1_18) ec20782_6214_1_11 (@Finsupp.instAdd (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L) (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples L)) Nat ec20782_6214_1_30))) (ec20782_6214_1_679 L t p Y n ec_h0 ec_h2 e s lo x) (ec20782_6214_1_706 L t p Y ec_h0 s x)) (ec20782_6214_1_202 L (ec20782_6214_1_702 L t p Y ec_h0 s S j load ec_h3 coeff w a b x) (ec20782_6214_1_693 L t p Y ec_h0 s out ec_h3 c x))) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (x : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) ↦ ec20782_6214_1_718 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c x (ec20782_6214_1_713 L t p Y ec_h0 s S j load out ec_h3 coeff w a b c x)

private theorem ec20782_6214_1_720 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)), @OAI.NumberTheory.Transcendence.Shared.Einstein.Rep (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (fun (p_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ ec20782_6214_1_455 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (@Sigma.fst (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a) p_1) (@Sigma.snd (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a) p_1)) (@Finset.sum (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Semiring.toAddCommMonoid (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@CommSemiring.toSemiring (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_126 L))) (@Finset.univ (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_223 L t p Y ec_h0 s)) fun (i : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) ↦ ec20782_6214_1_518 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c i) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) ↦ ec20782_6214_1_520 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (ec20782_6214_1_719 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c)

private theorem ec20782_6214_1_721 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (G : (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s) → @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a) → Prop) → Prop) (F : (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) → OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) G a_1) (B : (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) → OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) G b), (G fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.b (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) G a_1 (F a_1)) b) → (G fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) G b (B b)) a_1) → (G fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_221 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (@Sigma.fst (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_351 L t p Y s) a_1) (@Sigma.snd (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_351 L t p Y s) a_1)) (ec20782_6214_1_458 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c b_1)) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Finset.sum (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_119 L) (@Finset.univ (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_180 L t)) (ec20782_6214_1_219 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c)) (ec20782_6214_1_519 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) ↦ ec20782_6214_1_521 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (ec20782_6214_1_720 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c)

private theorem ec20782_6214_1_780 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (F : (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) → OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a) a_1) (B : (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) → OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a) b), (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.b (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a) a_1 (F a_1)) b) → (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a) b (B b)) a_1) → (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_221 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (@Sigma.fst (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_351 L t p Y s) a_1) (@Sigma.snd (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_351 L t p Y s) a_1)) (ec20782_6214_1_458 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c b_1)) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Finset.sum (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_119 L) (@Finset.univ (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_180 L t)) (ec20782_6214_1_219 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c)) (ec20782_6214_1_519 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) ↦ ec20782_6214_1_721 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a)

private theorem ec20782_6214_1_781 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (B : (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) → OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a) b), (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.b (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a) a_1 (ec20782_6214_1_779 L t p Y ec_h0 s ec_h3 a a_1)) b) → (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a) b (B b)) a_1) → (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_221 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (@Sigma.fst (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_351 L t p Y s) a_1) (@Sigma.snd (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_351 L t p Y s) a_1)) (ec20782_6214_1_458 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c b_1)) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Finset.sum (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_119 L) (@Finset.univ (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_180 L t)) (ec20782_6214_1_219 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c)) (ec20782_6214_1_519 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) ↦ ec20782_6214_1_780 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (ec20782_6214_1_779 L t p Y ec_h0 s ec_h3 a)

private theorem ec20782_6214_1_2117 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)), (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.RightPartner.b (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a) a_1 (ec20782_6214_1_779 L t p Y ec_h0 s ec_h3 a a_1)) b) → (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a) b (ec20782_6214_1_2116 L t p Y ec_h0 s ec_h3 a b)) a_1) → (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_221 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (@Sigma.fst (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_351 L t p Y s) a_1) (@Sigma.snd (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_351 L t p Y s) a_1)) (ec20782_6214_1_458 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c b_1)) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Finset.sum (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_119 L) (@Finset.univ (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_180 L t)) (ec20782_6214_1_219 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c)) (ec20782_6214_1_519 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) ↦ ec20782_6214_1_781 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (ec20782_6214_1_2116 L t p Y ec_h0 s ec_h3 a)

private theorem ec20782_6214_1_2118 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)), (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@OAI.NumberTheory.Transcendence.Shared.Einstein.LeftPartner.a (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (@Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a) b (ec20782_6214_1_2116 L t p Y ec_h0 s ec_h3 a b)) a_1) → (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_221 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (@Sigma.fst (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_351 L t p Y s) a_1) (@Sigma.snd (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_351 L t p Y s) a_1)) (ec20782_6214_1_458 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c b_1)) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Finset.sum (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_119 L) (@Finset.univ (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_180 L t)) (ec20782_6214_1_219 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c)) (ec20782_6214_1_519 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) ↦ ec20782_6214_1_2117 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (ec20782_6214_1_575 L t p Y ec_h0 s ec_h3 a)

private theorem ec20782_6214_1_2119 :
    ∀ (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)), (ec20782_6214_1_616 L t p Y ec_h0 s ec_h3 a fun (a_1 : @Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (b_1 : @Sigma (OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx (ec20782_6214_1_211 L t p Y ec_h0 s)) (ec20782_6214_1_222 L t p Y ec_h0 s ec_h3 a)) ↦ @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_221 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (@Sigma.fst (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_351 L t p Y s) a_1) (@Sigma.snd (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_351 L t p Y s) a_1)) (ec20782_6214_1_458 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c b_1)) → @Eq (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (@Finset.sum (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (ec20782_6214_1_119 L) (@Finset.univ (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_180 L t)) (ec20782_6214_1_219 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c)) (ec20782_6214_1_519 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c) :=
  fun (L : Nat) (t : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles) (p : OAI.NumberTheory.Transcendence.CurvePeriods.Pace L) (Y n : Type) (ec_h0 : Fintype Y) (ec_h2 : Fintype n) (e : Function.Embedding n (OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane L)) (s : Nat) (S : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script L t p Y ec_h0 s (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (j : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep L) (load : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Pos t → Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (out : Matrix (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rear L t p Y) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft L t p Y) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L)) (ec_h3 : @NeZero Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass) (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M L p)) (lo : Matrix n n Complex) (coeff : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Call L t p Y ec_h0 s → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck L t p → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Env L p Y ec_h0 → @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) s (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) → OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly L) (w : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.W (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (a : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.A (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (b : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.B (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) (c : OAI.NumberTheory.Transcendence.CurvePeriods.Shape.C (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format L t p Y ec_h0 s ec_h3)) ↦ ec20782_6214_1_2118 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c fun (x11 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.D t) (x12 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x2 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L) (x : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₀ L p Y) (x_1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁ L p Y) (x11_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.P t) (x12_1 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer L p) (x2_1 : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks t L) (x_2 : @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Key L p (ec20782_6214_1_124 s)) ↦ @Eq.refl (@Sigma (Prod (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track t) (OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest t L)) (ec20782_6214_1_198 L t p Y s)) (ec20782_6214_1_200 L t p Y s (ec20782_6214_1_84 L t (ec20782_6214_1_50 t x11 x12) x2) (ec20782_6214_1_192 L t p Y s x (ec20782_6214_1_190 L t p Y s x_1 (ec20782_6214_1_186 L t p s (ec20782_6214_1_95 L t p (ec20782_6214_1_69 L t p x11_1 x12_1) x2_1) (ec20782_6214_1_181 L p s (ec20782_6214_1_184 L p s (ec20782_6214_1_162 L p s x_2 ec20782_6214_1_60)) Unit.unit)))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem realize_regular {lo : Matrix n n ℂ}
    (hmid : ∀ b z z', Covered e lo (s+1) (cut (mid b) z' z)) :
    Res (tmul (raw p (s + 1) e lo) (C ∘ regMesh t p Y))
      (S.output j load mid out) := by
  classical
  choose coeff hc using hmid
  simp only [cut_apply] at hc
  let wires := mesh t.D (regWB t L) (regAB t p Y) (regBC t p Y)
  let refill (d : t.D) (l : regWB t L) := (t.expose j).symm ((d, l.1), l.2)
  let q : ((scalarShape p (s+1)).prod wires).Local fmt 𝕡 := .mk
    (fun w w' ↦ S.send (refill w.2.1 w.2.2) w'.2)
    (fun a a' ↦ ∑ i,
      if a.1 = s₀ i ∧ a.2.2 = (y₀ i, a'.2.2, a.2.1) then source load a' i a.2.1 else 0)
    (fun b b' ↦
      let ab := b.2.1
      let wb := b.2.2.1
      let bc := b.2.2.2
      coeff b' (ab.2.1, refill ab.2.2 wb) bc.2 bc.1 ab.1 b.1)
    (fun c c' ↦ ∑ i, if c.1 = s₁ i ∧ c.2.1 = y₁ i then out (rear c') (i, c.2.2) else 0)
  refine ⟨q, ?_⟩
  funext x
  rcases x with ⟨w, a, b, c⟩
  rw [expansion']
  simp_rw [Fintype.sum_prod_type (α₁ := K₁ p Y), hc]
  simp only [Shape.act, tmul, split, Equiv.coe_fn_mk, Local.kernel, q, Local.w_mk, Local.a_mk,
    Local.b_mk, Local.c_mk, Function.comp_apply, regMesh, meshTensor, map_meshTensorOver]
  simp only [meshTensorOver, wires, refill]
  exact (by rename_i ec_h0 ec_h1 ec_h2 ec_h3; exact (ec20782_6214_1_2119 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c (ec20782_6214_1_349 L t p Y n ec_h0 ec_h2 e s S j load out ec_h3 lo coeff w a b c)))

end

variable [NeZero (M p)]

theorem sum_terms (e : n ↪ Lane L) (A : Matrix GIdx GIdx 𝕡) :
    exportTensor (S.playAll e A) = ∑ j, exportTensor (S.playOne e A j) := by
  funext x
  simp only [exportTensor, playAll, Matrix.sum_apply, Finset.sum_apply]

theorem sum_thin {D : Type} [Fintype D] (e : n ↪ Lane L)
    (U : Matrix GIdx D 𝕡) (V : Matrix D GIdx 𝕡) :
    Res (C ∘ thin t p Y D) (exportTensor (S.playAll e (U * V))) := by
  rw [thin, map_tmul, sum_terms]
  exact res_broadcast _ (fun _ ↦ S.term_thin_q847 ..)

theorem sum_regular {lo : Matrix n n ℂ} {G : t.Pos → StageGauge L Y} {F : Matrix GIdx GIdx 𝕡}
    (h : ∀ j b x y, Covered e lo (s+1) (cut (S.between G e j b * play j F) x y)) :
    Res (tmul (raw p (s+1) e lo) (C ∘ regular t p Y))
      (exportTensor (S.playAll e (gauged t p G F))) := by
  rw [regular, map_tmul, sum_terms]
  apply (res_assoc' ..).trans
  apply res_broadcast
  intro i
  rw [funext (S.gauged_one G F e i)]
  exact S.realize_regular i (S.loadAt G) (fun b ↦ S.between G e i b * play i F)
    (S.unload G i) (fun _ _ _ ↦ h ..)

variable {S}

open scoped Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

theorem Legal.low {E : Exchange t p Y e s hi} (hS : S.Legal E)
    (room : Room p s) (allow : Allowance t p Y s)
    {lo : Matrix n n ℂ} {A : Matrix GIdx GIdx 𝕡}
    (hA : LowExchange p e s lo E.move A) :
    ∃ B : Matrix GIdx GIdx 𝕡, ‖A - B‖ ≤ gateError p ∧
      LowModel p s Y (t.bundle p) e lo (exportTensor (S.playAll e B)) := by
  obtain ⟨G, F, X, hG, hF, hX, he⟩ := hA
  obtain ⟨D, i, hc, U, V, rfl⟩ := hX
  refine ⟨_, he, _, _, ?_, ⟨_, _, allow.reg, S.sum_regular (hS.covered room hG hF)⟩,
    ⟨_, _, allow.thin hc, S.sum_thin e U V⟩⟩
  funext x
  simp only [exportTensor, playAll, playOne_add, Finset.sum_add_distrib, Pi.add_apply,
    Matrix.add_apply]

end Script
end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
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
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Tensor_Price_Basic
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

theorem tp_wire (s t : S) (X : Type) [Finite X] :
    TP (Layout.wire s t X) (wire X ℂ) (dist s t * bits X) :=
  (supply_wire ..).tp

namespace TP

theorem mono (h : TP L T p) (hp : p ≤ q) : TP L T q := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  exact hn.mono (by gcongr) le_rfl

theorem congr (h : TP L T p) (e : ∀ x, T x = T' x) : TP L T' p := funext e ▸ h

theorem mul [Finite X] (h : TP L T p) (k : TP L T' q) :
    TP L (fun x => T x * T' x) (p + q) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with n hn kn
  have e : tpow (fun x => T x * T' x) n = fun x => tpow T n x * tpow T' n x := by
    funext x; simp [Finset.prod_mul_distrib]
  rw [e]
  exact (hn.mul kn).mono (le_of_eq (by ring)) (le_of_eq (by ring))

theorem tmul [Finite X] [Finite Y] (h : TP L T p) (k : TP M U q) :
    TP (L.prod M) (tmul T U) (p + q) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))

end TP

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Seed_Price
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

theorem exp_bits_bound (A : Type) [Fintype A] :
    (Fintype.card A : ℝ) ≤ Real.exp (bits A) := by
  apply le_trans (card_le_rpow_bits _)
  rw [Real.rpow_def_of_pos (by norm_num)]
  exact Real.exp_le_exp.mpr (mul_le_of_le_one_left (bits_nonneg _) (by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using Real.log_le_sub_one_of_pos
      (by norm_num : (0 : ℝ) < 2)))

/-! ## Layout restriction and price bounds -/

variable {T T' : X.Idx → ℂ} {U : Y.Idx → ℂ} {s t p q : ℝ}

theorem Price.tp (h : Price L T p) : TP (layout L X) T p := h

theorem Price.mono (h : Price L T p) (hp : p ≤ q) : Price L T q :=
  h.tp.mono hp

theorem Price.congr (h : Price L T p) (e : ∀ x, T x = T' x) : Price L T' p :=
  h.tp.congr e

theorem Price.mul (h : Price L T p) (k : Price L T' q) : Price L (T * T') (p + q) :=
  h.tp.mul k.tp

theorem Price.prod (h : Price L T p) (k : Price L U q) :
    Price L (tmul T U) (p + q) :=
  (h.tp.tmul k.tp).pull (f := split X Y) (fun s x y => (layout_split L X Y s x y).mp)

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

theorem passive_mesh : Passive L (meshTensor WA WB AB BC)
    (2 * (bits WA + bits WB + bits AB + bits BC))
    ((19 + 1.11 * Pace.bend L) * bits WA + 20 * bits WB + bits AB + 20 * bits BC) where
  card := by
    rw [show 2 * (bits WA + bits WB + bits AB + bits BC) =
      (bits WA + bits WB) + ((bits WA + bits AB) +
        ((bits AB + (bits WB + bits BC)) + bits BC)) by ring]
    simp only [Idx, mesh, Fintype.card_prod, Nat.cast_mul, Real.exp_add]
    gcongr <;> apply exp_bits_bound
  norm x := by
    apply le_trans _ (Real.one_le_exp (by
      have := bits_nonneg WA; have := bits_nonneg WB
      have := bits_nonneg AB; have := bits_nonneg BC
      positivity))
    unfold meshTensor meshTensorOver
    split <;> simp
  integer x := by unfold meshTensor meshTensorOver; split <;> simp
  price := price_mesh L WA WB AB BC

end mesh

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

end Passive

/-! ## Starting certificates -/

/-! ## The ABC bypass protocol -/

/-! ## An exact-price network

Two payload wires AB, BC and a through-wire WC, as in the seed
bundle. Note W–B–C are collinear, so we aren't losing nominal
price by passing straight through.
-/

/-! ## Width and sums -/

/-! ## Degeneration to a face -/

open Filter Topology

/-! ## A three-site resource

An equality label shared on WAB. The cost per bit is at most
20 + 0.555γ. We don't need to treat this label as a price-obstruction
target: instead it will be spent as the
"catalyst" payment to yield exact-price targets made out of wires.
-/

end OAI.NumberTheory.Transcendence.CurvePeriods.Shape
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Allowance
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.act_one _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recovery price accounting

Following paper 6 §i18, we check the budgets. For the regular term
only the bare wire and slow/head-inventory costs are allowed, plus a
small overhead. For the rank-loss term we may also spend the gathers of
scalar resources; we still need a saving. Two points requiring close
estimates are the moment-code loss and the change between slow-clock
masks; we need both losses in *total* (over all tracks and samples)
to be small even in bits.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

set_option maxSynthPendingDepth 4
open Filter Pace Seed Tiles Shape
open OAI.NumberTheory.Transcendence.Tensor (bits bits_eq bits_prod bits_congr bits_nonneg bits_subsingleton)

variable {L : ℕ} {t : Tiles} {p : Pace L} {Y : Type} [Fintype Y]

section
variable {U V : Type} [Fintype U] [Fintype V]

private theorem log2_lb : (1/2 : ℝ) ≤ Real.log 2 := by
  linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem log2_ub : Real.log 2 ≤ 1 := by
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem bits_le {b : ℝ} (hb : 0 ≤ b)
    (h : (Fintype.card U : ℝ) ≤ Real.exp (Real.log 2 * b)) :
    bits U ≤ b := by
  rcases isEmpty_or_nonempty U with _|_
  · rwa [bits_subsingleton]
  rw [bits_eq, Real.logb, div_le_iff₀ (Real.log_pos (by norm_num)), mul_comm]
  exact (Real.log_le_iff_le_exp (by positivity)).mpr h

private theorem card_bits [Nonempty U] :
    Real.exp (Real.log 2 * bits U) = (Fintype.card U : ℝ) := by
  rw [bits_eq, Real.logb, mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne', Real.exp_log]
  positivity

private theorem bits_increase [Nonempty V] {d : ℝ} (hd : 0 ≤ d)
    (h : (Fintype.card U : ℝ) ≤ Fintype.card V * Real.exp d) :
    bits U ≤ bits V + 2 * d := by
  apply bits_le (add_nonneg (bits_nonneg V) (by positivity))
  rw [mul_add, Real.exp_add, card_bits]
  refine h.trans ?_
  gcongr
  linarith only [mul_le_mul_of_nonneg_right log2_lb hd]

private theorem bits_mono [Nonempty V] (h : Fintype.card U ≤ Fintype.card V) :
    bits U ≤ bits V := by
  apply bits_le (bits_nonneg _)
  simpa [card_bits] using h

private theorem bits_pow {n : ℕ} (h : Fintype.card U ≤ 2 ^ n) :
    bits U ≤ n := by
  apply bits_le (by positivity)
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  exact_mod_cast h

end

private theorem choose_scale {n k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hn : (n : ℝ) ≤ k * Real.exp δ) (d : ℕ) :
    ((n+d).choose d : ℝ) ≤ (k+d).choose d * Real.exp (d * δ) := by
  have hs (i : ℕ) :
      ((n+1).ascFactorial i : ℝ) ≤ (k+1).ascFactorial i * Real.exp (i * δ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      simp only [Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_succ,
        add_mul _ _ δ, one_mul, Real.exp_add]
      refine (mul_le_mul (b := (k + 1 + i : ℝ) * Real.exp δ) ?_ ih
        (by positivity) (by positivity)).trans ?_
      · linarith only [hn, mul_le_mul_of_nonneg_left (Real.one_le_exp hδ)
          (by positivity : 0 ≤ (i : ℝ) + 1)]
      · exact le_of_eq (by ring)
  specialize hs d
  simp only [Nat.ascFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_assoc] at hs
  exact le_of_mul_le_mul_left hs (by positivity)

theorem eventually_env (Y : Type) [Fintype Y] :
    ∀ᶠ L in atTop, ∀ p : Pace L, bits (Env p Y) ≤ bits (SlowMono p Y) + 1 := by
  filter_upwards [tendsto_m.eventually (eventually_ge_atTop (6 * Fintype.card Y))]
    with L hL p
  let a : ℝ := m L
  have ha : 1 ≤ a := by unfold a; exact_mod_cast m_pos L
  have ha' : 0 < a := by positivity
  let δ := 3 / a ^ 99
  have hd : 0 ≤ δ := by unfold δ; positivity
  rw [Env, SlowMono, Tensor.bits_pi, Tensor.bits_pi]
  have hs (i : Samples L) : bits (Simplex Y ((cMask p Y).total i)) ≤
      bits (Simplex Y (slowLen p i)) + 2 * (Fintype.card Y * δ) := by
    apply bits_increase (by positivity)
    rw [Simplex.card, Simplex.card]
    apply choose_scale hd
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp δ) (by positivity))
    simp only [cMask, slowLen, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    change a^100 * _ + 3 * a * _ ≤ a^100 * _ * (3 / a^99 + 1)
    exact le_of_eq (by field_simp <;> ring)
  refine (Finset.sum_le_sum (fun i _ ↦ hs i)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  gcongr
  have hn : 6 * (Fintype.card Y : ℝ) ≤ a := by unfold a; exact_mod_cast hL
  unfold δ
  field_simp
  change a * _ * _ * _ ≤ _
  refine le_trans ?_ (pow_le_pow_right₀ ha (by decide : 2 ≤ 99))
  linarith only [mul_le_mul_of_nonneg_left hn ha'.le]

theorem spare_mul (L : ℕ) : (spare L : ℝ) * lam L ^ 30 = 1 := by
  simp only [spare, lam, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  exact mul_inv_cancel₀ (by positivity)

/-- Cost of going from the moment-code dimension to raw tracks. -/
theorem track_bits (h : t.Good L) :
    bits (t.Tracks L) ≤ bits (t.Code L) + 4 := by
  have hl := lam_pos L
  have hs : bits t.P ≤ bits t.Start + 2 * lam L ^ 50 := by
    refine bits_increase (by positivity) (h.full.trans ?_)
    rw [add_comm]
    gcongr
    exact Real.add_one_le_exp _
  rw [Code, wire, ← bits_congr (Fintype.equivFin _), Tracks, Origins,
    Tensor.bits_pi, Tensor.bits_pi]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Track, bits_prod]
  have h30 := pow_le_pow_of_le_one hl.le (lam_le_one L) (by decide : 30 ≤ 50)
  have he : (copies L : ℝ) * lam L^50 ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left h30 (by positivity)).trans ?_
    rw [copies, Nat.cast_add, Nat.cast_one, add_mul, spare_mul]
    linarith only [pow_le_one₀ (n := 30) hl.le (lam_le_one L)]
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (copies L)), he]

theorem bits_split (t : Tiles) (L : ℕ) :
    bits (t.Tracks L) = bits t.Track + bits (t.Rest L) := by
  rw [bits_congr (t.expose (L := L) ⟨0, Nat.succ_pos _⟩), bits_prod]

theorem eventually_bend :
    ∀ᶠ L in atTop, ∀ t : Tiles, t.Good L →
      bend L * bits t.D ≤ 1 ∧ bend L * bits t.Track ≤ 1 + R L := by
  filter_upwards [(bend_small 40).eventually (ge_mem_nhds zero_lt_one)] with L hL t h
  have hc := mul_le_mul_of_nonneg_left (bits_pow h.coarse) (bend_nonneg L)
  rw [Nat.cast_mul, Nat.cast_pow, mul_comm (m L : ℝ), ← mul_assoc] at hc
  refine ⟨hc.trans hL, ?_⟩
  rw [Track, bits_prod, mul_add, ← bend_mul_H]
  exact add_le_add (hc.trans hL)
    (mul_le_mul_of_nonneg_left (bits_pow h.payload) (bend_nonneg L))

theorem eventually_broadcast :
    ∀ᶠ L in atTop, 1000 + 41 * bits (Rep L) ≤ (L : ℝ) ^ 10 ∧
      (L : ℝ) ^ 10 ≤ R L := by
  filter_upwards [eventually_ge_atTop 10] with L hL
  have h : bits (Rep L) ≤ ((L^2 * 30 + 1 : ℕ) : ℝ) := by
    apply bits_pow
    rw [Fintype.card_fin, copies, spare, ← pow_mul, pow_succ _ (_*30)]
    rw [mul_two]; gcongr; exact Nat.one_le_pow _ _ (by decide)
  push_cast at h
  have hl : (10 : ℝ) ≤ L := by exact_mod_cast hL
  rw [R, Nat.cast_pow]
  refine ⟨?_, pow_le_pow_right₀ (by linarith) (by decide)⟩
  have he : (L : ℝ)^2 * 10^8 ≤ (L : ℝ)^2 * L^8 := by gcongr
  linarith only [h, he, one_le_pow₀ (n := 2) (show (1 : ℝ) ≤ L by linarith)]

private theorem bits_receipt {U V : Type} [Fintype U] [Fintype V] [Nonempty V] {w : ℝ}
    (hw : 0 ≤ w) (hv : Real.exp w ≤ Fintype.card V)
    (hu : (Fintype.card U : ℝ) ≤ Real.exp (-w) * Fintype.card V) :
    bits U ≤ bits V - w := by
  rw [← card_bits, Real.exp_le_exp] at hv
  apply bits_le (sub_nonneg.mpr <| hv.trans
    (mul_le_of_le_one_left (bits_nonneg _) log2_ub))
  rw [mul_sub, sub_eq_add_neg, add_comm, Real.exp_add, card_bits]
  refine hu.trans ?_
  gcongr
  exact mul_le_of_le_one_left hw log2_ub

theorem rank_bits [NeZero (M p)] {D : Type} [Fintype D]
    (hM : Real.exp (100 * R L) ≤ M p)
    (hD : (Fintype.card D : ℝ) ≤
      Real.exp (-100 * (R L : ℝ)) * Fintype.card (t.GateIdx p Y)) :
    bits D ≤ bits (K₀ p Y) + (bits (t.Head p) + bits t.Track) - 100 * R L := by
  rw [neg_mul] at hD
  have hv : M p ≤ Fintype.card (t.GateIdx p Y) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    exact (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans
      ((Nat.le_mul_of_pos_right _ Fintype.card_pos).trans (Nat.le_mul_of_pos_left _ Fintype.card_pos))
  rw [← bits_prod, ← bits_prod]
  exact bits_receipt (by positivity) (hM.trans (by exact_mod_cast hv)) hD

private theorem K_bits' {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [Nonempty U]
    (h : Fintype.card U ≤ Fintype.card (V × W)) :
    bits U ≤ bits V + bits W := by
  obtain ⟨v,w⟩ := Fintype.card_pos_iff.mp (Fintype.card_pos.trans_le h) |>.some
  have : Nonempty V := ⟨v⟩
  have : Nonempty W := ⟨w⟩
  rw [← bits_prod]
  exact bits_mono h

theorem passive
    (WA WB AB BC : Type) [Fintype WA] [Fintype WB] [Fintype AB] [Fintype BC]
    {cost size : ℝ}
    (hs : 2 * cost ≤ size)
    (h : (19 + 1.11 * bend L) * bits WA + 20 * bits WB + bits AB + 20 * bits BC +
      41 * bits (Rep L) ≤ cost) :
    Passive L (tmul (meshTensor WA WB AB BC) (broadcast (Rep L))) size cost := by
  apply ((passive_mesh ..).prod (passive_mesh L Unit (Rep L) (Rep L) (Rep L))).mono
  · rw [bits_subsingleton Unit]
    linarith only [h, hs, bits_nonneg WA, bits_nonneg WB, bits_nonneg BC, bits_nonneg (Rep L),
      mul_nonneg (bend_nonneg L) (bits_nonneg WA)]
  · rw [bits_subsingleton Unit]
    linarith only [h]

theorem pot_eq (t : Tiles) (p : Pace L) (Y : Type) [Fintype Y] [NeZero (M p)] :
    ((t.bundle p).shape p Y).gather = pot t p Y := by
  change 20 * bits (t.Code L) + bits (SlowMono p Y × t.Head p) +
    20 * bits (SlowMono p Y × t.Head p × t.Code L) = _
  simp only [bits_prod, pot]
  ring

theorem packet_eq (p : Pace L) (s : ℕ) :
    (scalarShape p s).gather = packet p := by
  change 20 * bits Unit + bits (S₀ p) + 20 * bits (S₁ p) = _
  rw [bits_subsingleton Unit, mul_zero, zero_add, packet]

private theorem small_bits {U : Pace L → Type} [∀ p, Fintype (U p)]
    (h : Sublight (fun p ↦ (Fintype.card (U p) : ℝ))) :
    ∀ᶠ p in fast L, bits (U p) ≤ p.light / 1000 := by
  filter_upwards [h.bound (show (0 : ℝ) < 1/2000 by norm_num)] with p hp
  have := p.light_pos
  apply bits_le (by positivity)
  refine hp.trans (Real.exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right log2_lb this.le]

theorem eventually_small_costs (t : Tiles) (L : ℕ) (Y : Type) [Fintype Y] :
    ∀ᶠ p in fast L, ∀ [NeZero (M p)],
      2 * regularCost p Y (t.bundle p) ≤ p.light ∧
      ∀ s, 2 * thinCost p s Y (t.bundle p) ≤ p.light := by
  filter_upwards [small_bits (t.sublight_head L), small_bits (slowMono_sublight Y L),
    small_bits (scalar_A_sublight L 0), small_bits (scalar_C_sublight L 0),
    (tendsto_light L).eventually (eventually_ge_atTop (1000 * bits (t.Code L))),
    (tendsto_light L).eventually (eventually_ge_atTop (1000 * (L : ℝ)^10))]
    with p hd hs ha hc hw hl _
  change bits (S₀ p) ≤ _ at ha
  change bits (S₁ p) ≤ _ at hc
  simp only [regularCost, thinCost, pot_eq, packet_eq, packet, pot, forall_const]
  constructor <;> linarith [p.light_pos, Nat.cast_nonneg (α := ℝ) (R L)]

theorem eventually_allowance (Y : Type) [Fintype Y] :
    ∀ᶠ L in atTop, ∀ t : Tiles, t.Good L → ∀ᶠ p in fast L, ∀ [NeZero (M p)],
      ∀ s, Allowance t p Y s := by
  filter_upwards [eventually_env Y, eventually_bend, eventually_broadcast]
    with L hE hB hc t ht
  obtain ⟨hc, hr⟩ := hc
  obtain ⟨hd, hp⟩ := hB t ht
  filter_upwards [eventually_small_costs t L Y,
    (tendsto_natCast_atTop_atTop.comp (tendsto_M L)).eventually
      (eventually_ge_atTop (Real.exp (100 * R L)))]
    with p hs hM _ s
  have hw := track_bits ht
  have hx := bits_split t L
  constructor
  · apply passive _ _ _ _ hs.1
    simp only [regWB, regAB, regBC, Deck, regularCost, pot_eq, pot, bits_prod]
    linarith only [hc, hE p, hd, hw, hx, (show bits t.Track = _ from bits_prod t.D t.P)]
  · intro D _ hD
    apply passive _ _ _ _ (hs.2 s)
    rw [thinCost, pot_eq, pot, packet_eq, packet, bits_prod (K₁ p Y), bits_prod (t.Head p)]
    linarith only [hc, hr, hE p, hp, hw, hx, rank_bits hM hD,
      K_bits' (card_K₀ p Y), K_bits' (card_K₁ p Y), Nat.cast_nonneg (α := ℝ) (R L)]

theorem eventually_small (t : Tiles) (L : ℕ) :
    ∀ᶠ p in fast L, ∀ [NeZero (M p)], (t.bundle p).Small p := by
  filter_upwards [((t.sublight_head L).mul (Sublight.const (Fintype.card (t.Code L)))).bound
    (show (0 : ℝ) < 1/100 by norm_num)] with p hp _
  rwa [Bundle.Small, div_eq_inv_mul, ← one_div]

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_Matrix_Precise
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Precision budgets

A submultiplicative norm on pairs of matrices controlling both
size and accuracy, with tunable precision parameter.

`Precise c s A B` uses logarithmic parameters for precision `c`
and overall size `s`. It entails operator norm bounds:

* `‖A‖, ‖B‖ ≤ exp s` and
* `‖A - B‖ ≤ exp (s - c)`.

It follows from such bounds with a constant amount of slack on
size. It composes cleanly: matrix multiplication or Kronecker
product add size budgets for fixed precision. We set up the bound
rowwise so as to work well with blocks.

See also `OAI.NumberTheory.Transcendence.MatrixApprox.Near` for approximation up to
rank, with entrywise bounds instead and a different trade-off.
-/

section
noncomputable section

namespace Matrix

open Real (exp)
open Finset
open scoped Matrix.Norms.Operator Kronecker

variable {m n p q R S ι : Type*}
variable {c c' s t : ℝ}

section

variable [SeminormedAddCommGroup R] (c) (a b u v : R)

theorem pairWeight_comm : pairWeight c a b = pairWeight c b a := by
  rw [pairWeight, pairWeight, max_comm, norm_sub_rev]

theorem pairWeight_nonneg : 0 ≤ pairWeight c a b := by unfold pairWeight; positivity
theorem norm_le_pairWeight : ‖a‖ ≤ pairWeight c a b :=
  le_add_of_le_of_nonneg (le_max_left ..) (by positivity)

theorem scaled_le_pairWeight : exp c * ‖a - b‖ ≤ pairWeight c a b :=
  le_add_of_nonneg_left (by positivity)

theorem pairWeight_le : pairWeight c a b ≤ ‖a‖ + (1 + exp c) * ‖a - b‖ := by
  rw [pairWeight, norm_sub_rev, add_mul, one_mul, ← add_assoc]
  exact add_le_add_left (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (norm_le_norm_add_norm_sub' _ _)) _

theorem pairWeight_add :
    pairWeight c (a + u) (b + v) ≤ pairWeight c a b + pairWeight c u v := by
  unfold pairWeight
  rw [add_add_add_comm, ← mul_add, add_sub_add_comm]
  gcongr
  · apply max_le <;> refine (norm_add_le ..).trans ?_ <;> gcongr <;> simp
  · exact norm_add_le ..

theorem pairWeight_sum (u : Finset ι) (a b : ι → R) :
    pairWeight c (∑ i ∈ u, a i) (∑ i ∈ u, b i) ≤ ∑ i ∈ u, pairWeight c (a i) (b i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert i u hi ih =>
    rw [sum_insert hi, sum_insert hi, sum_insert hi]
    exact (pairWeight_add ..).trans (add_le_add_right ih _)

end

theorem pairWeight_mul [NonUnitalSeminormedRing R] (c : ℝ) (a b u v : R) :
    pairWeight c (a * u) (b * v) ≤ pairWeight c a b * pairWeight c u v := by
  unfold pairWeight
  rw [add_mul, mul_add, add_assoc]
  refine add_le_add (max_le ?_ ?_) ?_
  · refine (norm_mul_le ..).trans ?_
    gcongr <;> simp
  · refine (norm_mul_le ..).trans ?_
    gcongr <;> simp
  · rw [mul_left_comm _ (exp c), mul_assoc, ← mul_add, ← sub_add_sub_cancel _ (a * v),
        ← mul_sub, ← sub_mul]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    refine (norm_add_le ..).trans (add_le_add ((norm_mul_le ..).trans ?_)
      ((norm_mul_le ..).trans ?_))
    · gcongr; exact le_max_left ..
    · gcongr; exact le_add_of_le_of_nonneg (le_max_right ..) (by positivity)

namespace Precise

variable [Fintype n]

section

variable [SeminormedAddCommGroup R] {A B : Matrix m n R}

theorem mono (h : Precise c s A B) (hst : s ≤ t) : Precise c t A B :=
  fun i => (h i).trans (Real.exp_le_exp.mpr hst)

theorem symm (h : Precise c s A B) : Precise c s B A :=
  fun i => le_trans (sum_le_sum fun _ _ => (pairWeight_comm ..).le) (h i)

section

variable [Fintype m]

theorem refl (ha : ‖A‖ ≤ exp s) : Precise c s A A := by
  intro i
  simpa using (A.row_le_opNorm i).trans ha

omit [Fintype n] in
theorem one [One R] [NormOneClass R] [DecidableEq m] :
    Precise c 0 (1 : Matrix m m R) 1 :=
  refl (by rw [Real.exp_zero]; exact opNorm_one_le)

theorem left (h : Precise c s A B) : ‖A‖ ≤ exp s :=
  (opNorm_le_iff (Real.exp_pos _).le).mpr fun i =>
    (sum_le_sum fun _ _ => norm_le_pairWeight ..).trans (h i)

theorem right (h : Precise c s A B) : ‖B‖ ≤ exp s := h.symm.left

theorem error (h : Precise c s A B) : ‖A - B‖ ≤ exp (s - c) := by
  refine (opNorm_le_iff (Real.exp_pos _).le).mpr fun i => ?_
  rw [Real.exp_sub, le_div_iff₀' (Real.exp_pos _), mul_sum]
  exact (sum_le_sum fun _ _ => scaled_le_pairWeight ..).trans (h i)

theorem of_norm (h : ‖A‖ + (1 + exp c) * ‖A - B‖ ≤ exp s) : Precise c s A B := by
  refine fun i => (sum_le_sum fun _ _ => pairWeight_le ..).trans (le_trans ?_ h)
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add (A.row_le_opNorm i)
    (mul_le_mul_of_nonneg_left ((A - B).row_le_opNorm i) (by positivity))

/-- Start a precision budget from ordinary operator norm bounds,
spending two units of overhead. -/
theorem of_error (hc : 0 ≤ c) (h : ‖A‖ ≤ exp s) (he : ‖A - B‖ ≤ exp (s - c)) :
    Precise c (s + 2) A B := by
  apply of_norm
  calc
    _ ≤ exp s + (1 + exp c) * exp (s - c) := by gcongr
    _ ≤ exp s * (2 + 1) := by
      rw [add_mul, one_mul, ← Real.exp_add, add_sub_cancel]
      linarith [Real.exp_le_exp.mpr (sub_le_self s hc)]
    _ ≤ exp (s + 2) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le

end

theorem sum {A B : ι → Matrix m n R} {u : Finset ι} {f : ι → ℝ}
    (h : ∀ k ∈ u, Precise c (f k) (A k) (B k)) (hf : ∑ k ∈ u, exp (f k) ≤ exp s) :
    Precise c s (∑ k ∈ u, A k) (∑ k ∈ u, B k) := by
  intro i
  simp only [Matrix.sum_apply]
  refine (sum_le_sum fun _ _ => pairWeight_sum ..).trans ?_
  rw [sum_comm]
  exact (sum_le_sum fun k hk => h k hk i).trans hf

theorem submatrix [Fintype q] (h : Precise c s A B)
    (u : p → m) {v : q → n} (hv : Function.Injective v) :
    Precise c s (A.submatrix u v) (B.submatrix u v) := by
  intro i
  let f j := pairWeight c (A (u i) j) (B (u i) j)
  simpa only [sum_map] using! (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.map ⟨v, hv⟩)) (f := f)
    (fun _ _ _ => pairWeight_nonneg ..)).trans (h (u i))

theorem map_bound [SeminormedAddCommGroup S] (h : Precise c s A B)
    {F : Type*} [FunLike F R S] [AddMonoidHomClass F R S] (f : F)
    (hf : ∀ x, ‖f x‖ ≤ exp t * ‖x‖) :
    Precise c (t + s) (A.map f) (B.map f) := by
  intro i
  rw [Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h i) (Real.exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [pairWeight, pairWeight, map_apply, map_apply, ← map_sub, mul_add,
    mul_left_comm (exp t), mul_max_of_nonneg _ _ (Real.exp_pos _).le]
  exact add_le_add (max_le_max (hf _) (hf _))
    (mul_le_mul_of_nonneg_left (hf _) (Real.exp_pos _).le)

theorem map [SeminormedAddCommGroup S] (h : Precise c s A B)
    {F : Type*} [FunLike F R S] [AddMonoidHomClass F R S] (f : F)
    (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    Precise c s (A.map f) (B.map f) := by
  simpa using h.map_bound (t := 0) f (by simpa)

theorem blockDiagonal [Fintype p] [DecidableEq p] {A B : p → Matrix m n R}
    (h : ∀ k, Precise c s (A k) (B k)) :
    Precise c s (blockDiagonal A) (blockDiagonal B) := by
  rintro ⟨i, k⟩
  rw [Fintype.sum_prod_type_right, sum_eq_single_of_mem k (mem_univ _)]
  · simpa using h k i
  intro l _ hl
  simp [blockDiagonal_apply, Ne.symm hl]

end

section

variable [NonUnitalSeminormedRing R] {A B : Matrix m n R} [Fintype q]

theorem mul {A' B' : Matrix n q R}
    (h : Precise c s A B) (h' : Precise c t A' B') :
    Precise c (s + t) (A * A') (B * B') := by
  intro i
  rw [Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h i) (Real.exp_pos _).le)
  refine (sum_le_sum fun _ _ => pairWeight_sum ..).trans ?_
  rw [sum_comm, sum_mul]
  apply sum_le_sum
  intro k _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h' k) (pairWeight_nonneg ..))
  rw [mul_sum]
  exact sum_le_sum fun _ _ => pairWeight_mul ..

theorem kronecker {A' B' : Matrix p q R}
    (h : Precise c s A B) (h' : Precise c t A' B') :
    Precise c (s + t) (A ⊗ₖ A') (B ⊗ₖ B') := by
  rintro ⟨i, k⟩
  rw [Real.exp_add]
  refine le_trans ?_ (mul_le_mul (h i) (h' k)
    (sum_nonneg fun _ _ => pairWeight_nonneg ..) (Real.exp_pos _).le)
  rw [Fintype.sum_prod_type, sum_mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => pairWeight_mul ..

end

open OAI.NumberTheory.Transcendence.MatrixApprox

end Precise
end Matrix
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Tracking
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.act_one _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Script arithmetic budgets and precision

Tracking ideal behavior at arbitrary places through arithmetic plays.
We combine height and precision budgets. If each knob is tracked,
then so is the whole play; we only need this once for each witness
view.
-/
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Tiles Filter MvPolynomial
open scoped Matrix Matrix.Norms.Operator Kronecker OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxSynthPendingDepth 4

variable {L : ℕ} {p : Pace L} {σ : qbar →+* ℂ}
local notation "𝕡" => Poly L
local notation "𝕢" => ArithPoly L

section
variable {U V W X : Type} [Fintype U] [Fintype V] [Fintype W] [Fintype X]

namespace TracksAt
variable {A : Matrix U V (ArithPoly L)} {B : Matrix U V (Poly L)}
  {h h' : ℝ} {d d' : qbar}

theorem exactView (ha : Budget h d A) :
    TracksAt p σ h d A (A.map (map σ)) :=
  ⟨ha, .refl (ha.house σ)⟩

theorem fromBudget (ha : Budget h d A) (hh : 0 ≤ h)
    (he : ‖A.map (map σ) - B‖ ≤ gateError p) :
    TracksAt p σ (h + 2) d A B := by
  refine ⟨ha.mono (by linarith), .of_error (by unfold digits; positivity) (ha.house σ)
    (he.trans (Real.exp_le_exp.mpr ?_))⟩
  unfold digits; linarith

theorem mono (ha : TracksAt p σ h d A B) (hh : h ≤ h') :
    TracksAt p σ h' d A B := ⟨ha.budget.mono hh, ha.precise.mono hh⟩

theorem one [DecidableEq U] :
    TracksAt p σ 0 1 (1 : Matrix U U 𝕢) 1 := by
  refine ⟨.one, ?_⟩
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  exact .one

theorem mul {A' : Matrix V W 𝕢} {B' : Matrix V W 𝕡}
    (ha : TracksAt p σ h d A B) (ha' : TracksAt p σ h' d' A' B') :
    TracksAt p σ (h+h') (d*d') (A * A') (B * B') := by
  refine ⟨ha.budget.mul ha'.budget, ?_⟩
  rw [Matrix.map_mul]
  exact ha.precise.mul ha'.precise

theorem kr {A' : Matrix W X 𝕢} {B' : Matrix W X 𝕡}
    (ha : TracksAt p σ h d A B) (ha' : TracksAt p σ h' d' A' B') :
    TracksAt p σ (h+h') (d*d') (A ⊗ₖ A') (B ⊗ₖ B') := by
  refine ⟨ha.budget.kronecker ha'.budget, ?_⟩
  rw [mapMat_kronecker]
  exact ha.precise.kronecker ha'.precise

theorem sub (ha : TracksAt p σ h d A B) (u : W → U) {v : X → V} (hv : Function.Injective v) :
    TracksAt p σ h d (A.submatrix u v) (B.submatrix u v) :=
  ⟨ha.budget.submatrix u hv, ha.precise.submatrix u hv⟩

theorem diag [DecidableEq W] {A : W → Matrix U V 𝕢} {B : W → Matrix U V 𝕡}
    (hh : 0 ≤ h) (ha : ∀ i, TracksAt p σ h 1 (A i) (B i)) :
    TracksAt p σ h 1 (Matrix.blockDiagonal A) (Matrix.blockDiagonal B) := by
  refine ⟨.blockDiagonal (Den.one.mono hh) (fun i ↦ (ha i).budget), ?_⟩
  rw [Matrix.blockDiagonal_map _ _ (map_zero _)]
  exact .blockDiagonal fun i ↦ (ha i).precise

theorem sum {A : W → Matrix U V 𝕢} {B : W → Matrix U V 𝕡}
    (ha : ∀ i, TracksAt p σ h d (A i) (B i)) (hd : Den h' d)
    (hw : (Fintype.card W : ℝ) * Real.exp h ≤ Real.exp h') :
    TracksAt p σ h' d (∑ i, A i) (∑ i, B i) := by
  refine ⟨.sum hd (fun i _ ↦ (ha i).budget) (by simpa), ?_⟩
  rw [mapMat_sum]
  refine .sum (f := fun _ ↦ h) (fun i _ ↦ (ha i).precise) ?_
  simpa

end TracksAt
end
variable {t : Tiles} {n Y : Type} [Fintype n] [Fintype Y] [DecidableEq Y] {e : n ↪ Lane L} {s : ℕ}
local notation "GIdx" => t.GateIdx p Y
local notation "𝔹" => Call t p Y s
local notation "Sₐ" => Script t p Y s 𝕢
local notation "S𝒸" => Script t p Y s 𝕡


theorem eventually_fee (Y : Type) [Fintype Y] (e : n ↪ Lane L) (s : ℕ) :
    ∀ᶠ p in fast L, FeeOK p Y e s := by
  filter_upwards [eventually_all.mpr (fun ω : Offsets L s ↦
    ((light_aMask L Y).shift (slip (R := ℂ) e ω)).bound_one),
    (Sublight.const (Fintype.card (Rep L))).bound_one] with p ht hc
  exact ⟨ht, hc⟩

omit [DecidableEq Y] in
theorem FeeOK.tracks (h : FeeOK p Y e s) (ω : Offsets L s) :
    TracksAt p σ p.light 1 (Bridge.toll qbar p Y e ω) (Bridge.toll ℂ p Y e ω) := by
  rw [← toll_map _ _ _ _ σ]
  refine .exactView ⟨Den.one.mono p.light_pos.le, clears_one.mpr ?_, fun τ ↦ ?_⟩
  · rw [← toll_map _ _ _ _ (Int.castRingHom qbar)]
    intro i j
    apply mem_ints.mpr
    intro a
    rw [Matrix.map_apply, coeff_map_apply]
    exact isIntegral_algebraMap
  · rw [toll_map]
    exact h.toll ω

open TracksAt

theorem tracks_twist (t : Tiles) (p : Pace L) (Y : Type) [Fintype Y] [DecidableEq Y] (j : Rep L) :
    TracksAt p σ 0 1 (twist t p Y j 𝕢) (twist t p Y j 𝕡) := by
  have h : TracksAt p σ (0 + (0 + 0)) (1 * (1 * 1))
      (twist t p Y j 𝕢) (twist t p Y j 𝕡) :=
    one.kr (((one.sub _ (t.swap p).injective).kr one).sub _ (t.layer p j).injective)
  simpa using h

omit [DecidableEq Y] in
theorem tracks_play {A : Matrix GIdx GIdx 𝕢} {B : Matrix GIdx GIdx 𝕡} {h d}
    (ha : TracksAt p σ h d A B) (j : Rep L) :
    TracksAt p σ h d (play j A) (play j B) := by
  rw [← add_zero h, ← mul_one d]
  exact (ha.kr one).sub _ (activeSplit j).injective

theorem knob_nonneg (p : Pace L) : 0 ≤ knob p :=
  mul_nonneg (by norm_num) p.light_pos.le

namespace Runs

variable {S : Script t p Y s (ArithPoly L)} {T : Script t p Y s (Poly L)}

omit [DecidableEq Y] in
theorem place (H : Runs σ S T) (τ : qbar →+* ℂ) : Runs τ S (S.atPlace τ) where
  send := .exactView H.send.budget
  read := .exactView H.read.budget
  pre x := .exactView (H.pre x).budget
  exit x := .exactView (H.exit x).budget
  follow j b := .exactView (H.follow j b).budget
  act b x := .exactView (H.act b x).budget

theorem feed (H : Runs σ S T) : TracksAt p σ (knob p) 1 S.feed T.feed := by
  rw [show knob p = 0 + (0 + knob p) by simp, show (1:qbar) = 1 * (1 * 1) by simp]
  exact one.kr (one.kr H.send)

theorem drain (H : Runs σ S T) : TracksAt p σ (knob p) 1 S.drain T.drain := by
  rw [show knob p = 0 + (0 + knob p) by simp, show (1:qbar) = 1 * (1 * 1) by simp]
  exact one.kr (one.kr H.read)

theorem playOne (H : Runs σ S T) (hfee : FeeOK p Y e s)
    {A : Matrix GIdx GIdx 𝕢} {B : Matrix GIdx GIdx 𝕡} {h d}
    (ha : TracksAt p σ h d A B) (j : Rep L) (b : 𝔹) :
    TracksAt p σ (h + 61 * p.light) d (S.playOne e A j b) (T.playOne e B j b) := by
  rw [show h + 61 * p.light =
      (knob p + 0 + knob p) + ((knob p + (p.light + knob p)) + h) + knob p + knob p by
      unfold knob; ring,
    show d = (1*1*1) * ((1*(1*1))*d) * 1 * 1 by simp]
  refine .mul (.mul (.mul ?_ (.mul ?_ (tracks_play ha j))) ?_) H.feed
  · exact .mul (H.drain.mul (tracks_twist ..)) (.diag (knob_nonneg p) (fun _ ↦ H.exit _))
  · exact .mul (.diag (knob_nonneg p) (fun _ ↦ H.act ..))
      ((hfee.tracks _).kr (H.follow ..))
  · exact .diag (knob_nonneg p) (fun _ ↦ H.pre _)

end Runs

theorem Runs.playAll {S : Sₐ} {T : S𝒸}
    (H : Runs σ S T) (hfee : FeeOK p Y e s)
    {A : Matrix GIdx GIdx 𝕢} {B : Matrix GIdx GIdx 𝕡} {d}
    (ha : Budget (gateBudget p) d A) (he : ‖A.map (map σ) - B‖ ≤ gateError p)
    (b : 𝔹) :
    TracksAt p σ (tally p) d (S.playAll e A b) (T.playAll e B b) := by
  have h0 : 0 ≤ gateBudget p := by unfold gateBudget; positivity
  refine .sum (fun j ↦ H.playOne hfee (.fromBudget ha h0 he) j b)
    (ha.den.mono ?_) ?_
  · unfold tally; linarith only [p.light_ge_one]
  · refine (mul_le_mul_of_nonneg_right hfee.rep (by positivity)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp, tally]
    linarith only [p.light_ge_one]

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Tune
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.act_one _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tuning scripts

We tune arithmetic knobs for scripted plays to match the blueprint
at high. Integrality and archimedean bounds come from the usual
tuning lemma; cost is low due to degree bounds on the knobs.
We tune so as to preserve legality after every embedding. For the
filtered operations this is by projecting (in Weyl coordinates).
-/
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Tiles Filter MvPolynomial
open scoped Matrix Matrix.Norms.Operator Kronecker OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxSynthPendingDepth 4

variable {L : ℕ} {p : Pace L}
local notation "𝕡" => Poly L
local notation "𝕢" => ArithPoly L

open Clock
open Real (exp)

local notation "inc" => algebraMap qbar ℂ

/-- Tune one polynomial coefficientwise by algebraic integers. -/
theorem tune_poly {V : Type} (x : MvPolynomial V ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : MvPolynomial V qbar, y ∈ ints V ∧
      ‖map inc y - x‖ ≤ x.support.card * ε ∧
      (∀ σ : qbar →+* ℂ, ‖map σ y‖ ≤ ‖x‖ + x.support.card * 2) ∧
      (x = 0 → y = 0) := by
  classical
  choose f he hi hb using fun d ↦ tuneRoot (coeff d x) hε
  refine ⟨∑ d ∈ x.support, monomial d (f d), sum_mem ?_, ?_, ?_, ?_⟩
  · intro d _
    apply mem_ints.mpr
    intro a
    rw [coeff_monomial_apply]
    split
    · exact hi d
    · exact isIntegral_zero
  · rw [map_sum]
    conv_lhs => arg 1; rhs; rw [x.as_sum]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le ..).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    rw [map_monomial, ← map_sub, norm_monomial]
    exact he d
  · intro σ
    rw [map_sum]
    refine (norm_sum_le ..).trans ?_
    rw [norm_eq_sum x, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    rw [map_monomial, norm_monomial]
    exact hb d σ
  · rintro rfl
    simp

theorem eventually_sparse (L : ℕ) :
    ∀ᶠ p in fast L, sparse p := by
  filter_upwards [((((Sublight.const 2).mul (N_sublight L)).add (Sublight.const 1)).pow
    (Fintype.card (Vars L))).bound_one] with p hp x hx
  refine le_trans ?_ hp
  exact_mod_cast (x.card_support_le.trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ hx) _))

section
variable {U V : Type} [Fintype U] [Fintype V]

namespace Tunable
variable {B : Matrix U V (Poly L)}

theorem approx (hb : Tunable p B) (hp : sparse p) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Matrix U V 𝕢, Budget (5*p.light) 1 A ∧
      ‖A.map (map inc) - B‖ ≤ ε ∧ (∀ i j, B i j = 0 → A i j = 0) := by
  let δ := ε / exp p.light / exp p.light
  have hd : 0 < δ := by unfold δ; positivity
  choose a hi he hs hz using fun i j ↦ tune_poly (B i j) hd
  have hl := p.light_ge_one
  refine ⟨Matrix.of a, ⟨Den.one.mono (by positivity), clears_one.mpr hi, ?_⟩, ?_, hz⟩
  · intro τ
    refine (Matrix.opNorm_le_iff (by positivity)).mpr (fun i ↦ ?_)
    have h (j) : ‖map τ (a i j)‖ ≤ ‖B i j‖ + exp p.light * 2 := by
      refine (hs i j τ).trans ?_
      gcongr
      exact hp _ (hb.deg i j)
    refine (Finset.sum_le_sum (fun j _ ↦ h j)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (add_le_add ((B.row_le_opNorm i).trans hb.small)
      (mul_le_mul_of_nonneg_right hb.width (by positivity))).trans ?_
    rw [← mul_assoc, ← Real.exp_add, show 5*p.light = 3*p.light + 2*p.light by ring,
      Real.exp_add (3*p.light)]
    have hu : 3 ≤ exp (2*p.light) := by linarith [Real.add_one_le_exp (2*p.light)]
    linarith only [Real.exp_le_exp.mpr (show p.light + p.light ≤ 3*p.light by linarith),
      mul_le_mul_of_nonneg_left hu (Real.exp_pos (3*p.light)).le]
  · refine (Matrix.opNorm_le_card (c := exp p.light * δ) (by positivity)
      (fun i j ↦ (he i j).trans (mul_le_mul_of_nonneg_right (hp _ (hb.deg i j)) hd.le))).trans ?_
    refine (mul_le_mul_of_nonneg_right hb.width (by positivity)).trans ?_
    unfold δ
    exact le_of_eq (by field_simp)

theorem tune (hb : Tunable p B) (hp : sparse p) :
    ∃ A, TracksAt p inc (knob p) 1 A B ∧ (∀ i j, B i j = 0 → A i j = 0) := by
  have hl := p.light_ge_one
  obtain ⟨A,h,e,z⟩ := hb.approx hp (ε := gateError p) (Real.exp_pos _)
  exact ⟨A, (.mono (.fromBudget h (by positivity) e) (by unfold knob; linarith)), z⟩

theorem light (h : ‖B‖ ≤ exp p.light) (hd : ∀ i j, (B i j).totalDegree ≤ p.N)
    (hw : (Fintype.card V : ℝ) ≤ exp p.light) : Tunable p B :=
  ⟨h.trans (Real.exp_le_exp.mpr (by linarith only [p.light_pos])),
    fun i j ↦ (hd i j).trans (by omega), hw⟩

theorem constant {B : Matrix U V ℂ} (h : ‖B‖ ≤ exp p.light)
    (hw : (Fintype.card V : ℝ) ≤ exp p.light) :
    Tunable p (B.map C) :=
  light ((B.opNorm_map_le _ (fun x ↦ (norm_C x).le)).trans h) (by simp) hw

end Tunable
end

section
variable {Y : Type} [Fintype Y] {a b : StageClock L Y} {q : Samples L → ℕ}

theorem clears_project {F : Matrix b.Idx a.Idx 𝕢} (h : Clears 1 F) (q : Samples L → ℕ) :
    Clears 1 (project q F) := by
  let S := ints (Vars L)
  let G : Matrix b.Idx a.Idx S := Matrix.of fun i j ↦ ⟨F i j, clears_one.mp h i j⟩
  change Clears 1 (project q (G.map S.subtype))
  rw [project_map]
  exact clears_one.mpr (fun i j ↦ (project q G i j).property)

theorem Tunable.filtered {B : Matrix b.Idx a.Idx 𝕡}
    (hb : Tunable p B) (hp : sparse p) (hc : projectCost a b ≤ exp p.light)
    (hf : Filtered q B) :
    ∃ A, TracksAt p inc (knob p) 1 A B ∧
      ∀ σ : qbar →+* ℂ, Filtered q (A.map (map σ)) := by
  obtain ⟨F, hF, he, -⟩ := hb.approx hp (ε := gateError p / exp p.light)
    (by unfold gateError; positivity)
  have hl := p.light_ge_one
  have hfg : Budget (p.light + 5*p.light) 1 (project q F) := by
    refine ⟨Den.one.mono (by positivity), clears_project hF.clears q, fun σ ↦ ?_⟩
    rw [← project_map, Real.exp_add]
    exact (norm_project ..).trans (mul_le_mul hc (hF.house σ) (norm_nonneg _) (Real.exp_pos _).le)
  refine ⟨project q F, .mono (.fromBudget hfg (by positivity) ?_)
    (by unfold knob; linarith), fun σ ↦ ?_⟩
  · rw [← project_map, ← hf.project_eq, ← project_sub]
    refine (norm_project ..).trans
      ((mul_le_mul hc he (norm_nonneg _) (Real.exp_pos _).le).trans ?_)
    rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
  · rw [← project_map]
    exact filtered_project ..

end

theorem LightMask.overhead {Y : Type} [Fintype Y] {k : Pace L → StageClock L Y}
    (h : LightMask k) :
    Sublight (fun p ↦ (k p).overhead) :=
  h.card.mul (Sublight.const_pow h 2)

theorem LightMask.projectCost {Y : Type} [Fintype Y] {a b : Pace L → StageClock L Y}
    (ha : LightMask a) (hb : LightMask b) :
    Sublight (fun p ↦ Clock.projectCost (a p) (b p)) :=
  ha.card.mul (hb.card.mul ((hb.overhead.mul ha.overhead).mul ha.overhead))
variable {t : Tiles} {n Y : Type} [Fintype n] [Fintype Y] [DecidableEq Y] {e : n ↪ Lane L} {s : ℕ}
local notation "𝔹" => Call t p Y s
local notation "Sₐ" => Script t p Y s 𝕢
local notation "S𝒸" => Script t p Y s 𝕡

variable {hi : Matrix n n ℂ}

namespace Script

theorem TunableScript.tune {B : S𝒸} {E : Exchange t p Y e s hi} (hb : B.TunableScript)
    (hl : B.Legal E) (hp : sparse p) (hc : projectCost (aMask p Y) (cMask p Y) ≤ exp p.light) :
    ∃ A : Sₐ, Runs inc A B ∧ ∀ σ, (A.atPlace σ).Legal E := by
  obtain ⟨a, ha, -⟩ := hb.send.tune hp
  obtain ⟨b, hb', -⟩ := hb.read.tune hp
  choose c hc' _ using fun x ↦ (hb.pre x).tune hp
  choose d hd _ using fun x ↦ (hb.exit x).tune hp
  choose f hf hf' using fun j u ↦ (hb.follow j u).tune hp
  choose g hg hg' using fun u x ↦ (hb.act u x).filtered hp hc (hl.filtered ..)
  refine ⟨⟨a, b, c, d, f, g⟩, ⟨ha, hb', hc', hd, hf, hg⟩,
    fun σ ↦ ⟨fun u x ↦ hg' u x σ, fun j u i k h ↦ hl.routed j u ?_⟩⟩
  intro he
  apply h
  change map σ (f j u i k) = _
  rw [hf' _ _ _ _ he, map_zero]

end Script

section
variable {U V W : Type} [Fintype V]

theorem op_mul [Fintype U] [Fintype W] {A : Matrix U V 𝕡} {B : Matrix V W 𝕡}
    {a b : ℝ} (ha : ‖A‖ ≤ exp a) (hb : ‖B‖ ≤ exp b) :
    ‖A * B‖ ≤ exp (a + b) := by
  rw [Real.exp_add]
  exact (Matrix.linfty_opNorm_mul ..).trans (mul_le_mul ha hb (norm_nonneg _) (Real.exp_pos _).le)

theorem degree_mul {A : Matrix U V 𝕡} {B : Matrix V W 𝕡} {a b : ℕ}
    (ha : ∀ i j, (A i j).totalDegree ≤ a) (hb : ∀ i j, (B i j).totalDegree ≤ b) (i j) :
    ((A * B) i j).totalDegree ≤ a + b :=
  (totalDegree_finsetSum ..).trans (Finset.sup_le (fun k _ ↦
    (totalDegree_mul ..).trans (add_le_add (ha i k) (hb k j))))

end

namespace Room

variable (h : Room p s) (o : Key p s) (d : SlowOps p Y)

theorem tunable_coat {G : StageGauge L Y}
    (ha : GaugeBound p (aMask p Y) G) (hc : GaugeBound p (cMask p Y) G)
    (hk : (aMask p Y).overhead ≤ exp p.light)
    (hw : (Fintype.card (K₀ p Y) : ℝ) ≤ exp p.light) :
    Tunable p (h.coat o d G) := by
  refine ⟨?_, ?_, hw⟩
  · rw [show 3*p.light = p.light + p.light + p.light by ring]
    exact op_mul (op_mul hc.norm_g ((norm_weyl ..).trans hk)) ha.norm_back
  · rw [show 2*p.N = (p.N + 0) + p.N by omega]
    refine degree_mul (degree_mul hc.deg_g ?_) ha.deg_back
    intro i j
    rw [knee, ← weyl_map _ _ (C (R := ℂ)), Matrix.map_apply, totalDegree_C]

end Room

theorem eventually_swing (Y : Type) [Fintype Y] (e : n ↪ Lane L) (s : ℕ) (hi : Matrix n n ℂ) :
    ∀ᶠ p in fast L, ∀ (h : Room p s) o (d : SlowOps p Y),
      ‖h.swing e hi o d‖ ≤ exp (2*p.light) := by
  filter_upwards [(light_aMask L Y).overhead.bound_one, eventually_all.mpr
    (fun ω : Offsets L s ↦ ((light_aMask L Y).shift (jog e hi ω)).bound_one)]
    with p hk hj h o d
  rw [Room.swing, two_mul]
  exact op_mul ((norm_weyl ..).trans hk) (hj _)

theorem Exchange.norm_order (E : Exchange t p Y e s hi) (b : 𝔹) :
    ‖E.order b‖ ≤ 1 :=
  t.norm_order _ (E.scored b)

theorem Tiles.sublight_deck (t : Tiles) (L : ℕ) :
    Sublight (fun p : Pace L ↦ (Fintype.card (t.Deck p) : ℝ)) := by
  exact ((t.sublight_head L).mul (Sublight.const (Fintype.card (t.Tracks L)))).congr
    fun p ↦ by simp [Deck]

theorem eventually_tune (Y : Type) [Fintype Y] [DecidableEq Y] (t : Tiles)
    (e : n ↪ Lane L) (s : ℕ) (hi : Matrix n n ℂ) :
    ∀ᶠ p in fast L, ∀ (h : Room p s) (E : Exchange t p Y e s hi) (ξ : ℂ), ‖ξ‖ = 1 →
      ∃ S, Runs inc S (E.blueprint h ξ) ∧ ∀ σ, (S.atPlace σ).Legal E := by
  have ha := light_aMask L Y
  have hc := light_cMask L Y
  filter_upwards [eventually_sparse L, (ha.projectCost hc).bound_one,
    ha.card.bound_one, hc.card.bound_one, ha.overhead.bound_one,
    (t.sublight_deck L).bound_one, (Sublight.const (Fintype.card (t.Code L))).bound_one,
    (Sublight.const (Fintype.card (t.Tracks L))).bound_one, t.code_light L]
    with p hp hc wa wc hk wd ws wr hl h E ξ hξ
  refine Script.TunableScript.tune ?_ (E.legal h ξ) hp hc
  obtain ⟨hs, hr⟩ := hl ξ hξ
  refine ⟨.constant hs ws, .constant hr wr,
    fun x ↦ .light (E.boundsA x).norm_g (E.boundsA x).deg_g wa,
    fun x ↦ .light (E.boundsC x).norm_back (E.boundsC x).deg_back wc,
    fun j b ↦ .constant ?_ wd,
    fun b x ↦ h.tunable_coat _ _ (E.boundsA x) (E.boundsC x) hk wa⟩
  refine (t.norm_post _ (E.fault.trans ?_) (E.norm_order b)).trans (Real.one_le_exp p.light_pos.le)
  simp

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Assembly
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.act_one _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal _root_.OAI.NumberTheory.Transcendence.GK_bot _root_.OAI.NumberTheory.Transcendence.GK_map _root_.OAI.NumberTheory.Transcendence.GK_qbar _root_.OAI.NumberTheory.Transcendence.coe_equivQPart _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_galRes _root_.OAI.NumberTheory.Transcendence.coe_inclQbar _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.fixedField_GK _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.map_qPart _root_.OAI.NumberTheory.Transcendence.mem_qPart _root_.OAI.NumberTheory.Transcendence.qPart_bot _root_.OAI.NumberTheory.Transcendence.qPart_map _root_.OAI.NumberTheory.Transcendence.qPart_qbar _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From exchange to bridge

The analogue of paper 6 Bridge (§i12, i17–18). Our variant is directly
in a protocol/price language and uses the exchange and Weyl filtration
adapted to our choice of seeds. Here we combine:

* Amplification and the high path formula;
* Low-side recovery and its price analysis;
* Arithmetic tuning and precision tracking.
-/
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Tiles Filter MvPolynomial
open scoped Matrix Matrix.Norms.Operator Kronecker OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxSynthPendingDepth 4

variable {L : ℕ} {p : Pace L}

open Real (exp)

private theorem exp_sum_le {a b c : ℝ} (ha : a ≤ c-1) (hb : b ≤ c-1) :
    exp a + exp b ≤ exp c := by
  refine (add_le_add (Real.exp_le_exp.mpr ha) (Real.exp_le_exp.mpr hb)).trans ?_
  rw [← mul_two]
  calc
    _ ≤ exp (c-1) * exp 1 := by gcongr; linarith [Real.add_one_le_exp 1]
    _ = _ := by rw [← Real.exp_add, sub_add_cancel]

theorem eventually_enough :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, Enough p := by
  filter_upwards [tendsto_m.eventually (eventually_ge_atTop 2),
    tendsto_lam.eventually (gt_mem_nhds zero_lt_one),
    (lam_small 30).eventually (ge_mem_nhds zero_lt_one)]
    with L hm hl h30
  have hl0 := lam_pos L
  have hd : 0 < lam L ^ 4 - lam L ^ 6 := by
    exact sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ hl0 hl (by decide))
  filter_upwards [M_eq L, ((light_little L).const_mul_left 100).bound hd] with p hM hp
  have hn : (1 : ℝ) ≤ p.N := by exact_mod_cast p.N_pos
  have ht : tally p ≤ lam L ^ 4 * p.N := by
    rw [tally, gateBudget, add_comm, ← le_sub_iff_add_le, ← sub_mul]
    simpa [Real.norm_eq_abs, abs_of_pos, p.light_pos] using hp
  have hx : tally p ≤ p.N :=
    ht.trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hl0.le hl.le))
  have hs : digits p ≤ saving p := by
    rw [digits, saving, hM, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply le_of_mul_le_mul_right _ (pow_pos hl0 10)
    rw [mul_assoc, ← pow_add, copies, Nat.cast_add, Nat.cast_one, add_mul, spare_mul]
    rw [mul_comm]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_right (pow_le_of_le_one hl0.le hl.le (by decide)) (by positivity)).trans h30
  have hr : p.N ≤ request p :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by exact_mod_cast m_pos L))
  have he : 2 ^ 10 * request p ≤ digits p := by
    rw [digits, request, show 30 = 10+20 by rfl, pow_add, mul_assoc]
    gcongr
    exact_mod_cast hm
  refine ⟨ht, exp_sum_le ?_ ?_⟩ <;> linarith only [hx, hs, he, hr, hn, p.light_le]

variable {n Y τ : Type} [Fintype n] [Fintype Y] [DecidableEq Y]
  {hi : Matrix n n ℂ} {lo : τ → Matrix n n ℂ} {views : (qbar →+* ℂ) → τ → Prop}
  {s : ℕ} {t : Tiles} {e : n ↪ Lane L}

local notation "inc" => algebraMap qbar ℂ

namespace Exchange

variable (E : Exchange t p Y e s hi) (h : Room p s)

theorem amplified {ξ : ℂ} {S}
    (hs : Runs inc S (E.blueprint h ξ)) (b : Call t p Y s)
    (hw : ‖h.swing e hi b.1 b.2.1‖ ≤ exp (2*p.light)) :
    ‖(E.blueprint h ξ).playAll e E.perfect b - E.response h ξ b (E.order b)‖ ≤
      exp (22*p.light - saving p) := by
  rw [E.perfect_all, norm_neg]
  rw [show 22*p.light - saving p =
    knob p + (2*p.light + -saving p) + knob p by unfold knob; ring,
    response, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine op_mul (op_mul hs.drain.precise.right ?_) hs.feed.precise.right
  rw [Real.exp_add]
  refine (Matrix.opNorm_kronecker_le ..).trans (mul_le_mul hw
    ((Matrix.opNorm_map_le _ _ (fun x ↦ (norm_C x).le)).trans ?_)
    (norm_nonneg _) (Real.exp_pos _).le)
  rw [saving, ← mul_neg, Real.exp_nat_mul]
  exact t.norm_remnant E.fault (E.norm_order b) (Fin.last _)

variable [NeZero (M p)]

theorem bridgeStep (low : E.Low views lo) (henough : Enough p)
    (hfee : FeeOK p Y e s)
    (allow : Allowance t p Y s)
    (swing : ∀ o (d : SlowOps p Y), ‖h.swing e hi o d‖ ≤ exp (2*p.light))
    (tune : ∀ ξ : ℂ, ‖ξ‖ = 1 →
      ∃ S, Runs inc S (E.blueprint h ξ) ∧ ∀ σ, (S.atPlace σ).Legal E) :
    BridgeStep p s Y (t.bundle p) e views hi lo := by
  refine ⟨E.path h, E.path_zero h, fun ξ hξ ↦ ?_⟩
  obtain ⟨d, hb⟩ := E.height
  obtain ⟨S, hs, hl⟩ := tune ξ hξ
  have high := hs.playAll hfee hb (show ‖_ - E.perfect‖ ≤ _ from E.high)
  have ht : gateBudget p ≤ tally p :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) p.light_pos.le)
  have hd := hb.den.mono (ht.trans henough.height)
  refine ⟨d, exportTensor (S.playAll e E.gate), hd.ne, hd.integral, hd.house, ?_, ?_, ?_, ?_⟩
  · intro i a
    rw [← coeff_C_mul, exportTensor]
    exact mem_ints.mp ((high _).budget.clears _ _) a
  · intro σ i
    rw [exportTensor, ← @Matrix.map_apply _ _ _ _ (S.playAll e E.gate _) (map _)]
    exact (Matrix.entry_le_opNorm ..).trans (((high _).budget.mono henough.height).house σ)
  · intro i
    have hne : ξ ≠ 0 := by rintro rfl; simp at hξ
    rw [E.path_order h hne, exportTensor, exportTensor,
        ← @Matrix.map_apply _ _ _ _ (S.playAll e E.gate _) (map _), ← Matrix.sub_apply]
    exact (Matrix.entry_le_opNorm ..).trans
      ((norm_sub_le_norm_sub_add_norm_sub ..).trans
        ((add_le_add (high _).precise.error (E.amplified h hs _ (swing ..))).trans henough.error))
  · intro σ v hv
    obtain ⟨B, he, hm⟩ := (hl σ).low h allow (low σ v hv)
    refine ⟨_, hm, fun i ↦ ?_⟩
    rw [exportTensor, exportTensor,
        ← @Matrix.map_apply _ _ _ _ (S.playAll e E.gate _) (map _), ← Matrix.sub_apply]
    exact (Matrix.entry_le_opNorm ..).trans
      (((hs.place σ).playAll hfee hb he _).precise.error.trans
        ((le_add_of_nonneg_right (Real.exp_pos _).le).trans henough.error))

end Exchange

theorem SwapToBridge.assemblyStep : SwapToBridge := by
  intro n τ Y _ _ _ views hi lo hswap
  filter_upwards [hswap, eventually_room, eventually_enough, eventually_allowance Y]
    with L hL hr he ha
  simp only [← Finset.mem_range]
  rw [eventually_all_finset]
  intro s hs
  rw [Finset.mem_range] at hs
  obtain ⟨t, ht, hx⟩ := hL s hs
  filter_upwards [hr, he, ha t ht, hx,
    eventually_all.mpr (fun e : n ↪ Lane L ↦ eventually_tune Y t e s hi),
    eventually_all.mpr (fun e : n ↪ Lane L ↦ eventually_swing Y e s hi),
    eventually_all.mpr (fun e : n ↪ Lane L ↦ eventually_fee Y e s),
    eventually_small t L, (tendsto_M L).eventually (eventually_gt_atTop 0)]
    with p room enough allow ex tune swing fee small hM
  have : NeZero (M p) := ⟨hM.ne'⟩
  refine ⟨t.bundle p, small, fun e ↦ ?_⟩
  obtain ⟨E, hE⟩ := ex e
  exact E.bridgeStep (room s hs) hE enough (fee e) (allow s)
    (swing e (room s hs)) (tune e (room s hs) E)

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Bridge_Link
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bridge links in the assembly

The key obstruction given raw bridges will be proved by the descent.
To complete the obstruction, it remains to construct exchanges; this is
where the curve-specific inputs will enter.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Arith

theorem KeyFromSwap.assemblyStep (down : KeyFromBridge) (bridge : SwapToBridge) :
    KeyFromSwap := by
  intro K _ _ n _ _ i cmp S D H L hH hL Y _ _ swap
  exact down D hH hL (bridge swap)

end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Loop_Spec
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Cmd.run_nil _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Stage.orient_inclusion _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Stage.place_inclusion _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Loop gate specification (paper 6 §i23)

The gate is to implement a loop simultaneously on

* a position or sheet register, via a modular action;
* the variables of a joint clock, via substitution by the loop's
  de Rham matrix on the slow variables.

The simultaneous action is mirrored at other embeddings, where
we must allow a larger noise set. We also use a buffer register.

Here we specify the property precisely (`Available`) and define a
class of primitive arms by it. In fact we require the property
even after the loop action has been inflated to another arm by
repetition as happens in tensor-product comparisons.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Loop

open NumberField Arith Matrix Pace Bridge
open Real (exp)
open scoped Kronecker Matrix.Norms.Operator

variable {K Y S : Type} [Field K] [NumberField K]
variable [Fintype Y] [DecidableEq Y] [Fintype S] [DecidableEq S]
variable {L V : ℕ} [NeZero V]

variable (i : RootI K) (A : Arm K Y) (v : InfinitePlace K)
variable (p : Pace L) (f : GL Y (ZMod V) →* Equiv.Perm S)

omit [NumberField K] in
theorem step_val (σ : qbar →+* ℂ) (g : GL Y ℤ) :
    (step A v V σ g).val =
      (A.orient v σ V)⁻¹ * g.val.map (Int.castRingHom _) * A.orient v σ V := by
  simp [step, reduce]

omit [NumberField K] in
@[simp] theorem step_high (g : GL Y ℤ) :
    step A v V (algebraMap qbar ℂ) g = reduce V g := by
  apply Units.ext
  simp [step_val, A.orient_high, reduce]

variable {i A v}

/-- Every loop action of an assembled comparison has the gate property. -/
theorem available_of_lifted (h : A.Lifted GatePrimitives i)
    {g : GL Y ℤ} (hg : g.val ∈ A.loop v) : Available i A v g := by
  obtain ⟨d, _, _, B, hB, r, M, hM, he⟩ := h hg
  let g' : GL d ℤ := (B.loop_tri hM).isUnit.unit
  rw [← show r.liftGL g' = g from Units.ext he]
  exact hB hM r

end OAI.NumberTheory.Transcendence.CurvePeriods.Loop
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Groups_RSys_Matrix
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Matrix tensor operations and tensor expressions

Low-level API over arbitrary commutative rings. Column vectors.
* `FI` bundles finite index types.
* `glSum`, `glTens`, `glDual`: blocks, Kronecker product, contragredient,
  bundled as group morphisms.
* `TensorExpr`: formal +,⊗,dual expressions in a generator and the tensor unit.
  `TensorExpr.eval` on invertible matrices.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open scoped Kronecker TensorProduct

section linear

variable {m n R S : Type*} [CommRing R] [CommRing S]
variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

lemma glSum_injective : Function.Injective (glSum (m := m) (n := n) (R := R)) := by
  intro x y h
  rw [Units.ext_iff, glSum_val, glSum_val, fromBlocks_inj] at h
  exact Prod.ext (Units.ext h.1) (Units.ext h.2.2.2)

lemma map_glSum (σ : R →+* S) (x : GL m R) (y : GL n R) :
    GeneralLinearGroup.map σ (glSum (x, y)) =
      glSum (GeneralLinearGroup.map σ x, GeneralLinearGroup.map σ y) := by
  ext i j
  cases i <;> cases j <;> first | rfl | exact map_zero σ

end linear

/-! ## Column vectors and the usual direct sum, tensor product and dual

We give the correspondence also on general rectangular matrices (not just GL).
-/

end OAI.NumberTheory.Transcendence.Groups
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Shared_AGL_Tile
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.lin_cell _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.offset_cell _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tiles for affine unitriangular actions

In `AGL ι (ZMod V)`, given a block order on `ι` and widths `w i ∣ V`, tile by
the integral upper affine box of widths `w i` (in row `i`). Namely we give
an integral affine coordinate `tile` in the box, which intertwines left
multiplication whenever the product remains in the box.

Construction: within each coset, factor a modular upper affine element as
`P = tile * Z⁻¹`, `Z` upper affine with slots in row `i` divisible by `w i`.
The factorization is unique by triangularity (solve `P*Z=tile` one column
at a time, bottom-up). Existence follows by counting.

* `OAI.NumberTheory.Transcendence.AGL.Tiling.tile_mul`: local equivariance in the tile.
* `.step`: equivariance on interior and preservation of (shallower) interior.
* `.rare_not_interior`: most points are interior if the margins are small
  relative to the widths.
* `.turnkey`, `.exists_adequate`: widths and margins giving both the rarity
  and the equivariance for given walk parameters.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function

section Orbit
variable {G X : Type*} [Group G] [MulAction G X]
local notation "Ω" => MulAction.orbitRel.Quotient G X

variable (h : ∀ x : X, Injective fun g : G => g • x)

theorem freeOrbitEquiv_symm_apply (p : Ω × G) :
    (freeOrbitEquiv h).symm p = p.2 • p.1.out := rfl

theorem freeOrbitEquiv_smul (g : G) (x : X) :
    freeOrbitEquiv h (g • x) = ((freeOrbitEquiv h x).1, g * (freeOrbitEquiv h x).2) := by
  apply (freeOrbitEquiv h).symm.injective
  rw [Equiv.symm_apply_apply, freeOrbitEquiv_symm_apply, mul_smul, ← freeOrbitEquiv_symm_apply h]
  rw [Equiv.symm_apply_apply]

end Orbit

namespace AGL
open Matrix

variable {ι α R S : Type*}

section Slot
variable [Preorder α]

variable {b : ι → α}

theorem Slot.card_le [Fintype ι] (b : ι → α) :
    Fintype.card (Slot b) ≤ Fintype.card ι * (Fintype.card ι + 1) := by
  simpa using Fintype.card_le_of_injective _ (Slot.injective (b := b))

end Slot

variable [Fintype ι] [DecidableEq ι] [Preorder α] [CommRing R] [CommRing S]

variable {b : ι → α}

theorem shift_mem_upper (b : ι → α) (x : ι → R) : shift x ∈ upper b R := blockUnitriangular_one

namespace Tiling

variable {V : ℕ} (T : Tiling b V)

omit [Fintype ι] [DecidableEq ι] [Preorder α] in
theorem pos [NeZero V] (i : ι) : 0 < T.w i :=
  Nat.pos_of_dvd_of_pos (T.dvd i) (NeZero.pos V)

theorem box_zero {g : AGL ι ℤ} : T.Box 0 g ↔
    ∀ ⦃i : ι⦄ ⦃j : Option ι⦄, isSlot b i j → 0 ≤ g.entry i j ∧ g.entry i j < T.w i := by
  simp [Box]

theorem box_mono {g : AGL ι ℤ} {m m' : ι → ℕ} (h : m ≤ m') (hg : T.Box m' g) :
    T.Box m g := by
  intro i j hij
  have := hg hij
  have hm : m i ≤ m' i := h i
  omega

theorem fine_box (x : T.Fine) : T.Box 0 (T.fine x) := by
  rw [T.box_zero]
  intro i j h
  rw [T.fine_entry _ h]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (x ⟨i, j, h⟩).isLt⟩

theorem exists_fine (g : upper b ℤ) (hg : T.Box 0 g) : ∃ x, T.fine x = g := by
  rw [T.box_zero] at hg
  let x : T.Fine := fun s => ⟨(g.val.entry s.i s.j).toNat, by have := hg s.h; omega⟩
  refine ⟨x, bijective_slots.1 (funext fun s => ?_)⟩
  exact (T.fine_entry x s.h).trans (Int.toNat_of_nonneg (hg s.h).1)

variable [NeZero V]

theorem combine_parts_mul {u : AGL ι (ZMod V)} (hu : u ∈ upper b (ZMod V))
    (a : AGL ι (ZMod V)) :
    (T.combine (T.parts (u*a)).2).val = u * (T.combine (T.parts a).2).val := by
  let g : upper b (ZMod V) := ⟨u, hu⟩
  change (T.pairEquiv.symm (T.parts (g • a)).2).val = u * (T.pairEquiv.symm (T.parts a).2).val
  simp only [parts, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_snd,
    Equiv.symm_apply_apply]
  exact congrArg (fun p => p.2.val) (freeOrbitEquiv_smul _ g a)

theorem tile_box (a : AGL ι (ZMod V)) : T.Box 0 (T.tile a) :=
  T.fine_box _

theorem tile_entry (a : AGL ι (ZMod V)) {i : ι} {j : Option ι} (h : isSlot b i j) :
    (T.tile a).entry i j = ((T.parts a).2.1 ⟨i, j, h⟩).val := T.fine_entry _ h

/-- The linear part of the coordinate depends only on the linear part. -/
theorem lin_tile_eq {a a' : AGL ι (ZMod V)} (h : a.lin = a'.lin) :
    (T.tile a).lin = (T.tile a').lin := by
  have hl : (T.combine (T.parts a).2).val.lin = (T.combine (T.parts a').2).val.lin := by
    have he : a = shift (a.offset - a'.offset) * a' := AGL.ext (by simp [h]) (by simp)
    rw [he, T.combine_parts_mul (shift_mem_upper ..)]
    simp
  refine Units.ext (Matrix.ext fun i j => ?_)
  change (T.tile a).entry i (some j) = (T.tile a').entry i (some j)
  by_cases hij : isSlot b i (some j)
  · rw [tile_entry _ _ hij, tile_entry _ _ hij, (T.combine_inj_slot _ _ hl _ (by simp) hij).1]
  · rw [entry_of_not_isSlot (T.tile_mem_upper a) hij,
      entry_of_not_isSlot (T.tile_mem_upper a') hij]

/-- Local equivariance. -/
theorem tile_mul {a : AGL ι (ZMod V)} {g : AGL ι ℤ}
    (hg : g ∈ upper b ℤ) (hm : T.Box 0 (g * T.tile a)) :
    T.tile (map (Int.castRingHom _) g * a) = g * T.tile a := by
  let p := (T.parts a).2
  let g' : upper b ℤ := ⟨g, hg⟩
  obtain ⟨x, hx⟩ := T.exists_fine (g' * T.fine p.1) hm
  have he : (T.parts (map (Int.castRingHom _) g * a)).2 = (x, p.2) := by
    apply T.bijective_combine.1
    apply Subtype.ext
    rw [T.combine_parts_mul (map_mem_upper _ hg)]
    simp only [combine, hx, map_mul, Subgroup.coe_mul, mul_assoc]
    rfl
  simp only [tile, he, hx]
  rfl

theorem entry_natAbs_tile (a : AGL ι (ZMod V)) (i : ι) (j : Option ι) :
    ((T.tile a).entry i j).natAbs ≤ T.w i := by
  by_cases h : isSlot b i j
  · have := T.box_zero.mp (T.tile_box a) h
    omega
  rw [entry_of_not_isSlot (T.tile_mem_upper a) h]
  apply le_trans (b := 1) _ (T.pos i)
  cases j <;> simp [Matrix.one_apply]
  split <;> simp

theorem entry_sub_natAbs_le (a : AGL ι (ZMod V)) (g : AGL ι ℤ) (i : ι) (j : Option ι) :
    ((g * T.tile a).entry i j - (T.tile a).entry i j).natAbs ≤ T.cost g i := by
  rw [entry_mul_sub]
  refine (Int.natAbs_add_le ..).trans (add_le_add ?_ ?_)
  · refine (Int.natAbs_sum_le ..).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (T.entry_natAbs_tile ..)
  · split <;> simp

theorem interior_mono {m : ι → ℕ} {t t' : ℕ} (ht : t ≤ t') {a : AGL ι (ZMod V)}
    (ha : T.Interior m t' a) : T.Interior m t a :=
  T.box_mono (fun _ => Nat.mul_le_mul_right _ ht) ha

theorem step {g : AGL ι ℤ} {m : ι → ℕ} (hg : g ∈ upper b ℤ) (hm : T.cost g ≤ m)
    {t : ℕ} {a : AGL ι (ZMod V)} (ha : T.Interior m (t+1) a) :
    T.tile (map (Int.castRingHom _) g * a) = g * T.tile a ∧
      T.Interior m t (map (Int.castRingHom _) g * a) := by
  have h : T.Box (fun i => t * m i) (g * T.tile a) := by
    intro i j hij
    have hbound := (T.entry_sub_natAbs_le a g i j).trans (hm i)
    have := ha hij
    simp only [add_mul, one_mul] at this ⊢
    omega
  have he := T.tile_mul hg (T.box_mono (fun _ => Nat.zero_le _) h)
  exact ⟨he, by simpa only [Interior, he]⟩

end Tiling
end AGL

/-! ## Counting boundary slots -/

namespace Rare

variable {X Y : Type*} {A B : ℕ} {p q : X → Prop}

theorem snd (h : Rare A p) (Y : Type*) : Rare A (fun z : Y × X => p z.2) :=
  (h.fst Y).equiv (Equiv.prodComm ..)

theorem eval {Z : Y → Type*} {y : Y} {r : Z y → Prop} (h : Rare A r) :
    Rare A (fun f : (y' : Y) → Z y' => r (f y)) := by
  classical
  exact (h.fst _).equiv (Equiv.piSplitAt y Z)

protected theorem or [Finite X] (hp : Rare (A * 2) p) (hq : Rare (A * 2) q) :
    Rare A (fun x => p x ∨ q x) := by
  simpa using Rare.exists (A := A) (r := fun b : Bool => if b then q else p) (by
    rintro (_ | _) <;> simpa)

theorem fin_lt {n t : ℕ} (h : A * t ≤ n) : Rare A (fun x : Fin n => x.val < t) := by
  let f : {x : Fin n // x.val < t} → Fin t := fun x => ⟨x.1.1, x.2⟩
  have hf : Injective f := fun _ _ e => Subtype.ext (Fin.ext (congrArg (@Fin.val t) e))
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_injective f hf)).trans ?_
  simpa

theorem fin_boundary {n t : ℕ} (h : A * 2 * t ≤ n) :
    Rare A (fun x : Fin n => x.val < t ∨ n ≤ x.val + t) :=
  (fin_lt h).or (((fin_lt h).equiv Fin.revPerm).mono fun x hx => by
    change n ≤ x.val + t at hx
    change n - (x.val + 1) < t
    omega)

end Rare

namespace AGL.Tiling

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Preorder α]
  {b : ι → α} {V : ℕ} [NeZero V] (T : Tiling b V)

theorem rare_not_interior {m : ι → ℕ} {t A : ℕ}
    (hm : ∀ i, A * Fintype.card (Slot b) * 2 * (t * m i) ≤ T.w i) :
    Rare A (fun a => ¬ T.Interior m t a) := by
  have h : Rare A (fun f : T.Fine => ∃ s : Slot b,
      (f s).val < t * m s.i ∨ T.w s.i ≤ (f s).val + t * m s.i) :=
    Rare.exists fun s => Rare.eval (Z := fun s : Slot b => Fin (T.w s.i))
      (y := s) (Rare.fin_boundary (hm s.i))
  refine (((h.fst _).snd _).equiv T.parts).mono fun a ha => ?_
  unfold Interior Box at ha
  push Not at ha
  obtain ⟨i, j, hij, hbad⟩ := ha
  refine ⟨⟨i, j, hij⟩, ?_⟩
  rw [T.tile_entry _ hij] at hbad
  dsimp at *
  omega

open Matrix

theorem exists_adequate (b : ι → α) (C U : ℕ) {A : ℕ} (hA : 2 ≤ A)
    (hV : U * A ^ exponent (Fintype.card ι) C ∣ V) :
    ∃ T : Tiling b V, ∃ m, T.Adequate U (A ^ C) m ∧
      (∀ i, T.w i ≤ U * A ^ exponent (Fintype.card ι) C) ∧
      (∀ i, (∀ j, ¬ b j < b i) → T.w i = U * A ^ exponent (Fintype.card ι) C) := by
  let d := Fintype.card ι
  let H := A ^ C
  let B := A ^ stride d C
  have hB : 0 < B := Nat.pow_pos (by omega)
  have he : A ^ exponent (Fintype.card ι) C = B ^ d := pow_mul ..
  rw [he] at hV ⊢
  let k i := d - blockDepth b i
  have hk i : k i ≤ d := Nat.sub_le ..
  let T : Tiling b V := {
    w := fun i => U * B ^ k i
    dvd := fun i => (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (hk i))).trans hV }
  let v i := U * B ^ (k i - 1)
  have hw i : T.w i = v i * B := by
    have hk1 : 1 ≤ k i := Nat.succ_le_of_lt (Nat.sub_pos_of_lt (blockDepth_lt_card b i))
    simp only [T, v, mul_assoc, ← pow_succ, Nat.sub_add_cancel hk1]
  let m i := (d+1) * (H * v i)
  refine ⟨T, m, ⟨?_, ?_⟩, fun i => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (hk i)), ?_⟩
  · apply T.rare_not_interior
    intro i
    rw [hw]
    calc
      _ = v i * (H * H * H * (Fintype.card (Slot b) * 2 * (d+1))) := by
        unfold m H
        ac_rfl
      _ ≤ v i * B := by
        simp only [B, stride, pow_add]
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Slot.card_le b))).trans
          (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hA _))
  · intro g hg hl ho i
    change T.cost g i ≤ (d+1) * (H * v i)
    rw [add_mul, one_mul]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_card_nsmul _ _ (H * v i) fun j _ => ?_
      by_cases hij : b i < b j
      · rw [Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hij.ne), sub_zero]
        have hkij : k j ≤ k i - 1 := by
          have := blockDepth_lt hij
          unfold k
          omega
        exact Nat.mul_le_mul (hl i j) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB hkij))
      · rw [(mem_upper.mp hg).sub_one hij]
        simp
    · rw [mul_comm H]
      have hvi : U ≤ v i := Nat.le_mul_of_pos_right _ (Nat.pow_pos hB)
      exact (ho i).trans (Nat.mul_le_mul_right _ hvi)
  · intro i hi
    have he' : blockDepth b i = 0 := by simp [blockDepth, hi]
    simp [T, k, he']

/-- Changing the offset in full-width rows corresponds to a bounded change
of the coordinate by another translation supported in those rows. -/
theorem shift_tile (z : ι → ZMod V) (hw : ∀ i, z i ≠ 0 → T.w i = V)
    (a : AGL ι (ZMod V)) :
    ∃ y : ι → ℤ, (∀ i, z i = 0 → y i = 0) ∧ (∀ i, (y i).natAbs ≤ V) ∧
      T.tile (shift z * a) = shift y * T.tile a := by
  let o := (T.tile a).offset
  let y i := if z i = 0 then 0 else ((z i + (o i : ZMod V)).val : ℤ) - o i
  have hm : map (Int.castRingHom _) (shift y) = shift z := by
    rw [map_shift]; congr 1; funext i
    by_cases h : z i = 0 <;> simp [y, h]
  have ho (i : ι) : 0 ≤ o i ∧ o i < T.w i :=
    T.box_zero.mp (T.tile_box a) (j := none) trivial
  have hy (i : ι) : 0 ≤ o i + y i ∧ o i + y i < T.w i := by
    by_cases h : z i = 0
    · simpa [y, h] using ho i
    have := (z i + (o i : ZMod V)).val_lt
    simp only [y, ite_eq_right h, hw i h]
    omega
  refine ⟨y, fun _ h => ite_eq_left h, fun i => ?_, ?_⟩
  · have := Nat.le_of_dvd (NeZero.pos V) (T.dvd i)
    have := ho i; have := hy i; omega
  · rw [← hm]
    apply T.tile_mul (shift_mem_upper ..)
    rw [T.box_zero]
    rintro i (_ | j) hij
    · simpa using hy i
    · simpa using T.box_zero.mp (T.tile_box a) hij

end AGL.Tiling

/-! ## Bounds including the inverse -/

open Matrix

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Swap_Position
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Cmd.run_nil _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.L_central _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.L_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.act_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.block_central _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.block_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.delta_central _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.delta_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.delta_yStep _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.drift_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.drift_yStep _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.controlled_apply _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.sheetAction_apply _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.update_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Positions (Sharp swap)

Our position group is the affine group with a common linear part and
many offsets. Its phase translations are pure translations in this
group. We give the block-matrix operations, including the central
displacements and transport to different frames, and extend the tiling
construction to this group.

`Atlas` also provides the packing into coarse blocks and payloads,
the slot density/cardinality bounds and the ideal exchange identity.

Paper 6 §i19, i21 (variant for dual scalar clocks).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Swap

open Matrix hiding ext map

namespace Position

variable {d C R S : Type*} [Fintype d] [DecidableEq d] [CommRing R] [CommRing S]

variable (p q : Position d C R)

theorem cell_map (f : R →+* S) (c : C) :
    cell c (map f p) = AGL.map f (cell c p) := rfl

theorem cell_ext [Nonempty C] {p q : Position d C R} (h : ∀ c, cell c p = cell c q) :
    p = q :=
  Position.ext (congrArg AGL.lin (h (Classical.ofNonempty)))
    (Matrix.ext fun i c => congrArg (fun g : AGL d R => g.offset i) (h c))

theorem linear_injective : Function.Injective (linear C (d := d) (R := R)) :=
  fun _ _ e => congrArg lin e

variable (x y : Matrix d C R)

theorem cell_shift (c : C) : cell c (shift x) = AGL.shift (x.col c) := rfl

/-! ## Tiling -/

variable {b : d → ℕ} {V : ℕ} [NeZero V] (T : AGL.Tiling b V)

@[simp] theorem cell_tile (a : Position d C (ZMod V)) (c : C) :
    cell c (tile T a) = T.tile (cell c a) :=
  AGL.ext (T.lin_tile_eq rfl) rfl

variable {T} {m : d → ℕ} {U H t : ℕ} {a : Position d C (ZMod V)}

theorem Interior.mono (h : Interior T m t a) {t' : ℕ} (ht : t' ≤ t) : Interior T m t' a :=
  fun c => T.interior_mono ht (h c)

theorem step [Nonempty C] (hT : T.Adequate U H m) {g : Position d C ℤ} (hg : Small b U H g)
    (ha : Interior T m (t + 1) a) :
    tile T (reduce V g * a) = g * tile T a ∧ Interior T m t (reduce V g * a) := by
  have h (c : C) : T.tile (cell c (reduce V g * a)) = cell c g * T.tile (cell c a) ∧
      T.Interior m t (cell c (reduce V g * a)) := by
    rw [map_mul, reduce, cell_map]
    have hc : cell c g ∈ AGL.upper b ℤ := hg.upper
    exact T.step hc (hT.cost_le _ hc hg.lin (fun i => hg.off i c)) (ha c)
  refine ⟨cell_ext fun c => ?_, fun c => (h c).2⟩
  rw [cell_tile, map_mul _ g, cell_tile]
  exact (h c).1

theorem small_shift (hH : 1 ≤ H) {x : Matrix d C ℤ} (hx : ∀ i c, (x i c).natAbs ≤ U * H) :
    Small b U H (shift x) :=
  ⟨blockUnitriangular_one, by intro i j; simp [Matrix.one_apply]; split <;> simp [hH], hx⟩

theorem shift_tile [Nonempty C] (z : Matrix d C (ZMod V))
    (hw : ∀ i c, z i c ≠ 0 → T.w i = V) (a : Position d C (ZMod V)) :
    ∃ y : Matrix d C ℤ, (∀ i c, z i c = 0 → y i c = 0) ∧ (∀ i c, (y i c).natAbs ≤ V) ∧
      tile T (shift z * a) = shift y * tile T a := by
  choose y hs hb he using fun c => T.shift_tile (z.col c) (fun i => hw i c) (cell c a)
  refine ⟨Matrix.of fun i c => y c i, fun i c => hs c i, fun i c => hb c i, cell_ext fun c => ?_⟩
  simp only [cell_tile, map_mul, cell_shift]
  exact he c

end Position

/-! ## Two-block positions

The first block is for outer covectors `η`, the second for the slow
clock covectors `y`. In the representation on `[η, y, s]` (where `s`
is scalar clock variables, one per cell), a position acts by right
multiplication
```
  [η, y] ↦ [η, y] lin,    s ↦ s + [η, y] off.
```
-/

namespace Position

open Groups

variable {d C R S : Type*} [Fintype d] [DecidableEq d] [CommRing R] [CommRing S]

variable (p : Panel d C R) (g h : GL d R) (z : R) (x y : Matrix d C R) (f : R →+* S)

theorem yStep_injective : Function.Injective (yStep C (d := d) (R := R)) :=
  fun _ _ e => congrArg Prod.snd (glSum_injective (linear_injective e))

@[simp] theorem map_frame :
    map f (frame C g) = frame C (GeneralLinearGroup.map f g) :=
  Position.ext (by simp [map_glSum]) (Matrix.map_zero _ (map_zero _))

@[simp] theorem map_yStep :
    map f (yStep C g) = yStep C (GeneralLinearGroup.map f g) :=
  Position.ext (by simp [map_glSum]) (Matrix.map_zero _ (map_zero _))

@[simp] theorem map_transport :
    map f (transport g p) = transport (GeneralLinearGroup.map f g) (map f p) := by
  simp [transport_apply]

namespace Admissible

variable {p} {q : Panel d C R}

theorem central_comm (hp : p.Admissible) (x : Matrix d C R) :
    p * central x = central x * p := by
  rw [← mul_inv_eq_iff_eq_mul, central, conj_shift, hp.lin_eq]
  simp [fromBlocks_mul_fromRows]

end Admissible

variable {b : d → ℕ} {V : ℕ} [NeZero V]

variable {U H : ℕ}

theorem small_yStep (hH : 1 ≤ H) {g : GL d ℤ} (ht : g.val.BlockUnitriangular b)
    (hg : ∀ i j, (g.val i j).natAbs ≤ H) :
    Small (tier b) U H (yStep C g) := by
  constructor
  · exact blockUnitriangular_one.fromBlocks (ht.mono fun _ _ hij => Nat.succ_lt_succ hij)
  · rintro (_ | _) (_ | _) <;> simp [Matrix.one_apply, hg]
    split <;> simp [hH]
  · simp

theorem small_column (hH : 1 ≤ H) {z : ℤ} (hz : z.natAbs ≤ H) :
    Small (tier b) U H (column d C z) := by
  constructor
  · rintro (_ | _) (_ | _) hij <;> simp [Matrix.one_apply]
    simp [tier] at hij
  · rintro (_ | _) (_ | _) <;> simp [Matrix.one_apply, Matrix.intCast_apply] <;> split <;> simp [hz, hH]
  · simp

theorem small_yShift (hH : 1 ≤ H) {x : Matrix d C ℤ} (hx : ∀ i c, (x i c).natAbs ≤ U * H) :
    Small (tier b) U H (yShift x) :=
  small_shift hH (by rintro (_ | _) c <;> simp [hx])

theorem small_central (hH : 1 ≤ H) {x : Matrix d C ℤ} (hx : ∀ i c, (x i c).natAbs ≤ U * H) :
    Small (tier b) U H (central x) :=
  small_shift hH (by rintro (_ | _) c <;> simp [hx])

theorem central_tile [Nonempty C] (T : AGL.Tiling (tier b) V)
    (hw : ∀ i, T.w (.inl i) = V) (z : Matrix d C (ZMod V)) (a : Panel d C (ZMod V)) :
    ∃ y : Matrix d C ℤ, (∀ i c, (y i c).natAbs ≤ V) ∧
      tile T (central z * a) = central y * tile T a := by
  obtain ⟨y, hy, hb, he⟩ := shift_tile (T := T) (fromRows z 0) (by
    rintro (_ | _) c <;> simp [hw]) a
  refine ⟨y.toRows₁, fun i c => hb (.inl i) c, ?_⟩
  have he' : y.toRows₂ = 0 := Matrix.ext fun i c => hy (.inr i) c rfl
  simpa only [central, ← he', fromRows_toRows] using he

end Position

/-! ## Packing positions

Here we generalize over the block type `d` again. We pack a `d × C`
payload matrix over `ZMod U` in the offset: simply read it by reduction,
and let the remainder be the coarse part. A good coarse part is one that
allows at least one payload very interior. Then *all* payloads on that
coarse part are interior, since we can change between them by short moves. -/

open Position

variable {d C : Type*} {U V H : ℕ}

theorem payloadVal_mem [NeZero U] (j : Payload d C U) (i : d) (c : C) :
    0 ≤ payloadVal j i c ∧ payloadVal j i c < U :=
  ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (j i c).val_lt⟩

variable [Fintype d] [DecidableEq d] [Fintype C]

open Fintype (card)

theorem card_payload [DecidableEq C] [NeZero U] :
    card (Payload d C U) = U ^ (card d * card C) := by
  rw [Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun, ZMod.card,
    ← pow_mul, mul_comm]

theorem Position.card_le [NeZero V] :
    card (Position d C (ZMod V)) ≤ V ^ (card d * card d) * V ^ (card d * card C) := by
  classical
  rw [Fintype.card_congr Position.equiv, Fintype.card_prod, ← card_payload, ← card_payload]
  exact Nat.mul_le_mul_right _ (Fintype.card_le_of_injective _ Units.val_injective)

variable {b : d → ℕ} [NeZero U] [NeZero V]

namespace Atlas

variable (A : Atlas b C U V H)

omit [NeZero U] in
theorem exists_atlas (b : d → ℕ) (C : Type*) [Fintype C] [Nonempty C] {B e : ℕ}
    (hB : 2 ≤ B) (hc : 2 * card C ≤ B ^ e)
    (hV : U * B ^ AGL.Tiling.exponent (card d) e ∣ V) :
    Nonempty (Atlas b C U V (B ^ e)) := by
  let M := B ^ AGL.Tiling.exponent (card d) e
  have hp : (V / M) * M = V := Nat.div_mul_cancel ((dvd_mul_left ..).trans hV)
  obtain ⟨T, m, hT, _, hw⟩ :=
    AGL.Tiling.exists_adequate b e (V/M) hB (V := V) (dvd_of_eq hp)
  have hU : U ≤ V / M := Nat.le_div_iff_mul_le (by unfold M; exact Nat.pow_pos (by omega)) |>.mpr
    (Nat.le_of_dvd (NeZero.pos V) hV)
  exact ⟨{
    dvd := (dvd_mul_right ..).trans hV
    two_le := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans hc
    many := hc
    tiling := T
    margin := m
    adequate := ⟨hT.rare, fun g h h' ho => hT.cost_le g h h' (fun i =>
      (ho i).trans (Nat.mul_le_mul_right _ hU))⟩
    full := fun i hi => (hw i (by simp [hi])).trans hp
  }⟩

omit [NeZero U] in
theorem move_pack (c : A.Coarse) {i j : Payload d C U} {x : Matrix d C ℤ}
    (hx : x + payloadVal i = payloadVal j) :
    reduce V (shift x) * A.pack c i = A.pack c j := by
  rw [pack, pack, ← hx, shift_add, map_mul, mul_assoc]

/-- Can change arbitrarily inside a block without losing interiority too badly. -/
theorem pack_good [Nonempty C] (c : A.Coarse) (j : Payload d C U) {t : ℕ} (ht : t < H) :
    A.Good t (A.pack c j) := by
  obtain ⟨i, hi⟩ := c.property.2
  let x := payloadVal j - payloadVal i
  have hm : Small b U H (shift x) := by
    have hH : 1 ≤ H := le_trans (by decide) A.two_le
    refine small_shift hH (fun r c => le_trans ?_ (Nat.le_mul_of_pos_right U hH))
    have := payloadVal_mem i r c
    have := payloadVal_mem j r c
    dsimp [x]; omega
  rw [← A.move_pack c (show x + payloadVal i = payloadVal j from sub_add_cancel ..)]
  exact (step A.adequate hm (hi.mono ht)).2

theorem coarse_le :
    card A.Coarse ≤ V ^ (card d * card d) * (V / U) ^ (card d * card C) := by
  classical
  rw [← Nat.mul_le_mul_right_iff (Fintype.card_pos (α := Payload d C U))]
  conv_rhs => rw [card_payload, mul_assoc, ← mul_pow, Nat.div_mul_cancel A.dvd]
  rw [← Fintype.card_prod]
  exact (Fintype.card_le_of_injective _ A.pack_injective.uncurry).trans Position.card_le


/-! ## Ideal exchange protocol -/

open Equiv

section
variable {X B : Type*}

theorem exchange_pack (c : A.Coarse) (i j : Payload d C U) (x : B) :
    A.exchange (A.pack c i, j, x) = (A.pack c j, i, x) := by
  simp only [exchange, Perm.mul_apply, control_apply, update_apply, read_shift, read_pack,
    add_sub_cancel_left]
  rw [← mul_assoc, ← map_mul, ← shift_add, A.move_pack c (j := j) (by abel)]

end
end Atlas
end OAI.NumberTheory.Transcendence.CurvePeriods.Swap
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Swap_Phase
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Clock.aff_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Clock.zero_center _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Loop.step_high _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.act_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Stage.orient_inclusion _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Stage.place_inclusion _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Position commands and affine formulas

For an arm and a high place, we program arbitrary pure phase
translations in the position group. Crucially the word in elementary
commands is **fixed**, while the displacement varies and may be
controlled by another register (the carrier). The elementary
commands are exact unit/column commands and loop commands. Among
these only unit commands need to be controlled.

We also set up the affine substitution formulas (for future use on
the joint clocks), giving the representation in which phase
translations implement scalar-clock shifts possibly depending
on slow variables.

Paper 6 §i19–21.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Swap

open Matrix hiding ext map

/-! ## Affine action on clocks

For admissible positions

```
         [ I   B ]         [ s ]
   lin = [ 0   D ]   off = [ a ]
```

we have an action fixing outer covectors `η`. Writing covectors
as columns explicitly, it sends

* slow variables `y` to `Dᵀ y + Bᵀ η`
* scalar variables `z` to `z + aᵀ y + sᵀ η`.

We give the linear parts and offsets of this right action.
-/

namespace Position

variable {I d C : Type} [Fintype d] [DecidableEq d]
variable {R S : Type*} [CommRing R] [CommRing S]
variable (p : Panel d C R)

variable {p}

attribute [local simp] toRows₁_zero toRows₂_zero toBlocks₁₂_one toBlocks₂₂_one

variable (q : Panel d C R)

variable (f : R →+* S)

theorem map_block [DecidableEq C] :
    q.block.map f = (map f q).block := by
  rw [block, fromBlocks_map, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_zero _ (map_zero _)]
  rfl

theorem map_delta : q.delta.map f = (map f q).delta := by
  rw [delta, fromRows_map]
  rfl

theorem map_L [DecidableEq C] [DecidableEq I] :
    (q.L I).map f = (map f q).L I := by
  simp only [L, blockDiagonal_map _ f (map_zero _), map_block]

theorem map_drift (η : Matrix d I R) :
    f ∘ q.drift η = (map f q).drift (η.map f) := by
  unfold drift
  rw [← map_delta, ← Matrix.map_mul]
  rfl

theorem drift_central (x : Matrix d C R) (η : Matrix d I R) :
    (central x).drift η = fun y => fromRows (xᵀ * η) (0 : Matrix d I R) y.1 y.2 := by
  unfold drift
  rw [delta_central, fromRows_mul, Matrix.zero_mul]

theorem block_yStep [DecidableEq C] (g : GL d R) :
    (yStep C g).block = fromBlocks 1 0 0 g.valᵀ := by simp [block]

theorem L_yStep [DecidableEq C] [DecidableEq I] (g : GL d R) :
    (yStep C g).L I = Clock.yMat C (fun _ => g.valᵀ) := by
  simp [L, Clock.yMat_eq, block_yStep]

end Position

/-! ## Commands -/

open NumberField Position

variable {K d C : Type} [Field K] [Fintype d] [DecidableEq d]
variable (A : Arm K d) (v : InfinitePlace K)

variable {A v}

namespace Simple

theorem small (cmd : Simple A) {U H : ℕ} (h : cmd.bound ≤ H)
    {x : Phase d C} (hx : ∀ i c, (x i c).natAbs ≤ U) :
    (cmd.step x).Small (tier A.grade) U H := by
  cases cmd with
  | col z =>
    rw [bound] at h
    exact small_column (by omega) (by omega)
  | row a _ i k =>
    rw [bound] at h
    refine small_yShift (by omega) fun j c => ?_
    rw [vecMulVec_apply, Int.natAbs_mul, Nat.mul_comm]
    exact Nat.mul_le_mul (hx _ _) ((Finset.le_sup (Finset.mem_univ j)).trans (Nat.le_of_lt h))

/-- Simple commands are invariant under relevant changes of frame. -/
theorem stable (cmd : Simple A) {R : Type*} [CommRing R]
    (g : GL d R)
    (hg : ∀ a ∈ A.units, g.val *ᵥ (fun j => (a j : R)) = fun j => (a j : R))
    (x : Phase d C) :
    transport g (Position.map (Int.castRingHom _) (cmd.step x)) =
      Position.map (Int.castRingHom _) (cmd.step x) := by
  cases cmd with
  | col z => simp [step]
  | row a ha i k =>
    have e : (vecMulVec (k • a) (x i)).map (Int.castRingHom R) =
        vecMulVec ((k : R) • fun j => (a j : R)) (fun c => (x i c : R)) := by
      ext; rw [map_apply, vecMulVec_apply, vecMulVec_apply, Pi.smul_apply]; simp
    rw [step, map_yShift, transport_yShift, e, mul_vecMulVec, mulVec_smul, hg _ ha]

end Simple

namespace Cmd

/-! ## Reachability -/

variable (A v)

variable {A v}

theorem run_program (A : Arm K d) (v : InfinitePlace K) (x : Phase d C) :
    run (program A v) x = shift x :=
  Classical.choose_spec (Reach.phase A v) C x

end Cmd

/-! ## Slots and the exchange permutation

We reassociate products compared with `Atlas.exchange`, so an outer
buffer factor sits next to a "sheet" factor with free modular loop
action. This will feed directly to the loop gate.
-/

open Equiv

variable {U V H : ℕ} {B : Type}

theorem sheetAction_free (s : Sheet d C U V) :
    Function.Injective (fun g => sheetAction g s) :=
  fun _ _ e => yStep_injective (mul_right_cancel (congrArg Prod.fst e))

theorem controlled_loop (g : GL d ℤ) :
    controlled (fun _ => yStep C g) =
      (sheetAction (GeneralLinearGroup.map (Int.castRingHom (ZMod V)) g)).prodCongr
        (.refl B) (α₁ := Sheet d C U V) := by
  exact Perm.ext fun s => by simp [reduce, Prod.map]

variable [Fintype C] [NeZero V] {b : d → ℕ} (T : Atlas (tier b) C U V H)

theorem swap_pack [NeZero U] (c : T.Coarse) (i j : Carrier d C U) (x : B) :
    swap T ((T.pack c i, j), x) = ((T.pack c j, i), x) :=
  congrArg ((prodAssoc ..).symm) (T.exchange_pack c i j x)

theorem swap_eq :
    swap T (B := B) = controlled (fun i => shift (-payloadVal i)) *
      update T * controlled (fun i => shift (payloadVal i)) := by
  rw [swap, Atlas.exchange, map_mul, map_mul]
  rfl

variable (A v) [NeZero U]

/-- To implement an exchange (with additive cost), suffice a carrier update
and each command from a fixed word. -/
theorem induction_swap
    (works : ℕ → Perm (Sheet d C U V × B) → Prop)
    (one : works 0 1)
    (mul : ∀ {m n f g}, works m f → works n g → works (m + n) (f * g))
    (upd : works 1 (update T))
    (step : ∀ cmd ∈ Cmd.program A v, ∀ x : Carrier d C U → Phase d C,
      (∀ j i c, (x j i c).natAbs ≤ U) →
      works 1 (controlled (fun j => cmd.step (x j)))) :
    works (length A v) (swap T) := by
  have move (x : Carrier d C U → Phase d C) (hx : ∀ j i c, (x j i c).natAbs ≤ U) :
      works (Cmd.program A v).length (controlled (fun j => shift (x j))) := by
    simp_rw [← Cmd.run_program A v]
    generalize Cmd.program A v = l at step ⊢
    induction l with
    | nil =>
      change works _ (controlled 1)
      simpa
    | cons cmd l ih =>
      simp only [List.length_cons, Cmd.run_cons]
      rw [Nat.add_comm]
      change works _ (controlled ((fun j => cmd.step (x j)) * (fun j => Cmd.run l (x j))))
      rw [map_mul]
      exact mul (step cmd List.mem_cons_self x hx)
        (ih fun cmd' hc => step cmd' (List.mem_cons_of_mem _ hc))
  have h (j : Carrier d C U) (i : d ⊕ d) (c : C) :
      (payloadVal j i c).natAbs ≤ U := by
    have := payloadVal_mem j i c
    omega
  rw [swap_eq]
  exact mul (mul (move _ fun j i c => by simpa using h j i c) upd) (move _ h)

end OAI.NumberTheory.Transcendence.CurvePeriods.Swap
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Swap_Gauges
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inl _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inr _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.compound_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.mat_compound _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.mat_reindex _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exchange gauges

Each position determines a gauge on the joint clocks. It depends on
the chart (high or low). We establish how it's transported, for
simple commands (the exact moves), loop commands (each move as in
the gate model, possibly noisy), and the final central
displacements.

We work at a fixed stage of the asymptotic parameters and allow
an arbitrary integral choice of outer covectors `η`. Their
selection along with concrete charts and jumps will happen in
the final application to projected comparisons.

Paper 6 §i19–21.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Swap

open Matrix hiding ext map
open Bridge NumberField Pace Filter

set_option maxSynthPendingDepth 4

/-! ## Clock representation -/

namespace Position

variable {I C d : Type} [Fintype I] [Fintype C] [Fintype d]
variable [DecidableEq I] [DecidableEq C] [DecidableEq d]
variable {R S : Type*} [CommRing R] [CommRing S]
variable (p : Panel d C R) (k : Clock I C d) (η : Matrix d I R)

theorem act_mul {p : Panel d C R} (hp : p.Admissible) (q : Panel d C R) :
    (p * q).act k η = p.act k η * q.act k η := by
  unfold act
  rw [Clock.aff_mul k q.L_upper, L_mul q hp, drift_mul q hp]

theorem map_act (f : R →+* S) :
    (p.act k η).map f = (map f p).act k (η.map f) := by
  unfold act
  rw [Clock.aff_map, map_L, map_drift]

theorem act_yStep (g : GL d R) :
    (yStep C g).act k η = k.yLift (fun _ => g.valᵀ) := by
  rw [act, L_yStep, drift_yStep]
  rfl

theorem act_central (x : Matrix d C R) :
    (central x).act k η = k.shift ((central x).drift η) := by
  rw [Clock.shift_eq, act, L_central]

end Position

/-! ## Gauges at position labels -/

open Arith Position
open Seed (Cells)

variable {K d : Type} [Field K] [Fintype d] [DecidableEq d]

namespace Stage

variable {A : Arm K d} {L U V H : ℕ} [NeZero V]
variable (S : Stage A L U V H) (σ : Emb) (a : Label d (Cells L) V)

variable {S σ a} in
theorem nice_mono {s t : ℕ} (h : s ≤ t) (ha : S.Nice σ t a) :
    S.Nice σ s a := Interior.mono ha h

include S in
theorem horizon : 1 ≤ H := le_trans (by decide) S.T.two_le

theorem nice_inclusion_pack [NeZero U] (c : S.T.Coarse)
    (j : Carrier d (Cells L) U) {t : ℕ} (ht : t < H) :
    S.Nice inclusion t (S.T.pack c j) := by
  simpa only [Nice, orient_inclusion, transport_one] using S.T.pack_good c j ht

/-- Interiority is abundant even after changing modular frame. -/
theorem rare_not_nice {M : ℕ} (h : M * Fintype.card (Cells L) ≤ H) :
    Rare M (fun a => ¬ S.Nice σ H a) :=
  (S.T.rare_not_good h).equiv (transport (S.orient σ)).toEquiv

variable [NumberField K]

variable (p : Panel d (Cells L) ℤ)

theorem dR_apply :
    S.dR σ p = Position.map MvPolynomial.C
      (transport (S.frame σ) (Position.map (Int.castRingHom ℂ) p)) := rfl

variable (k : StageClock L d)

variable {p} in
theorem image_mul (hp : p.Admissible) (q : Panel d (Cells L) ℤ) :
    S.image σ (p * q) k = S.image σ p k * S.image σ q k := by
  unfold image
  rw [map_mul, act_mul _ _ (S.admissible_dR σ hp)]

theorem gauge_g : (S.gauge σ a).g k = S.image σ (S.lift σ a) k := rfl

theorem eventually_bounded : ∀ᶠ p in fast L, S.Bounded p := by
  unfold Bounded
  rw [eventually_all]
  intro a
  let g := S.dR inclusion (S.lift inclusion a)
  have hg : g.Admissible := S.admissible_dR inclusion (S.admissible_lift inclusion a)
  have h (k : Pace L → StageClock L d) (hk : LightMask k) :
      ∀ᶠ p in fast L, GaugeBound p (k p) (S.gauge inclusion a) :=
    hk.gaugeBound g.L_upper g⁻¹.L_upper
      (by rw [← L_mul g hg.inv, inv_mul_cancel, L_one])
      (by rw [← drift_mul g hg.inv, inv_mul_cancel, drift_one])
  exact (h _ (light_aMask L d)).and (h _ (light_cMask L d))

/-! ## Step rule -/

theorem traverses_one : S.Traverses σ a a (k := k) 1 :=
  fun t ha => ⟨nice_mono (Nat.le_succ t) ha, one_mul _⟩

variable {S σ a p} in
theorem traverses_step {b : Label d (Cells L) V}
    (hp : p.Small (tier A.grade) U H)
    (he : transport (S.orient σ) b = reduce V p * transport (S.orient σ) a) :
    S.Traverses σ a b (S.image σ p k) := by
  intro t ha
  obtain ⟨htile, hb⟩ := step S.T.adequate hp ha
  rw [← he] at htile hb
  change S.lift σ b = p * S.lift σ a at htile
  refine ⟨hb, ?_⟩
  rw [gauge_g, gauge_g, htile, image_mul _ _ _ (admissible_upper _ hp.upper)]

/-! ## Simple steps

We implement the simple commands by their direct action,
without changing frame. -/

private theorem map_int {R W : Type*} [CommRing R] [CommRing W] (f : R →+* W) :
    Position.map f (Position.map (Int.castRingHom _) p) = Position.map (Int.castRingHom _) p := by
  ext <;> simp

omit [NumberField K] in
theorem map_direct :
    (S.direct p k).map (MvPolynomial.map (Int.castRingHom ℂ)) =
      (Position.map (Int.castRingHom _) p).act k S.η := by
  rw [direct, map_act, map_int]
  rfl

variable (cmd : Simple A) (x : Phase d (Cells L))

theorem dR_simple :
    S.dR σ (cmd.step x) = Position.map (Int.castRingHom _) (cmd.step x) := by
  rw [dR_apply, cmd.stable _ (fun _ h => A.fixed h (S.place σ)), map_int]

variable {x} in
theorem traverses_simple (hb : cmd.bound ≤ H) (hx : ∀ i c, (x i c).natAbs ≤ U) :
    S.Traverses σ a (reduce V (cmd.step x) * a)
      ((S.direct (cmd.step x) k).map (MvPolynomial.map (Int.castRingHom ℂ))) := by
  rw [map_direct, ← S.dR_simple σ]
  refine traverses_step k (cmd.small hb hx) ?_
  rw [map_mul, reduce, cmd.stable _ (fun _ h => A.orient_fixed h S.v σ V)]

section
open scoped Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

omit [NumberField K] in
theorem eventually_smallBound : ∀ᶠ p in fast L, S.SmallBound p := by
  let s := {q : Panel d (Cells L) ℤ | q.Small (tier A.grade) U H}
  have : s.Finite := by
    let up {n : ℕ} {x : ℤ} (h : x.natAbs ≤ n) : ↥(Set.Icc (-(n : ℤ)) (n : ℤ)) :=
      ⟨x, by rw [Set.mem_Icc]; omega⟩
    refine Finite.of_injective (fun q : s =>
      ((fun i j => up (q.property.lin i j)), fun i c => up (q.property.off i c))) ?_
    intro q r e
    exact Subtype.ext (Position.ext
      (Units.ext (Matrix.ext fun i j => congrArg (fun z => (z.1 i j).val) e))
      (Matrix.ext fun i c => congrArg (fun z => (z.2 i c).val) e))
  unfold SmallBound
  refine (eventually_all_finite this).mpr (fun q _ => ?_)
  simp_rw [map_direct]
  exact ((light_aMask L d).aff _ _).bound_one

end

/-! ## Loop steps -/

theorem image_loop (p : Pace L) (g : GL d ℤ) :
    S.image σ (yStep (Cells L) g) (aMask p d) =
      (Loop.action A (S.place σ) p g).map MvPolynomial.C := by
  rw [image, dR_apply, map_yStep, transport_yStep, map_yStep, act_yStep,
    Loop.action, Clock.yLift_map]
  congr 1
  have e : Loop.dR A (S.place σ) g =
      (S.frame σ * GeneralLinearGroup.map (Int.castRingHom ℂ) g * (S.frame σ)⁻¹).val := by
    simp [Loop.dR, frame]
  rw [e]
  rfl

omit [NumberField K] in
theorem orient_step (g : GL d ℤ) :
    S.orient σ * Loop.step A S.v V σ g * (S.orient σ)⁻¹ = Loop.reduce V g := by
  unfold orient Loop.step; group

variable (p' : Pace L)

theorem traverses_loop {g : GL d ℤ} (hg : Loop.Allowed A H g) :
    S.Traverses σ a (yStep _ (Loop.step A S.v V σ g) * a)
      ((Loop.action A (S.place σ) p' g).map MvPolynomial.C) := by
  rw [← S.image_loop σ]
  refine traverses_step _ (small_yStep S.horizon hg.1 hg.2) ?_
  rw [map_mul, transport_yStep, S.orient_step, reduce, map_yStep]
  rfl

theorem traverses_loop_high {g : GL d ℤ} (hg : Loop.Allowed A H g) :
    S.Traverses inclusion a (yStep _ (Loop.reduce V g) * a)
      ((Loop.action A S.v p' g).map MvPolynomial.C) := by
  simpa only [place_inclusion, inclusion, Loop.step_high] using S.traverses_loop inclusion a p' hg

/-! ## Final displacement

An output label followed by a central displacement, used instead of
the original label, effectively inserts a scalar-clock shift.

For formulas it is convenient to work with the **negative** of the
label displacement. That is: the original label is obtained from
the new one by a central shift `x`. -/

theorem image_central (x : Matrix d (Cells L) ℤ) :
    S.image σ (central x) k = k.shift (S.displacement σ x) := by
  rw [image, dR_apply, map_central, transport_central, map_central, act_central, drift_central]
  rfl

variable {S σ a} {b : Label d (Cells L) V} {z : Matrix d (Cells L) ℤ}

theorem shift_of_lift (h : S.lift σ a = central z * S.lift σ b) :
    (S.gauge σ a).g k =
      (S.gauge σ b).g k * k.shift (S.displacement σ z) := by
  rw [gauge_g, gauge_g, h, ← (S.admissible_lift σ b).central_comm,
    S.image_mul σ k (S.admissible_lift σ b), image_central]

/-- High shift. The displacement is small, so lifts exactly
on packed labels (which are interior). -/
theorem shift_high (h : a = reduce V (central z) * b)
    (hb : S.Nice inclusion 1 b) (hz : ∀ i c, (z i c).natAbs ≤ U) :
    (S.gauge inclusion a).g k =
      (S.gauge inclusion b).g k * k.shift (S.displacement inclusion z) := by
  have hs := small_central (b := A.grade) S.horizon
    (fun i c => (hz i c).trans (Nat.le_mul_of_pos_right _ S.horizon))
  apply shift_of_lift
  simp only [Nice, orient_inclusion, transport_one] at hb
  simp only [h, lift, orient_inclusion, transport_one]
  exact (step (t := 0) S.T.adequate hs hb).1

variable (S σ)

/-- Low shift. After reorienting, displacement is still central
but need not be small. It lifts to some bounded central shift,
which can depend on the label. No interiority requirement here. -/
theorem shift_low (h : a = reduce V (central z) * b) :
    ∃ y : Matrix d (Cells L) ℤ, (∀ i c, (y i c).natAbs ≤ V) ∧
      (S.gauge σ a).g k =
        (S.gauge σ b).g k * k.shift (S.displacement σ y) := by
  let x := (S.orient σ).val * z.map (Int.castRingHom _)
  obtain ⟨y, hy, he⟩ := central_tile S.T.tiling (fun i => S.T.full _ rfl)
    x (transport (S.orient σ) b)
  refine ⟨y, hy, shift_of_lift _ ?_⟩
  rw [lift, h, map_mul, reduce, map_central, transport_central]
  exact he

end Stage
end OAI.NumberTheory.Transcendence.CurvePeriods.Swap
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Swap_Protocol
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inl _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inr _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.copies_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galMod _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sigma_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sum_gal _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.unit_gal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Protocol invariant for composing exchange commands

We track an arithmetic matrix for executing each word, along with
nearby model matrices at high (preferred embedding) and low (each
embedding in play). All on a joint mask × slot register. Between
gauge frames:

* The high model must act on slots alone, by some scalar matrix
  close to the intended permutation.
* At low the regular part of the model is to be a filtered operator
  blockwise; the rest must factor through a small dimension.

These residual conditions only hold from input slots interior for
the number of steps involved, at the chart in question.

We budget heights, norms, errors, filtration and rank so the
invariant composes cleanly with costs that are additive in the word
length.

Paper 6 §i21–22.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Swap

open Arith Bridge NumberField Pace
open Real (exp)
open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxSynthPendingDepth 4

open Matrix (Precise permMatrixHom)
open MvPolynomial (C)

variable {L : ℕ}

/-! ## Costs -/

section
variable (p : Pace L)

theorem precision_nonneg : 0 ≤ precision p := by unfold precision lam; positivity
theorem light_nonneg : 0 ≤ p.light := by unfold light; positivity
theorem cost_nonneg : 0 ≤ Loop.cost p := by unfold Loop.cost lam; positivity
theorem light_le_expense : p.light ≤ expense p :=
  le_add_of_nonneg_left (add_nonneg (cost_nonneg p) (by norm_num))
theorem expense_nonneg : 0 ≤ expense p := (light_nonneg p).trans (light_le_expense p)

theorem addition_add (m n : ℕ) : addition p (m + n) = addition p m + addition p n :=
  add_smul ..

theorem addition_one : addition p 1 = Loop.allowance p + Loop.allowance p := one_smul ..

end

/-! ## Slot frame -/

variable {d r : Type} [Fintype d] [DecidableEq d]

namespace Frames

variable (F : Frames L d r) {p : Pace L} (σ : Emb)

theorem of_resid (x y : r) (A : Block p d) :
    (F.G σ x).g _ * F.resid σ x y A * (F.G σ y).back _ = A := by
  rw [resid, ← mul_assoc, ← mul_assoc, Clock.Gauge.g_back, one_mul,
    mul_assoc, Clock.Gauge.g_back, mul_one]

theorem resid_zero (x y : r) : F.resid σ x y (0 : Block p d) = 0 := by
  simp [resid]

theorem resid_add (x y : r) (A B : Block p d) :
    F.resid σ x y (A + B) = F.resid σ x y A + F.resid σ x y B := by
  simp [resid, mul_add, add_mul]

theorem resid_smul (x y : r) (c : Poly L) (A : Block p d) :
    F.resid σ x y (c • A) = c • F.resid σ x y A := by
  simp [resid]

theorem resid_mul (x y z : r) (A B : Block p d) :
    F.resid σ x z (A * B) = F.resid σ x y A * F.resid σ y z B := by
  simp only [resid, mul_assoc]
  rw [← mul_assoc ((F.G σ y).g _), Clock.Gauge.g_back, one_mul]

variable (p)

variable {F p σ} {m n : ℕ} {x y z : r} {A B : Block p d} {a b : ℂ}

namespace High

theorem zero : F.High p n x y 0 0 := by
  intro t _
  simp [resid_zero]

theorem add (h : F.High p n x y A a) (h' : F.High p n x y B b) :
    F.High p n x y (A + B) (a + b) := by
  intro t hy
  rw [resid_add, (h t hy).1, (h' t hy).1, map_add, add_smul]
  exact ⟨rfl, fun hn => by rw [(h t hy).2 hn, (h' t hy).2 hn, add_zero]⟩

theorem smul (h : F.High p n x y A a) (c : ℂ) :
    F.High p n x y ((C c : Poly L) • A) (c * a) := by
  intro t hy
  rw [resid_smul, (h t hy).1, map_mul, mul_smul]
  exact ⟨rfl, fun hn => by rw [(h t hy).2 hn, mul_zero]⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Block p d} {g : ι → ℂ}
    (h : ∀ i, F.High p n x y (f i) (g i)) :
    F.High p n x y (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact zero
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih

theorem mul (h : F.High p m x y A a) (h' : F.High p n y z B b) :
    F.High p (m + n) x z (A * B) (a * b) := by
  intro t hz
  rw [← add_assoc] at hz
  obtain ⟨he', hb⟩ := h' _ hz
  rw [resid_mul _ _ _ y, he']
  by_cases hy : F.Nice inclusion (t + m) y
  · obtain ⟨he, ha⟩ := h t hy
    refine ⟨?_, fun hn => by rw [ha hn, zero_mul]⟩
    rw [he, smul_mul_assoc, one_mul, map_mul, mul_smul]
  · rw [hb hy]
    simp

end High

namespace Low

theorem zero : F.Low p σ n x y 0 := by
  intro t _
  rw [resid_zero]
  exact ⟨.zero, fun _ => rfl⟩

theorem add (h : F.Low p σ n x y A) (h' : F.Low p σ n x y B) :
    F.Low p σ n x y (A + B) := by
  intro t hy
  rw [resid_add]
  exact ⟨(h t hy).1.add (h' t hy).1,
    fun hn => by rw [(h t hy).2 hn, (h' t hy).2 hn, add_zero]⟩

theorem smul (h : F.Low p σ n x y A) (c : Poly L) :
    F.Low p σ n x y (c • A) := by
  intro t hy
  rw [resid_smul]
  exact ⟨(h t hy).1.smul c, fun hn => by rw [(h t hy).2 hn, smul_zero]⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Block p d}
    (h : ∀ i, F.Low p σ n x y (f i)) :
    F.Low p σ n x y (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)

theorem mul (h : F.Low p σ m x y A) (h' : F.Low p σ n y z B) :
    F.Low p σ (m + n) x z (A * B) := by
  intro t hz
  rw [← add_assoc] at hz
  by_cases hy : F.Nice σ (t + m) y
  · rw [resid_mul _ _ _ y, addition_add]
    exact ⟨(h t hy).1.mul (h' _ hz).1, fun hn => by rw [(h t hy).2 hn, zero_mul]⟩
  · rw [(h' _ hz).2 hy, mul_zero, resid_zero]
    exact ⟨.zero, fun _ => rfl⟩

end Low

namespace Transit

theorem eq_one (h : F.Transit σ n x y A) {t : ℕ} (hy : F.Nice σ (t + n) y) :
    F.resid σ x y A = 1 := by
  rw [resid, mul_assoc, (h t hy).2, Clock.Gauge.back_g]

theorem high (h : F.Transit inclusion n x y A) :
    F.High p n x y A 1 := by
  intro t hy
  rw [map_one, one_smul]
  exact ⟨h.eq_one hy, fun hn => (hn (h t hy).1).elim⟩

theorem low (h : F.Transit σ n x y A) :
    F.Low p σ n x y A := by
  intro t hy
  rw [h.eq_one hy]
  exact ⟨.one, fun hn => (hn (h t hy).1).elim⟩

/-- Low, allowing local noise before and after a loop command. -/
theorem sandwich (h : F.Transit σ 1 x y A)
    {P Q : Block p d}
    (hP : Clock.Filtered (Loop.allowance p) P) (hQ : Clock.Filtered (Loop.allowance p) Q) :
    F.Low p σ 1 x y (P * A * Q) := by
  intro t hy
  refine ⟨?_, fun hn => (hn (h t hy).1).elim⟩
  rw [resid_mul _ _ _ y, resid_mul _ _ _ x, h.eq_one hy, mul_one, addition_one]
  exact ((F.G σ x).back_conj hP).mul ((F.G σ y).back_conj hQ)

end Transit
end Frames

/-! ## The protocol invariant -/

variable [Fintype r] [DecidableEq r]

theorem target_apply (f : Equiv.Perm r) (x y : r) :
    permMatrixHom f x y = if x = f y then (1 : ℂ) else 0 := by
  simp [Equiv.symm_apply_eq]

theorem target_norm (f : Equiv.Perm r) :
    ‖(permMatrixHom f : Matrix r r ℂ)‖ ≤ exp 0 := by
  have e : permMatrixHom f = (1 : Matrix r r ℂ).submatrix id f :=
    Matrix.ext fun x y => by rw [target_apply, Matrix.submatrix_apply, Matrix.one_apply]; rfl
  rw [e, Real.exp_zero]
  exact (Matrix.opNorm_submatrix_le _ _ f.injective).trans Matrix.opNorm_one_le

namespace Frames

variable (F : Frames L d r) (p : Pace L)

variable {F p} {m n : ℕ} {f g : Equiv.Perm r}

theorem Works.mul (h : F.Works p m f) (h' : F.Works p n g) :
    F.Works p (m + n) (f * g) := by
  obtain ⟨A, H, X, hA, hH, hX, hhigh, hlow⟩ := h
  obtain ⟨A', H', X', hA', hH', hX', hhigh', hlow'⟩ := h'
  unfold Works
  simp only [map_mul, Nat.cast_add, add_mul]
  refine ⟨A * A', H * H', X * X', hA.mul hA', ?_, hX.mul hX', ?_, ?_⟩
  · rw [Matrix.map_mul]
    exact hH.mul hH'
  · intro x y
    rw [cut_mul, Matrix.mul_apply]
    exact High.sum _ (fun z => (hhigh x z).mul (hhigh' z y))
  · intro σ hσ
    obtain ⟨D, B, hD, hB, hl⟩ := hlow σ hσ
    obtain ⟨D', B', hD', hB', hl'⟩ := hlow' σ hσ
    rw [Matrix.map_mul]
    refine ⟨D * D', B * B', hD.mul hD', ?_, ?_⟩
    · rw [← sub_add_sub_cancel _ (B * D'), ← sub_mul, ← mul_sub]
      exact (hB.mul_right _).add (hB'.mul_left _)
    · intro x y
      rw [cut_mul]
      exact Low.sum _ (fun z => (hl x z).mul (hl' z y))

/-! ## Exact moves -/

/-- Exact implementation by integral-polynomial blocks. -/
theorem works_of_exact
    (W : r → Matrix (aMask p d).Idx (aMask p d).Idx (IntPoly L))
    (hb : ∀ y, ‖(W y).map (MvPolynomial.map (Int.castRingHom ℂ))‖ ≤ exp (n * expense p))
    (ht : ∀ σ y, F.Transit σ n (f y) y ((W y).map (MvPolynomial.map (Int.castRingHom ℂ)))) :
    F.Works p n f := by
  let w y := (W y).map (MvPolynomial.map (Int.castRingHom qbar))
  let A : Matrix (Index p d r) (Index p d r) (ArithPoly L) :=
    (Matrix.blockDiagonal w).submatrix (Prod.map id f.symm) id
  have map_w (σ : Emb) (y : r) :
      (w y).map (MvPolynomial.map σ) = (W y).map (MvPolynomial.map (Int.castRingHom ℂ)) :=
    Matrix.ext fun i j => (MvPolynomial.map_map _ σ (W y i j)).trans
      (congrArg (fun t => MvPolynomial.map t (W y i j)) (Subsingleton.elim _ _))
  have hd : Den (n * expense p) 1 :=
    Den.one.mono (mul_nonneg (by positivity) (expense_nonneg p))
  have hA : Budget (n * expense p) 1 A := by
    refine (Budget.blockDiagonal hd (fun y => ⟨hd, ?_, ?_⟩)).submatrix _ Function.injective_id
    · refine clears_one.mpr (fun i j => mem_ints.mpr fun e => ?_)
      change IsIntegral ℤ (MvPolynomial.coeff e
        (MvPolynomial.map (Int.castRingHom qbar) (W y i j)))
      rw [MvPolynomial.coeff_map_apply]
      exact isIntegral_intCast _
    · intro σ
      rw [map_w]
      exact hb y
  have he (σ : Emb) (x y : r) :
      cut (A.map (MvPolynomial.map σ)) x y =
        if x = f y then (W y).map (MvPolynomial.map (Int.castRingHom ℂ)) else 0 := by
    change (cut (Matrix.blockDiagonal w) (f.symm x) y).map (MvPolynomial.map σ) = _
    simp only [cut_blockDiagonal, Equiv.symm_apply_eq]
    split
    · subst x; rw [Equiv.symm_apply_apply, map_w]
    · exact Matrix.map_zero _ (map_zero _)
  refine ⟨A, _, permMatrixHom f, hA.height, .refl (hA.house _),
    (Precise.refl (target_norm f)).mono (by positivity), ?_, ?_⟩
  · intro x y
    rw [he, target_apply]
    split
    · subst x; exact (ht inclusion y).high
    · exact .zero
  · intro σ _
    refine ⟨A.map (MvPolynomial.map σ), A.map (MvPolynomial.map σ), .refl (hA.house _), ?_, ?_⟩
    · rw [sub_self]
      exact Factors.zero.mono (by unfold thin; positivity)
    · intro x y
      rw [he]
      split
      · subst x; exact (ht σ y).low
      · exact .zero

theorem works_of_trivial (h : ∀ σ y, F.Transit (p := p) σ n (f y) y 1) :
    F.Works p n f := by
  refine works_of_exact (fun _ => 1) ?_ ?_
  · intro _
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact Matrix.opNorm_one_le.trans (Real.one_le_exp
      (mul_nonneg (by positivity) (expense_nonneg p)))
  · intro σ y
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact h σ y

theorem Works.one : F.Works p 0 1 :=
  works_of_trivial (fun _ _ _ h => ⟨h, one_mul _⟩)

end Frames

/-! ## Loop gates -/

namespace Frames

open Matrix

variable {K : Type} [Field K]
variable {A : Arm K d} {v : InfinitePlace K} {p : Pace L}
variable {V h : ℕ} {f : GL d (ZMod V) →* Equiv.Perm r}
variable {F : Frames L d (r × Buffer p)} {x y : r × Buffer p}
variable {N : Matrix (aMask p d).Idx (aMask p d).Idx ℂ}

private theorem vacuum (g : GL d ℤ) :
    Loop.action A v p g 0 0 = 1 := by
  simp [Loop.action, Clock.yLift, Clock.aff_apply, PolyAction.monoEval]

omit [Fintype r] [DecidableEq r] in
theorem high_loop (hN : N ∈ Loop.highSpace A v p f h x.1 y.1)
    (ht : ∀ g, Loop.Allowed A h g → x.1 = f (Loop.reduce V g) y.1 →
      F.Transit inclusion 1 x y ((Loop.action A v p g).map C)) :
    F.High p 1 x y (N.map C) (N 0 0) := by
  induction hN using Submodule.span_induction with
  | mem N hN =>
    obtain ⟨g, hg, hx, rfl⟩ := hN
    rw [vacuum]
    exact (ht g hg hx).high
  | zero =>
    rw [Matrix.map_zero _ (map_zero _)]
    exact .zero
  | add _ _ _ _ ih ih' =>
    rw [Matrix.map_add _ (map_add _)]
    exact ih.add ih'
  | smul c _ _ ih =>
    rw [Matrix.map_smul' _ _ _ (map_mul _)]
    exact ih.smul c

private theorem vacuum_target (g : GL d ℤ) :
    (Loop.target A v p f g).submatrix (0, ·) (0, ·) =
      permMatrixHom ((f (Loop.reduce V g)).prodCongr (.refl (Buffer p))) := by
  apply Matrix.ext
  intro x y
  rw [target_apply]
  by_cases he : x.2 = y.2 <;> simp [Loop.target, vacuum, Matrix.one_apply, Prod.ext_iff, he]

variable [NumberField K] [NeZero V] {i : RootI K}

omit [Fintype r] [DecidableEq r] in
theorem low_loop {σ : Emb} (hN : N ∈ Loop.lowSpace i A v p f h σ x.1 y.1)
    (ht : ∀ g, Loop.Allowed A h g → x.1 = f (Loop.step A v V σ g) y.1 →
      F.Transit σ 1 x y ((Loop.action A (i.move v σ) p g).map C)) :
    F.Low p σ 1 x y (N.map C) := by
  induction hN using Submodule.span_induction with
  | mem N hN =>
    obtain ⟨g, hg, hx, P, Q, hP, hQ, rfl⟩ := hN
    rw [Matrix.map_mul, Matrix.map_mul]
    exact (ht g hg hx).sandwich (hP.map _) (hQ.map _)
  | zero =>
    rw [Matrix.map_zero _ (map_zero _)]
    exact .zero
  | add _ _ _ _ ih ih' =>
    rw [Matrix.map_add _ (map_add _)]
    exact ih.add ih'
  | smul c _ _ ih =>
    rw [Matrix.map_smul' _ _ _ (map_mul _)]
    exact ih.smul _

variable {g : GL d ℤ} (a : Loop.Gate i A v p f g h)

private theorem fault :
    Precise (faultPrecision p) 2
      (permMatrixHom ((f (Loop.reduce V g)).prodCongr (.refl (Buffer p))))
      (a.model.submatrix (0, ·) (0, ·)) := by
  rw [← zero_add (2 : ℝ)]
  refine Precise.of_error (by unfold faultPrecision; positivity) (target_norm _) ?_
  rw [← vacuum_target (A := A) (v := v), norm_sub_rev, zero_sub, faultPrecision, ← neg_mul]
  exact (opNorm_submatrix_le (a.model - Loop.target A v p f g) _ (Prod.mk_right_injective _)).trans a.fault

private theorem spread (σ : Emb) :
    (a.mat.map C).map (MvPolynomial.map (σ := Vars L) σ) =
      (a.mat.map σ).map C :=
  Matrix.ext fun _ _ => MvPolynomial.map_C ..

private theorem height : GateHeight (expense p) (a.mat.map (C (σ := Vars L))) := by
  have : Loop.cost p ≤ expense p :=
    le_trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))
      (le_add_of_nonneg_right (light_nonneg _))
  obtain ⟨D, hd, he⟩ := a.clears
  refine GateHeight.mono ⟨D, hd, ?_, ?_⟩ this
  · intro x y
    rw [map_apply, ← map_mul, C_mem_ints]
    exact he x y
  · intro σ
    rw [spread]
    exact (opNorm_map_le _ _ (fun _ => (MvPolynomial.norm_C _).le)).trans (a.house _)

private theorem precise {σ : Emb} {D} (he : ‖a.mat.map σ - D‖ ≤ Loop.noise p) :
    Precise (precision p) (expense p)
      ((a.mat.map C).map (MvPolynomial.map (σ := Vars L) σ)) (D.map C) := by
  rw [spread]
  refine ((Precise.of_error (precision_nonneg p) (a.house σ) ?_).mono
    (le_add_of_nonneg_right (light_nonneg p))).map _ (fun _ => (MvPolynomial.norm_C _).le)
  exact he.trans (Real.exp_le_exp.mpr (by rw [sub_eq_add_neg]; exact le_add_of_nonneg_left (cost_nonneg p)))

include a in
/-- Use a loop gate. On the sheet part we have a modular action; each
step allowed in the model is expected to transport the frames exactly. -/
theorem works_of_gate
    (high : ∀ x y : r × Buffer p, ∀ u, Loop.Allowed A h u →
      x.1 = f (Loop.reduce V u) y.1 →
      F.Transit inclusion 1 x y ((Loop.action A v p u).map C))
    (low : ∀ σ, ∀ x y : r × Buffer p, ∀ u, Loop.Allowed A h u →
      x.1 = f (Loop.step A v V σ u) y.1 →
      F.Transit σ 1 x y ((Loop.action A (i.move v σ) p u).map C)) :
    F.Works p 1 ((f (Loop.reduce V g)).prodCongr (.refl (Buffer p))) := by
  unfold Works
  simp only [Nat.cast_one, one_mul]
  refine ⟨_, _, _, height a, precise a a.precise, fault a, ?_, ?_⟩
  · intro x y
    exact high_loop (a.high x y) (high x y)
  · intro σ hσ
    obtain ⟨P, B, hP, hB, he⟩ := a.low σ hσ
    refine ⟨_, P.map C, precise a he, ?_, fun x y => low_loop (hP x y) (low σ x y)⟩
    rw [Matrix.map_add _ (map_add _), add_sub_cancel_left]
    exact hB.map C

end Frames

/-! ## Availability for the phase program -/

variable {K : Type} [Field K] [NumberField K]
variable {A : Arm K d} {v : InfinitePlace K}

open Filter

namespace Cmd

variable {i : RootI K} (hl : A.Lifted Loop.GatePrimitives i)

include hl

theorem eventually_ready (cmd : Cmd A v) :
    ∃ c : ℕ, ∀ᶠ L in atTop, ∀ᶠ p in fast L, ∀ H, 2 ^ (c * R L) ≤ H → cmd.Ready i p H := by
  cases cmd with
  | plain cmd =>
    refine ⟨cmd.bound, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with L hL
    refine Eventually.of_forall fun p H hH => le_trans ?_ hH
    exact le_trans (Nat.le_mul_of_pos_right _ (by unfold R; positivity))
      (Nat.lt_two_pow_self.le)
  | loop g hg =>
    obtain ⟨c, hc⟩ := Loop.available_of_lifted hl hg
    refine ⟨c, ?_⟩
    filter_upwards [hc] with L hL
    filter_upwards [hL] with p hp
    intro H hH V _ hv hv' S _ _ f hf
    exact (hp hv hv' f hf).map fun a => a.mono hH

theorem eventually_list_ready (l : List (Cmd A v)) :
    ∃ c : ℕ, ∀ᶠ L in atTop, ∀ᶠ p in fast L, ∀ H, 2 ^ (c * R L) ≤ H →
      ∀ cmd ∈ l, Ready i p H cmd := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons cmd l ih =>
    obtain ⟨c, hc⟩ := eventually_ready hl cmd
    obtain ⟨e, he⟩ := ih
    refine ⟨max c e, ?_⟩
    filter_upwards [hc, he] with L hc he
    filter_upwards [hc, he] with p hc he
    intro H hH cmd' hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hc H (le_trans (by gcongr <;> first | exact le_max_left _ _ | simp) hH)
    · exact he H (le_trans (by gcongr <;> first | exact le_max_right _ _ | simp) hH) _ hm

end Cmd

/-! ## Executing the swap -/

open Seed (Cells)

namespace Stage

variable {U V H : ℕ} [NeZero V]
variable (S : Stage A L U V H)

variable {S} {p : Pace L}

theorem transit_of_traverses {σ : Emb} {x y : Ambient p d U V} {B : Block p d}
    (h : S.Traverses σ y.1.1 x.1.1 B) :
    (S.frames p).Transit σ 1 x y B :=
  fun t hy => h t hy

variable [NeZero U]

theorem works_swap (hv : 2 ≤ V) (hv' : V ≤ Pace.K L (depth L))
    (hb : S.SmallBound p)
    (hr : ∀ cmd ∈ Cmd.program A S.v, Cmd.Ready S.i p H cmd) :
    (S.frames p).Works p (length A S.v) (swap S.T) := by
  refine induction_swap A S.v S.T _ .one (fun h h' => h.mul h') ?_ ?_
  · exact Frames.works_of_trivial (fun σ y =>
      transit_of_traverses (S.traverses_one σ y.1.1 _))
  intro cmd hcmd x hx
  have hc := hr cmd hcmd
  cases cmd with
  | plain cmd =>
    refine Frames.works_of_exact (fun y => S.direct (cmd.step (x y.1.2)) _) ?_ ?_
    · intro y
      rw [Nat.cast_one, one_mul]
      exact (hb _ (cmd.small hc (hx _))).trans (Real.exp_le_exp.mpr (light_le_expense _))
    · intro σ y
      exact transit_of_traverses (S.traverses_simple σ y.1.1 _ cmd hc (hx y.1.2))
  | loop g hg =>
    obtain ⟨a⟩ := hc hv hv' (sheetAction (C := Cells L) (U := U)) sheetAction_free
    simp only [Cmd.step, controlled_loop]
    refine Frames.works_of_gate a ?_ ?_
    · intro s t u hu he
      apply transit_of_traverses
      rw [he]
      exact S.traverses_loop_high _ p hu
    · intro σ s t u hu he
      apply transit_of_traverses
      rw [he]
      exact S.traverses_loop σ _ p hu

end Stage
end OAI.NumberTheory.Transcendence.CurvePeriods.Swap
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Swap_Restriction
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.score_nonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Marks.instFintypeSubtypePlaceMem _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inl _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inr _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restricting to the packed interior

From an implementation of the exchange permutation in our ambient
slot, cut down to the positions and slots used by the Swap Lemma,
taking one more rank loss at low. We obtain the `Bridge.Exchange`
and `Exchange.Low` specifications, given suitable hypotheses for

* realizing high jumps via small integral displacements;
* interpreting the low displacements (not necessarily small) as
  jumps at the next scale;
* budget and growth bookkeeping;
* the inputs for the ambient protocol.

We also complete the tile counts and schedule estimates, leading
to the general exchange theorem `admitsSwap_of_jump`.

Paper 6 §i21–22.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Swap

open Bridge NumberField Pace
open Real (exp)
open scoped Matrix Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option maxSynthPendingDepth 4

open Matrix hiding map
open Fintype (card)
open Arith

/-! ## Allowances -/

variable {L : ℕ}

/-! ## Thin loss for slots at the boundary -/

theorem factors_rare {ι κ S : Type} [Fintype κ] [Semiring S]
    {P : κ → Prop} {D : Matrix ι κ S} (hr : Rare (rarity L) P)
    (hz : ∀ i j, ¬P j → D i j = 0) :
    Factors (thin L κ) D := by
  classical
  refine ⟨Subtype P, inferInstance, ?_, D.submatrix id Subtype.val,
    (1 : Matrix κ κ S).submatrix Subtype.val id, ?_⟩
  · rw [Rare, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hr
    rw [thin, neg_mul, Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos _)]
    have hb : _ ≤ (rarity L : ℝ) := Nat.le_ceil (exp (200 * R L))
    exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans (by exact_mod_cast hr)
  · ext i j
    rw [mul_apply]
    change ∑ k : Subtype P, D i k * (1 : Matrix κ κ S) k j = D i j
    by_cases hj : P j
    · rw [Finset.sum_eq_single_of_mem (⟨j, hj⟩ : Subtype P) (Finset.mem_univ _)]
      · simp
      · intro k _ hk
        rw [Matrix.one_apply_ne (show k.val ≠ j from fun e => hk (Subtype.ext e)), mul_zero]
    · rw [hz i j hj]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      rw [Matrix.one_apply_ne (show k.val ≠ j from fun e => hj (e ▸ k.property)), mul_zero]

variable {d r : Type} [Fintype d] [DecidableEq d]

namespace Frames

variable [Fintype r]
variable {p : Pace L} {F : Frames L d r} {w : ℕ} {σ : Emb}

/-- Discard boundary columns of the regular part. -/
theorem trim {B : Op p d r} (hB : ∀ x y, F.Low p σ w x y (cut B x y))
    (hr : Rare (rarity L) (fun y => ¬F.Nice σ w y)) :
    ∃ B' : Op p d r,
      (∀ x y, Clock.Filtered (addition p w) (F.resid σ x y (cut B' x y))) ∧
      Factors (thin L (Index p d r)) (B - B') := by
  classical
  let B' : Op p d r := Matrix.of fun i j => if F.Nice σ w j.2 then B i j else 0
  refine ⟨B', fun x y => ?_, factors_rare (hr.snd _) ?_⟩
  · by_cases h : F.Nice σ w y
    · rw [show cut B' x y = cut B x y from Matrix.ext (by simp [B', h])]
      exact (hB x y 0 (by simpa)).1
    · rw [show cut B' x y = 0 from Matrix.ext (by simp [B', h]), resid_zero]
      exact .zero
  · intro i j hj
    simp [B', not_not.mp hj]

/-! ## Turning residuals into Bridge models -/

variable {t : Tiles}

variable {G : t.Pos → StageGauge L d} {e : t.Slot p ↪ r}

omit [Fintype r] in
theorem gauged_eq (hg : ∀ x, F.G σ (e x) = G (t.pos x))
    {B : Op p d r} {C : Op p d (t.Slot p)}
    (h : ∀ x y, cut C x y = F.resid σ (e x) (e y) (cut B (e x) (e y))) :
    gauged t p G C = B.submatrix (expand e) (expand e) := by
  refine cut_ext (fun x y => ?_)
  rw [gauged, cut_mul_diag, cut_diag_mul, h, ← hg, ← hg, of_resid]
  rfl

omit [Fintype r] in
theorem ideal_eq (hg : ∀ x, F.G inclusion (e x) = G (t.pos x))
    {B : Op p d r} {X : Matrix r r ℂ}
    (h : ∀ x y, F.High p w x y (cut B x y) (X x y))
    (hn : ∀ x, F.Nice inclusion w (e x)) :
    ideal t p G (X.submatrix e e) = B.submatrix (expand e) (expand e) := by
  refine gauged_eq hg fun x y => ?_
  rw [cut_kronecker]
  exact (h (e x) (e y) 0 (by simpa using hn y)).1.symm

theorem low_decompose (hg : ∀ x, F.G σ (e x) = G (t.pos x))
    {D B : Op p d r}
    (hd : Factors (w * thin L (Index p d r)) (D - B))
    (hB : ∀ x y, F.Low p σ w x y (cut B x y))
    (hr : Rare (rarity L) (fun y => ¬F.Nice σ w y))
    (ha : Allowance p w) (hdense : card r ≤ 2 * card (t.Slot p)) :
    ∃ C N : Op p d (t.Slot p),
      (∀ i j, Clock.Filtered (added p) (cut C i j)) ∧
      Factors (exp (-100 * R L) * card (t.GateIdx p d)) N ∧
      gauged t p G C + N = D.submatrix (expand e) (expand e) := by
  obtain ⟨B', hf, hb⟩ := trim hB hr
  let C : Op p d (t.Slot p) := Matrix.of fun x y =>
    F.resid σ (e x.2) (e y.2) (cut B' (e x.2) (e y.2)) x.1 y.1
  refine ⟨C, (D - B').submatrix (expand e) (expand e),
    fun x y => (hf (e x) (e y)).mono ha.filtration, ?_, ?_⟩
  · have hc : (card (Index p d r) : ℝ) ≤ 2 * card (t.GateIdx p d) := by
      rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hdense) (by positivity)
    rw [← sub_add_sub_cancel D B B']
    refine ((hd.add hb).submatrix ..).mono ?_
    rw [← add_one_mul, thin, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hc (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha.thin (by positivity)
  · rw [gauged_eq hg (B := B') (fun _ _ => by rfl), submatrix_sub, Pi.sub_apply, Pi.sub_apply, add_sub_cancel]

variable [DecidableEq r]

theorem fault_bound {f : Equiv.Perm r} (he : ∀ x, f (e x) = e (t.swap p x))
    (ha : Allowance p w) {X : Matrix r r ℂ}
    (h : Precise (faultPrecision p) (w * 2) (permMatrixHom f) X) :
    ‖X.submatrix e e - t.swapMat p ℂ‖ ≤ exp (-(M p : ℝ)) := by
  have he' : (permMatrixHom f).submatrix e e = t.swapMat p ℂ :=
    Matrix.ext fun x y => by
      simp only [submatrix_apply, target_apply, he, e.injective.eq_iff, Tiles.swapMat_apply]
  rw [← he']
  exact (h.submatrix e e.injective).symm.error.trans (Real.exp_le_exp.mpr ha.fault)

theorem win {n τ : Type} [Fintype n] {s : ℕ} {j : n ↪ Lane L}
    {views : Emb → τ → Prop} {hi : Matrix n n ℂ} {lo : τ → Matrix n n ℂ}
    {f : Equiv.Perm r}
    (hw : F.Works p w f) (ha : Allowance p w)
    (hviews : ∀ σ v, views σ v → RootI.Good σ)
    (e : t.Slot p ↪ r) (he : ∀ x, f (e x) = e (t.swap p x))
    (hdense : card r ≤ 2 * card (t.Slot p))
    (hn : ∀ x, F.Nice inclusion w (e x))
    (hr : ∀ σ, Rare (rarity L) (fun y => ¬F.Nice σ w y))
    (G : Emb → t.Pos → StageGauge L d)
    (hg : ∀ σ x, F.G σ (e x) = G σ (t.pos x))
    (hb : ∀ x, GaugeBound p (aMask p d) (G inclusion x) ∧
      GaugeBound p (cMask p d) (G inclusion x))
    (hm : ∀ z : Jump L s n, ∃ move : t.Start → t.P,
      (∃ c : ℂ, ∀ a, t.score (move a) = t.score (t.start a) + c) ∧
      (∀ a b, Displaces t p (G inclusion) (t.start a, b) (move a, b) j hi z) ∧
      ∀ σ v, views σ v → ∀ a b, ∃ z' : Jump L (s + 1) n,
        Displaces t p (G σ) (t.start a, b) (move a, b) j (lo v) z') :
    ∃ E : Exchange t p d j s hi, E.Low views lo := by
  choose move hs hhigh hlow using hm
  obtain ⟨A, H, X, hA, hH, hX, hcut, hat⟩ := hw
  let E : Exchange t p d j s hi := {
    G := G inclusion
    move := move
    X := X.submatrix e e
    gate := A.submatrix (expand e) (expand e)
    boundsA x := (hb x).1
    boundsC x := (hb x).2
    score_move := hs
    displaces := hhigh
    fault := fault_bound he ha hX
    height := (hA.submatrix _ (expand e).injective).mono ha.cost
    high := by
      rw [ideal_eq (hg _) hcut hn]
      exact (hH.submatrix (expand e) (expand e).injective).error.trans ha.error }
  refine ⟨E, fun σ v hv => ?_⟩
  obtain ⟨D, B, hD, hd, hB⟩ := hat σ (hviews σ v hv)
  obtain ⟨C, N, hf, hN, heq⟩ := low_decompose (hg σ) hd hB (hr σ) ha hdense
  refine ⟨G σ, C, N, fun z => hlow z σ v hv, hf, hN, ?_⟩
  rw [heq]
  exact (hD.submatrix (expand e) (expand e).injective).error.trans ha.error

end Frames

/-! ## Score and interior for payloads

Encode a payload as a complex number so that any non-wrapping move
by an integer vector affects the score by a constant additive change.
We use a rationally independent family for simplicity (only payload-score
injectivity would be needed).

Designate an interior for small moves. The resulting inclusion of starts
is to have very little overhead; we use rarity estimates directly to
prove this.
-/

variable {U : ℕ}

namespace Margin

variable (b : Margin U) {D C : Type}

variable [NeZero U]

theorem val_move {x : Matrix D C ℤ} (hx : ∀ i c, (x i c).natAbs ≤ b.size)
    (a : Subtype b.Inside) :
    x + payloadVal (b.move x a) = payloadVal a.val := by
  rw [move, val_cast, add_sub_cancel]
  intro i c
  have := a.property i c
  specialize hx i c
  rw [Matrix.sub_apply]
  omega

theorem rare_boundary {A : ℕ} (h : A * 2 * b.size ≤ U) :
    Rare A (fun x : ZMod U =>
      ¬ ((b.size : ℤ) ≤ x.val ∧ (x.val : ℤ) + b.size < U)) := by
  cases U with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ u =>
    change Rare A (fun x : Fin (u + 1) =>
      ¬ ((b.size : ℤ) ≤ x.val ∧ (x.val : ℤ) + b.size < (u + 1 : ℕ)))
    exact (Rare.fin_boundary h).mono fun x hx => by omega

theorem rare_outside [Fintype D] [Fintype C] {A : ℕ}
    (h : A * card D * card C * 2 * b.size ≤ U) :
    Rare A (fun a : Payload D C U => ¬b.Inside a) := by
  simp only [Inside, not_forall]
  refine Rare.exists fun i => Rare.exists fun c => ?_
  exact (((b.rare_boundary h).eval (Z := fun _ : C => ZMod U) (y := c)).eval
    (Z := fun _ : D => C → ZMod U) (y := i)).equiv Matrix.of.symm

end Margin

/-- The overhead, expressed as a ratio to the good set. -/
theorem card_overhead {P : Type} [Finite P] (good : P → Prop) {A : ℕ} {ε : ℝ}
    (h : Rare (A + 1) (fun x => ¬good x)) (he : 0 ≤ ε) (ha : 1 ≤ A * ε) :
    (Nat.card P : ℝ) ≤ Nat.card (Subtype good) * (1 + ε) := by
  classical
  let g := Nat.card (Subtype good)
  let b := Nat.card {x // ¬good x}
  have heq : Nat.card P = g + b :=
    (Nat.card_congr (Equiv.sumCompl good).symm).trans Nat.card_sum
  have h' : A * b ≤ g := by
    change (A + 1) * b ≤ Nat.card P at h
    rwa [add_one_mul, heq, add_le_add_iff_right] at h
  rw [heq, Nat.cast_add, mul_add, mul_one]
  have : (b : ℝ) ≤ g * ε :=
    calc
      _ ≤ (b : ℝ) * (A * ε) := le_mul_of_one_le_right (by positivity) ha
      _ = ((A : ℝ) * b) * ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h') he
  exact add_le_add le_rfl this

/-! ## Tiles -/

variable {V H : ℕ} [NeZero U] [NeZero V]

open Seed (Cells)

theorem roomFactor_mul : 1 ≤ roomFactor L * lam L ^ 50 := by
  simp [roomFactor, lam, inv_pow]

open Position

namespace Atlas

variable {g : d → ℕ}
variable (T : Atlas (tier g) (Cells L) U V H) (b : Margin U)

theorem tiles_good {w : ℕ} (h : Fits L d b V H w) :
    (T.tiles b).Good L where
  payload := by
    change card (Payload (d ⊕ d) (Cells L) U) ≤ _
    rw [card_payload, Fintype.card_fin]
    exact h.payload
  coarse := T.coarse_le.trans (by rw [Fintype.card_fin]; exact h.coarse)
  full := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact card_overhead b.Inside (b.rare_outside (by rw [Fintype.card_fin]; exact h.room))
      (by unfold lam; positivity) roomFactor_mul

theorem score_move {x : Phase d (Cells L)} (hx : ∀ i c, (x i c).natAbs ≤ b.size) :
    ∃ c : ℂ, ∀ a : (T.tiles b).Start,
      (T.tiles b).score (b.move x a) = (T.tiles b).score ((T.tiles b).start a) + c := by
  refine ⟨- marker _ _ x, fun a => ?_⟩
  change marker _ _ (payloadVal (b.move x a)) = marker _ _ (payloadVal a.val) + _
  rw [← b.val_move hx a, map_add]
  abel

theorem locate_move {x : Phase d (Cells L)} (hx : ∀ i c, (x i c).natAbs ≤ b.size)
    (a : (T.tiles b).Start) (c : (T.tiles b).D) :
    T.locate b ((T.tiles b).start a, c) =
      reduce V (shift x) * T.locate b (b.move x a, c) :=
  (T.move_pack c (b.val_move hx a)).symm

theorem swap_useSlot {p : Pace L} (x : (T.tiles b).Slot p) :
    swap T (T.useSlot b p x) = T.useSlot b p ((T.tiles b).swap p x) :=
  swap_pack T _ _ _ _

theorem slot_dense (p : Pace L) : card (Ambient p d U V) ≤ 2 * card ((T.tiles b).Slot p) := by
  simp only [Ambient, Sheet, Tiles.Slot, Tiles.Track, Tiles.Head, Fintype.card_prod]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ T.dense)).trans_eq ?_
  change 2 * (card (T.tiles b).D * card (T.tiles b).P) * card (T.tiles b).P * _ = _
  ring

end Atlas

/-! ## The exchange at a stage -/

namespace Stage

variable {K : Type} [Field K] [NumberField K] {A : Arm K d}
variable (S : Stage A L U V H) (b : Margin U)
variable {n τ : Type} [Fintype n] (s : ℕ) (j : n ↪ Lane L)
variable (views : Emb → τ → Prop) (hi : Matrix n n ℂ) (lo : τ → Matrix n n ℂ)

variable {S b s j views hi lo} {p : Pace L}

theorem exchange_exists
    (hj : S.Jumps b s j views hi lo)
    (hf : Fits L d b V H (length A S.v))
    (ha : Allowance p (length A S.v))
    (hb : S.Bounded p)
    (hsmall : S.SmallBound p)
    (hr : ∀ cmd ∈ Cmd.program A S.v, Cmd.Ready S.i p H cmd) :
    ∃ E : Exchange (S.T.tiles b) p d j s hi, E.Low views lo := by
  refine Frames.win (works_swap hf.min hf.max hsmall hr) ha hj.good
    (S.T.useSlot b p) (S.T.swap_useSlot b) (S.T.slot_dense b p)
    (fun _ => S.nice_inclusion_pack _ _ hf.horizon) ?_
    (fun σ x => S.gauge σ (S.T.locate b x)) (fun _ _ => rfl)
    (fun _ => hb _) ?_
  · intro σ
    have hr' := S.rare_not_nice σ (M := rarity L) (by rw [Fintype.card_fin]; exact hf.rare)
    refine ((hr'.fst _).fst _).mono (fun y hy hn => hy ?_)
    exact nice_mono hf.horizon.le hn
  intro z
  obtain ⟨x, hx, he⟩ := hj.high z
  let phase : Phase d (Cells L) := fromRows x 0
  have hp : ∀ i c, (phase i c).natAbs ≤ b.size := by
    rintro (i | i) c
    · exact hx i c
    · simp [phase]
  refine ⟨b.move phase, S.T.score_move b hp, ?_, ?_⟩
  · intro a c
    rw [Displaces, ← he]
    exact shift_high _ (S.T.locate_move b hp a c)
      (S.nice_inclusion_pack _ _ S.T.two_le)
      (fun i r => (hx i r).trans (by have := b.room; omega))
  · intro σ v hv a c
    obtain ⟨y, hy, he'⟩ := S.shift_low σ (aMask p d) (z := x)
      (S.T.locate_move b hp a c)
    obtain ⟨z', hz'⟩ := hj.low σ v hv y hy
    exact ⟨z', by rw [Displaces, ← hz']; exact he'⟩

end Stage

/-! ## Allowances and schedule -/

open Filter Topology

private theorem eventually_expense (L : ℕ) :
    ∀ᶠ p in fast L, expense p ≤ 2 * Loop.cost p := by
  filter_upwards [(light_little L).bound (div_pos (pow_pos (lam_pos L) 7)
    (by norm_num : (0:ℝ) < 3))] with p h
  rw [Real.norm_of_nonneg p.light_pos.le, Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  unfold expense Loop.cost
  linarith [p.light_ge_one]

theorem eventually_allowance (w : ℕ) :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, Allowance p w := by
  have h₁ : ∀ᶠ L in atTop, w * 2 * lam L ≤ 1 := by
    have : Tendsto (fun L => w * 2 * lam L) atTop (𝓝 0) := by
      simpa using (tendsto_lam.const_mul ((w : ℝ) * 2))
    exact this.eventually_le_const zero_lt_one
  have h₂ : ∀ᶠ L in atTop, (m L : ℝ) ^ 30 + 1 ≤ (lam L)⁻¹ ^ 3 := by
    have : Tendsto (fun L => lam L * (m L : ℝ) ^ 30 + lam L) atTop (𝓝 0) := by
      simpa using (lam_small 30).add tendsto_lam
    filter_upwards [this.eventually_le_const zero_lt_one] with L h
    have hi : 1 ≤ (lam L)⁻¹ := (one_le_inv₀ (lam_pos L)).mpr (lam_le_one L)
    refine le_trans ?_ (le_self_pow₀ hi (by decide))
    rwa [← one_div, le_div_iff₀' (lam_pos L), mul_add, mul_one]
  filter_upwards [h₁, h₂, tendsto_R.eventually_ge_atTop (w + 1)] with L hw hl hR
  filter_upwards [eventually_expense L, (tendsto_M L).eventually_ge_atTop w] with p he hm
  have hp := (lam_pos L).le
  have bound (x : ℝ) (hx : 0 ≤ x) :
      w * (2 * (lam L ^ 7 * x)) ≤ lam L ^ 6 * x := by
    rw [show w * (2 * (lam L ^ 7 * x)) = (w * 2 * lam L) * (lam L ^ 6 * x) from by ring]
    exact mul_le_of_le_one_left (by positivity) hw
  have hc : w * expense p ≤ gateBudget p :=
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans (bound _ (by positivity))
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · have hcn : w * expense p ≤ p.N := hc.trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
      (pow_le_one₀ hp (lam_le_one L)))
    rw [gateError, Real.exp_le_exp, precision]
    linarith only [hcn, mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg p.N)]
  · rw [faultPrecision]; linarith [show (w : ℝ) ≤ M p from by exact_mod_cast hm]
  · intro i
    apply Nat.le_floor
    rw [addition, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Nat.cast_mul, Nat.cast_add,
      ← two_mul, Loop.allowance]
    calc
      _ ≤ w * (2 * (lam L ^ 7 * (p.D i : ℝ))) := by
        gcongr; exact Nat.floor_le (by positivity)
      _ ≤ _ := (bound _ (by positivity)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp (lam_le_one L) (by decide))
          (by positivity))
  · rw [mul_right_comm, ← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub]
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith [show (w : ℝ) + 1 ≤ R L from by exact_mod_cast hR]

private theorem rarity_bound (L : ℕ) :
    rarity L ≤ (2 ^ R L) ^ 400 := by
  rw [rarity, Nat.ceil_le, ← pow_mul, show R L * 400 = 2 * (200 * R L) by ring, pow_mul]
  push_cast
  rw [show 200 * (R L : ℝ) = ((200 * R L : ℕ) : ℝ) * 1 by simp, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_three.le.trans (by norm_num)) _

/-- We may absorb `roomFactor`, one cell count, and constants into `2 ^ R L`. -/
private theorem eventually_room (c : ℕ) :
    ∀ᶠ L in atTop, (roomFactor L + 1) * m L * c ≤ 2 ^ R L := by
  filter_upwards [eventually_ge_atTop 100, tendsto_m.eventually_ge_atTop c]
    with L hL hc
  have hj : 1 ≤ roomFactor L := Nat.succ_le_of_lt (by unfold roomFactor; positivity)
  calc
    _ ≤ roomFactor L * 2 * m L * m L := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hc
    _ ≤ _ := by
      rw [roomFactor, m, ← pow_mul, ← pow_succ, ← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have h : 0 < L := by omega
      refine le_trans ?_ (show L ^ 3 ≤ R L from Nat.pow_le_pow_right h (by decide))
      have : L ≤ L ^ 2 := Nat.le_self_pow (by decide) _
      rw [pow_succ _ 2]
      exact le_trans (by omega) (Nat.mul_le_mul_left _ hL)

private theorem eventually_K_bound :
    ∀ᶠ L in atTop, K L (depth L) ≤ 2 ^ m L := by
  filter_upwards [Kbits_upper, eventually_ge_atTop 4] with L hk hL
  rw [K_eq]
  apply Nat.pow_le_pow_right (by decide)
  have h : 0 < L := by omega
  apply Nat.le_of_mul_le_mul_right _ (r_pos h)
  calc
    _ ≤ 4 * m L * L ^ 2 := hk _ le_rfl
    _ = m L * (4 * L ^ 2) := by ring
    _ ≤ m L * (L ^ 3 * L ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hL.trans (Nat.le_self_pow (by decide) _)))
    _ = m L * Pace.r L := by rw [← pow_add]; rfl

private theorem eventually_space (a k : ℕ) :
    ∀ᶠ L in atTop,
      (2 ^ m L) ^ (k * m L) ≤ 2 ^ Pace.H L ∧
      (2 ^ m L) ^ (k * k) * ((2 ^ R L) ^ a) ^ (k * m L) ≤ 2 ^ (m L * L ^ 40) := by
  filter_upwards [eventually_ge_atTop (k * k + a * k), eventually_ge_atTop k,
    eventually_gt_atTop 0] with L hL hk h
  constructor
  · rw [← pow_mul, mul_comm k, ← mul_assoc, ← sq]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (hk.trans (Nat.le_self_pow (by decide) _)))
  · rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ ≤ m L * ((k * k + a * k) * R L) := by
        rw [add_mul, mul_add]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (R_pos h)))
          (by apply le_of_eq; ring)
      _ ≤ m L * (L * L ^ 20) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hL)
      _ ≤ _ := by rw [← pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (by decide))

set_option exponentiation.threshold 512 in
/-- Choose side lengths, margins, planning horizon, and a tiling.
`c` handles constant factors in both jump directions; `duty` is the
loop availability exponent; `w` the protocol length. -/
theorem eventually_fits (g : d → ℕ) (c duty w : ℕ) :
    ∀ᶠ L in atTop, ∀ s < depth L,
      ∃ (U V H : ℕ) (_ : NeZero U) (_ : NeZero V) (b : Margin U),
        Nonempty (Atlas (tier g) (Cells L) U V H) ∧ Fits L d b V H w ∧
        c * K L s ≤ b.size ∧ c * V ≤ K L (s + 1) ∧ 2 ^ (duty * R L) ≤ H := by
  let k := card (d ⊕ d)
  let e := duty + 402
  let a := AGL.Tiling.exponent k e
  have ht : Tendsto (fun L => (2 : ℕ) ^ R L) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ))).comp tendsto_R
  filter_upwards [eventually_ge_atTop (1 + 1 + a), eventually_room (k * 2 * c),
    ht.eventually_gt_atTop (c + c), ht.eventually_gt_atTop w,
    eventually_K_bound, eventually_space a k] with L hL hroom hc hw hK hs
  let B := 2 ^ R L
  have hm : m L ≤ B := Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _)
  have hB : 2 ≤ B := Nat.one_lt_two_pow (R_pos (by omega : 0 < L)).ne'
  let H := B ^ e
  intro s hstage
  let U := B * K L s
  let V := U * B ^ a
  have hp : 0 < B := by omega
  have hBU : B ≤ U := Nat.le_mul_of_pos_right _ (K_pos ..)
  have hUV : U ≤ V := Nat.le_mul_of_pos_right _ (pow_pos hp _)
  have hU : 0 < U := hp.trans_le hBU
  have : NeZero U := ⟨hU.ne'⟩
  have : NeZero V := ⟨(hU.trans_le hUV).ne'⟩
  have hV : B * V ≤ K L (s + 1) := by
    rw [K_succ, mul_comm L, pow_mul]
    calc
      _ = K L s * B ^ (1 + 1 + a) := by dsimp [V, U] <;> ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hL)
  have hmax : V ≤ K L (depth L) :=
    (Nat.le_mul_of_pos_left V hp).trans (hV.trans (K_mono L hstage))
  let b : Margin U := ⟨c * K L s, by
    rw [← add_mul]; exact Nat.mul_lt_mul_of_pos_right hc (K_pos ..)⟩
  have hsize : 2 * card (Cells L) ≤ H := by
    rw [Fintype.card_fin]
    refine (Nat.mul_le_mul hB hm).trans ?_
    rw [← sq]
    exact Nat.pow_le_pow_right hp (by omega)
  have hduty : 2 ^ (duty * R L) ≤ H := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_right hp (by omega)
  refine ⟨U, V, H, inferInstance, inferInstance, b,
    Atlas.exists_atlas _ _ hB hsize (dvd_refl V), ?_, le_rfl,
    le_trans (Nat.mul_le_mul_right V (show c ≤ B by omega)) hV, hduty⟩
  refine {
    min := hB.trans (hBU.trans hUV)
    max := hmax
    horizon := hw.trans_le (Nat.le_self_pow (by omega) _)
    rare := ?_
    room := ?_
    payload := (Nat.pow_le_pow_left (hUV.trans (hmax.trans hK)) _).trans hs.1
    coarse := ?_ }
  · refine (Nat.mul_le_mul (rarity_bound L) hm).trans ?_
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hp (by omega)
  · refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ hroom)
    dsimp [b, k] <;> ring
  · rw [show V / U = B ^ a from Nat.mul_div_cancel_left _ hU]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hmax.trans hK) _)).trans hs.2

/-! ## General exchange theorem -/

variable {F n τ : Type} [Field F] [NumberField F] [Fintype n]
variable {i : RootI F} {A : Arm F d}
variable {views : Emb → τ → Prop} {hi : Matrix n n ℂ} {lo : τ → Matrix n n ℂ}

/-- The exchange conclusion, given suitable covectors (`outer`) satisfying
the jump rule. The hypothesis asks only for some constant relating sizes of
phase displacements and jump lengths:

* At high, integral jumps have integral phase realizations at most a constant
  times as large.
* At low, integral phase displacements have integral jump realizations at
  most a constant times as large.

Indeed it suffices to check this on the indicated boxes (with those relations
between box scales). -/
theorem admitsSwap_of_jump (hl : A.Lifted Loop.GatePrimitives i)
    (v : InfinitePlace F) (c : ℕ)
    (hj : ∀ {L s U V H : ℕ} [NeZero V] (b : Margin U)
        (T : Atlas (tier A.grade) (Cells L) U V H),
      c * K L s ≤ b.size → c * V ≤ K L (s + 1) →
      ∀ j : n ↪ Lane L, ∃ outer,
        Stage.Jumps (A := A) ⟨i, v, T, outer⟩ b s j views hi lo) :
    AdmitsSwap d views hi lo := by
  obtain ⟨duty, hduty⟩ := Cmd.eventually_list_ready hl (Cmd.program A v)
  filter_upwards [eventually_fits A.grade c duty (length A v), eventually_allowance (length A v),
    hduty] with L hfit ha hr
  intro s hs
  obtain ⟨U, V, H, _, _, b, ⟨T⟩, hf, hhi, hlo, hH⟩ := hfit s hs
  refine ⟨T.tiles b, T.tiles_good b hf, eventually_all.mpr fun j => ?_⟩
  obtain ⟨outer, hjump⟩ := hj b T hhi hlo j
  let S : Stage A L U V H := ⟨i, v, T, outer⟩
  filter_upwards [ha, hr, S.eventually_bounded, S.eventually_smallBound]
    with p ha hr hb hsmall
  exact Stage.exchange_exists (S := S) hjump hf ha hb hsmall (hr H hH)

end OAI.NumberTheory.Transcendence.CurvePeriods.Swap
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_CurvePeriods_Swap_Jump
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCountablePlace _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatEmbedded _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Arm.instNumberFieldSubtypeComplexMemIntermediateFieldRatKTransition _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instNonempty _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Center.instPreorder _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inl _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.pack_inr _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.compound_one _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.mat_compound _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Comparison.mat_reindex _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false


noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
namespace Swap

open Matrix NumberField Pace Arith Bridge

local notation "𝕚" => Int.castRingHom ℂ
local notation "𝕢" => algebraMap ℚ ℂ

/-! ## Two integral matrix facts -/

section

variable {a b τ : Type} [Fintype a] [Fintype b] [Fintype τ]

/-- Clear denominator. -/
lemma int_mat (M : Matrix a b ℚ) :
    ∃ c : ℕ, 0 < c ∧ ∃ B : Matrix a b ℤ, B.map 𝕚 = (c : ℂ) • M.map 𝕢 := by
  refine ⟨M.den, Nat.pos_of_ne_zero M.den_ne_zero, M.num, ?_⟩
  ext i j
  change (M.num i j : ℂ) = M.den * (M i j : ℂ)
  rw [mul_comm]
  exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr M.den_ne_zero)).mp (M.num_div_den i j)

/-- Simultaneous clearing. -/
lemma int_mats (M : τ → Matrix a b ℚ) :
    ∃ c : ℕ, 0 < c ∧ ∃ B : τ → Matrix a b ℤ,
      ∀ t, (B t).map 𝕚 = (c : ℂ) • (M t).map 𝕢 := by
  obtain ⟨c, hc, B, hB⟩ := int_mat (Matrix.of fun i (j : b × τ) => M j.2 i j.1)
  refine ⟨c, hc, fun t => Matrix.of fun i j => B i (j,t), ?_⟩
  intro t
  ext i j
  exact congrArg (fun A => A i (j,t)) hB

omit [Fintype a] in
/-- Bound images of integral boxes by a constant factor. -/
lemma column_bound (B : Matrix a b ℤ) {c : ℕ}
    (h : ∀ i, ∑ j, (B i j).natAbs ≤ c)
    {t : Type} {V : ℕ} (y : Matrix b t ℤ) (hy : ∀ i j, (y i j).natAbs ≤ V)
    (i : a) (k : t) :
    ((B * y) i k).natAbs ≤ c * V := by
  rw [mul_apply]
  refine (Int.natAbs_sum_le ..).trans (le_trans ?_ (Nat.mul_le_mul_right _ (h i)))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun _ _ => by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (hy ..)

end

open Seed (Cells)

/-! ## Matching displacements -/

open MvPolynomial (C X)

variable {n : Type} {L s : ℕ}

lemma jumpMat_bound (z : Jump L s n) (i : n) (c : Cells L) :
    (jumpMat z i c).natAbs ≤ K L s := by
  have ⟨h₁,h₂⟩ := (z c i).property
  change (z c i).val.natAbs ≤ K L s
  omega

lemma exists_jump (B : Matrix n (Cells L) ℤ)
    (h : ∀ i c, (B i c).natAbs ≤ K L s) :
    ∃ z : Jump L s n, jumpMat z = B :=
  ⟨fun c i => ⟨B i c, by have := h i c; constructor <;> omega⟩, rfl⟩

variable [Fintype n] {d : Type}

lemma overC_outer (j : n ↪ Lane L) (P : Matrix n d ℤ) :
    (outer j P).map (overC L) = ((P.map 𝕚).map C)ᵀ * (outerVars j).map (overC L) := by
  rw [outer, Matrix.map_mul, transpose_map]
  congr 2
  ext
  simp [overC]

variable {F : Type} [Field F] [NumberField F]
variable [Fintype d] [DecidableEq d] {A : Arm F d}

/-- Suffices to match jumps matrix-wise. -/
lemma displacement_vector {U V H : ℕ} [NeZero V]
    (S : Stage A L U V H) (σ : Emb) (x : Matrix d (Cells L) ℤ)
    (j : n ↪ Lane L) (P : Matrix n d ℤ) (T : Matrix n n ℂ) (z : Jump L s n)
    (ho : S.outer = outer j P)
    (h : P.map 𝕚 * A.cmp.mat (S.place σ) * x.map 𝕚 = Tᵀ * (jumpMat z).map 𝕚) :
    S.displacement σ x = vector j T z := by
  have hη : S.η = ((P.map 𝕚).map C)ᵀ * (outerVars j).map (overC L) := by
    rw [Stage.η, ho]
    exact overC_outer j P
  funext i
  rcases i with ⟨c|k, t⟩
  · rw [vector, Stage.displacement]
    simp only [fromRows_apply_inl]
    rw [hη, ← Matrix.mul_assoc, ← transpose_mul, ← Matrix.map_mul, ← Matrix.mul_assoc,
      h, Matrix.map_mul, transpose_mul, transpose_map, transpose_transpose, Matrix.mul_assoc]
    simp [mul_apply, outerVars, overC, jumpMat]
  · rfl

/-! ## Integral jump criterion -/

variable {i : RootI F}

lemma via_integral (hl : A.Lifted Loop.GatePrimitives i)
    (v : InfinitePlace F)
    {τ : Type} [Finite τ] {views : Emb → τ → Prop}
    {hi : Matrix n n ℂ} {lo : τ → Matrix n n ℂ}
    (good : ∀ σ t, views σ t → RootI.Good σ)
    (P : Matrix n d ℤ)
    (B : Matrix d n ℤ)
    (Z : τ → Matrix n d ℤ)
    (hB : P.map 𝕚 * A.cmp.mat v * B.map 𝕚 = hiᵀ)
    (hZ : ∀ σ t, views σ t →
      P.map 𝕚 * A.cmp.mat (i.move v σ) = (lo t)ᵀ * (Z t).map 𝕚) :
    AdmitsSwap d views hi lo := by
  obtain ⟨c,hc⟩ := Finite.exists_le fun i => ∑ j, (B i j).natAbs
  obtain ⟨e,he⟩ := Finite.exists_le fun x : τ × n => ∑ j, (Z x.1 x.2 j).natAbs
  apply admitsSwap_of_jump hl v (max c e)
  intro L s U V H _ b T hu hv j
  refine ⟨outer j P, good, ?_, ?_⟩
  · intro z
    refine ⟨B * jumpMat z, ?_, displacement_vector _ _ _ _ P _ _ rfl ?_⟩
    · intro i k
      exact (column_bound B (c := max c e) (fun i => le_max_of_le_left (hc i))
        _ (jumpMat_bound z) i k).trans hu
    · rw [Stage.place_inclusion, Matrix.map_mul, ← Matrix.mul_assoc, hB]
  · intro σ t ht y hy
    obtain ⟨z,hz⟩ := exists_jump (Z t * y) (fun i k =>
      (column_bound (Z t) (c := max c e) (fun i => le_max_of_le_right (he (t,i)))
        _ hy i k).trans hv)
    refine ⟨z, displacement_vector _ _ _ _ P _ _ rfl ?_⟩
    rw [hz, Matrix.map_mul, ← Matrix.mul_assoc, ← hZ σ t ht]; rfl

/-! ## Projection gives integral jump criterion -/

variable [DecidableEq n] {cmp : Comparison F n} {S : Marks F}

lemma projected (hl : A.Lifted Loop.GatePrimitives i)
    (p : Projection A.cmp cmp) (D : KeyData i cmp S) :
    ∃ h l : ℕ, 0 < h ∧ 0 < l ∧
      AdmitsSwap d D.views (D.High h) (D.Low l) := by
  obtain ⟨a, ha, P, hP⟩ := int_mat p.mat
  obtain ⟨Q,hQ⟩ := p.exists_rightInverse
  obtain ⟨b, hb, B, hB⟩ := int_mat (Q * (D.r D.tilt)ᵀ)
  obtain ⟨l, hl₀, Z, hZ⟩ := int_mats fun t : S =>
    ((D.r t)ᵀ)⁻¹ * P.map (Int.castRingHom ℚ)
  refine ⟨a * b, l, Nat.mul_pos ha hb, hl₀,
    via_integral hl D.star (fun _ _ h => h.1) P B (fun t => Z t.2) ?_ ?_⟩
  · rw [hP, hB, Matrix.smul_mul, p.intertwine, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.mul_assoc p.mat, hQ, Matrix.one_mul,
      transpose_map, smul_smul, KeyData.High, Betti.chart, transpose_smul, transpose_mul,
      transpose_transpose, Nat.cast_mul]
  · intro σ t ht
    have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl₀.ne'
    have hm : (P.map (Int.castRingHom ℚ)).map 𝕢 = P.map 𝕚 := by
      ext
      exact map_intCast 𝕢 _
    have hu : IsUnit (D.r t.2)ᵀ := by rw [isUnit_transpose]; exact D.unit t.2
    rw [← ht.2, KeyData.Low, Betti.chart, transpose_smul, transpose_mul, transpose_transpose,
      Matrix.smul_mul, hZ, Matrix.mul_smul, inv_smul_smul₀ hl', Matrix.mul_assoc,
      ← transpose_map, ← Matrix.map_mul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hu), Matrix.one_mul,
      hm, hP, Matrix.smul_mul, p.intertwine, Matrix.mul_smul]

end Swap

theorem GateKeyFromArm.assemblyStep (bridge : Bridge.KeyFromSwap) :
    GateKeyFromArm := by
  intro F _ _ i d _ _ A hl n _ _ cmp p S D
  obtain ⟨h,l,hh,hl,swap⟩ := Swap.projected hl p D
  exact bridge D hh hl swap

end OAI.NumberTheory.Transcendence.CurvePeriods
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Drive_Operations
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Loop.step_high _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.lin_frame _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.lin_yStep _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.baseChange_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.reindex_galC _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_P _root_.OAI.NumberTheory.Transcendence.Drive.Vertex.sys_T _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vertex operations: scalar base change and finite sums

Ready closure API. `Closure` is an assembly point, so that other modules can
use Gate constructors without waiting for the construction proof.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive

open Matrix Groups

variable {Q : Prop} {K L : IntermediateField ℚ ℂ} {ι J : Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]
variable {δ : ι → Type} [∀ i, DecidableEq (δ i)] [∀ i, Fintype (δ i)]

namespace Vertex

section
variable (V : Vertex K ι) (W : Vertex K J)

@[simp] lemma sum_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    (V.sum W).galMod n σ = glSum (V.galMod n σ, W.galMod n σ) :=
  map_glSum _ _ _

end

end Vertex

end OAI.NumberTheory.Transcendence.Drive
end
end
end

section
-- module Solutions.OAIQ847CP.Transcendence_Drive_RSys
attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeMemSubmonoidPrincipal _root_.OAI.NumberTheory.Transcendence.Curves.Series.instGroupSubtypeTWordsMemSubmonoidMagnusImage _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.Route.low_one _root_.OAI.NumberTheory.Transcendence.Arc.emb_apply _root_.OAI.NumberTheory.Transcendence.Arc.emb_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.Arc.emb_one _root_.OAI.NumberTheory.Transcendence.Arc.galOfEmbedding_emb _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_QI _root_.OAI.NumberTheory.Transcendence.Arith.RootI.coe_embedQ _root_.OAI.NumberTheory.Transcendence.Arith.RootI.embedQ_val _root_.OAI.NumberTheory.Transcendence.Arith.RootI.good_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.move_algebraMap _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Loop.step_high _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.lin_frame _root_.OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Position.lin_yStep _root_.OAI.NumberTheory.Transcendence.Curves.PathBasis.galMatrix_one _root_.OAI.NumberTheory.Transcendence.Curves.galRes_liftGQ _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.coe_galOfEmbedding _root_.OAI.NumberTheory.Transcendence.coe_qbarEmbeddingEquiv _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_algebraMap _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_apply _root_.OAI.NumberTheory.Transcendence.galOfEmbedding_symm_one _root_.OAI.NumberTheory.Transcendence.qbarEmbeddingEquiv_symm_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison systems from vertices

`Vertex.sys` retains the comparison and uses the family of local Galois
actions at primes in a specified set. Uses the chosen p-adic embeddings
into the complex numbers throughout.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive.Vertex
open Groups Matrix Arith.Local

variable {K L : IntermediateField ℚ ℂ} {ι J : Type}
variable [DecidableEq ι] [Fintype ι] [DecidableEq J] [Fintype J]

variable (V : Vertex K ι)

@[simp]
lemma sum_galC (W : Vertex K J) (p : Nat.Primes) (σ : GK K) :
    (V.sum W).galC p σ = glSum (V.galC p σ, W.galC p σ) :=
  map_glSum _ _ _

end OAI.NumberTheory.Transcendence.Drive.Vertex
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

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.SwapToBridge.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.SwapToBridge :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.SwapToBridge.assemblyStep

theorem OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromSwap.assembled :
    OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromSwap :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromSwap.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromBridge.assembled_q847)
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.SwapToBridge.assembled)

theorem OAI.NumberTheory.Transcendence.CurvePeriods.GateKeyFromArm.assembled_q847_oai :
    OAI.NumberTheory.Transcendence.CurvePeriods.GateKeyFromArm :=
  @OAI.NumberTheory.Transcendence.CurvePeriods.GateKeyFromArm.assemblyStep
    (@OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.KeyFromSwap.assembled)
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.GateKeyFromArm.assembled_q847_oai := @OAI.NumberTheory.Transcendence.CurvePeriods.GateKeyFromArm.assembled_q847_oai
