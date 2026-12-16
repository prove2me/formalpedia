-- Prove2me | solution 1 for OAI.NumberTheory.Vojta.height_bound_on_open
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T00:20:40.919312+00:00
-- url     : https://prove2.me/submissions/674e50fe-056b-47da-a360-cbe349e25111

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Epi
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.GroupRingAction
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Sites.Representability
import Mathlib.AlgebraicGeometry.SpreadingOut
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.Newton
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Congruence.Hom
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.WithBotTop
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Congruence.Defs
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Extension.Presentation.Core
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.GradedAlgebra.RingHom
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.Nilpotent
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Constructible
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Irreducible
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.QuasiSeparated
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Sheaves.Module
import Mathlib.Topology.Sheaves.Sheaf
import Mathlib.Topology.Spectral.Basic
import Mathlib.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_61.hex_1f.Def_VojtaTruncated
import Definitions.hex_e9.hex_ff.Def_OAIQ843VT036
import Theorems.hex_81.hex_fc.Thm_OAI_NumberTheory_Vojta_Comparison_slopeThreshold_eq_s843
import Theorems.hex_0e.hex_8b.Thm_OAI_NumberTheory_Vojta_Geometry_DenseOpen_denseOpen_s843
import Theorems.hex_83.hex_8c.Thm_OAI_NumberTheory_Vojta_Geometry_closedPointTruncatedBound_s843
import Theorems.hex_fd.hex_ee.Thm_OAI_NumberTheory_Vojta_Geometry_exceptionalLocusTheorem_s843
import Theorems.hex_13.hex_63.Thm_OAI_NumberTheory_Vojta_Geometry_openHeightBound_of_truncatedBound_s843

section
-- module Solutions.OAIQ843VT.ABC_Polar_LinearReduction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reduction of square-free solutions

For a fixed rational solution, clear denominators in the finitely
many polynomials `w(s)` and reduce modulo any prime not dividing
the denominator.
-/

namespace OAI.NumberTheory.ABC.Polar.Cube

open MvPolynomial

variable {I J : Type*} [Fintype I] [DecidableEq I] {A : I → J → ℤ} {D : ℕ}

-- Compare Transcendence.Groups.clear_poly_denoms_int (single polynomial case).
attribute [local instance] MvPolynomial.algebraMvPolynomial in
private lemma clear {T : Type*} [Finite T] (w : T → MvPolynomial J ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ v : T → MvPolynomial J ℤ,
      (fun s ↦ map (algebraMap ℤ ℚ) (v s)) = (fun s ↦ C (d : ℚ) * w s) := by
  obtain ⟨⟨_, d, hd, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    ((nonZeroDivisors ℤ).map (C (σ := J))) w
  refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
  have hh (s) : ∃ b, map (algebraMap ℤ ℚ) b = C (d : ℚ) * w s := by
    obtain ⟨b, hb⟩ := h s
    change algebraMap _ _ b = C d • w s at hb
    rw [Algebra.smul_def, MvPolynomial.algebraMap_def, map_C] at hb
    exact ⟨b, hb⟩
  choose v hv using hh
  exact ⟨v, funext hv⟩

open Filter

end OAI.NumberTheory.ABC.Polar.Cube
end

section
-- module Solutions.OAIQ843VT.Transcendence_Arith_AlgHeight_Operations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Heights of tuples: operations

Throughout, the ambient field here is an algebraic extension of ℚ; one can e.g.
apply these lemmas in a relative algebraic closure. Recall invariance under
embeddings (`affineHeight_map`, etc).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real Emb
variable {K ι κ : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

section Scaling

variable {x : ι → K}

lemma projectiveHeight_mul_le (hx : (Set.range x).Finite) (a : K) :
    projectiveHeight (fun i ↦ a * x i) ≤ projectiveHeight x := by
  by_cases h : (fun i ↦ a * x i) = 0
  · rw [h, projectiveHeight_zero]
    exact projectiveHeight_nonneg x
  have hb := projectiveHeight_le (finiteRange_map hx (a * ·)) h
    ((light_log a).add (light_logs hx))
    (fun v i ↦ v.abv_mul_le (le_exp_log _) (v.abv_le_exp_logs hx i))
  rwa [mean_add, product_formula, zero_add, mean_logs hx] at hb

lemma projectiveHeight_mul (hx : (Set.range x).Finite) {a : K} (ha : a ≠ 0) :
    projectiveHeight (fun i ↦ a * x i) = projectiveHeight x := by
  refine le_antisymm (projectiveHeight_mul_le hx a) ?_
  simpa only [inv_mul_cancel_left₀ ha] using projectiveHeight_mul_le
    (finiteRange_map hx (a * ·)) a⁻¹

end Scaling

/-! ## Arithmetic -/

/-! ## Lower bounds -/

/-! ## Bounds via integrality -/

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_CurvePeriods_Approx_Form
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Approximation for a form

We pass to germs along an ultrafilter. A too-good approximation
implies, by applying the subspace property degree by degree, an
impossible scaling inequality on the dimensions of graded pieces
of an auxiliary algebra.
-/

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Form

open Filter Module

section Growth

open MvPolynomial

variable {k A ι : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] [Finite ι]

lemma finrank_box (d n : ℕ) :
    finrank k (restrictTotalDegree (Fin d) k n) ≤ (n+1)^d := by
  refine (Submodule.finrank_mono (restrictTotalDegree_le_restrictDegree _ _ n)).trans ?_
  unfold restrictDegree
  rw [finrank_eq_nat_card_basis (basisRestrictSupport _ _)]
  rw [← show Nat.card (Fin d → Fin (n+1)) = (n+1)^d by simp [Nat.card_eq_fintype_card]]
  exact Nat.card_le_card_of_injective (fun x i ↦ ⟨x.val i, Nat.lt_succ_of_le (x.property i)⟩)
    fun _ _ h ↦ Subtype.ext (Finsupp.ext fun i ↦ congrArg Fin.val (congrFun h i))

lemma growth (g : ι → A) {D : ℕ} (hdim : ringKrullDim A ≤ D) :
    ∃ C : ℕ, ∀ n : ℕ, ∃ U : Submodule k A, Module.Finite k U ∧
      finrank k U ≤ C * (n+1)^D ∧
      ∀ t ≤ n, ∀ w : Fin t → ι, (∏ i, g (w i)) ∈ U := by
  obtain ⟨d,f,hf,hm⟩ := exists_finite_inj_algHom_of_fg k A
  obtain ⟨p,hp⟩ := Ideal.exists_maximal A
  let R := MvPolynomial (Fin d) k
  let : Algebra R A := f.toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun _ ↦ (f.commutes _).symm
  have : Module.Finite R A := hm
  rw [(AffineDimension.dimension_of_normalization p d f hf
    (Algebra.IsIntegral.isIntegral (R := R))).2] at hdim
  have hd : d ≤ D := by exact_mod_cast hdim
  obtain ⟨r,v,hv⟩ := Module.Finite.exists_fin (R := R) (M := A)
  have gen (x : A) : ∃ c : Fin r → R, ∑ i, c i • v i = x :=
    (Submodule.mem_span_range_iff_exists_fun R).mp (hv.symm ▸ Submodule.mem_top)
  obtain ⟨c,hc⟩ := gen 1
  choose a ha using fun i j ↦ gen (g i * v j)
  obtain ⟨b,hb⟩ := ((Set.finite_range fun i ↦ totalDegree (c i)).union
    (Set.finite_range fun t : ι × Fin r × Fin r ↦ totalDegree (a t.1 t.2.1 t.2.2))).bddAbove
  have repr (t) (w : Fin t → ι) : ∃ e : Fin r → R,
      ∑ i, e i • v i = ∏ i, g (w i) ∧ ∀ i, totalDegree (e i) ≤ b*(t+1) := by
    induction t with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.reduceAdd, mul_one]
      exact ⟨c,hc,fun i ↦ hb (Or.inl ⟨i,rfl⟩)⟩
    | succ t ih =>
      obtain ⟨e,he,hle⟩ := ih (fun i ↦ w i.succ)
      refine ⟨fun i ↦ ∑ j, e j * a (w 0) j i, ?_, fun i ↦ totalDegree_finsetSum_le fun j _ ↦ ?_⟩
      · rw [Fin.prod_univ_succ, ← he]
        dsimp only
        simp_rw [Finset.sum_smul (R := R), mul_smul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.smul_sum, ha, ← mul_smul_comm, ← Finset.mul_sum]
      · rw [Nat.mul_add, mul_one]
        exact totalDegree_mul _ _ |>.trans <| add_le_add (hle _)
          (hb (Or.inr ⟨⟨w 0,j,i⟩,rfl⟩))
  refine ⟨r * (b+1)^d, fun n ↦ ?_⟩
  let U := restrictTotalDegree (Fin d) k (b*(n+1))
  let L : (Fin r → U) →ₗ[k] A := {
    toFun x := ∑ i, ((x i).val : R) • v i
    map_add' x y := by simp [add_smul, Finset.sum_add_distrib, R]
    map_smul' z x := by simp [smul_assoc, Finset.smul_sum, R]
  }
  refine ⟨L.range, inferInstance, L.finrank_range_le.trans ?_, fun t ht w ↦ ?_⟩
  · rw [finrank_pi_fintype, mul_assoc]
    simpa using Nat.mul_le_mul_left r (show finrank k U ≤ (b+1)^d * (n+1)^D from
      (finrank_box _ _).trans (calc
        _ ≤ ((b+1)*(n+1))^d := Nat.pow_le_pow_left (by rw [add_mul]; omega) _
        _ ≤ _ := by rw [mul_pow]; gcongr <;> omega))
  · obtain ⟨e,he,h⟩ := repr t w
    exact ⟨fun i ↦ ⟨e i,(mem_restrictTotalDegree _ _ _).mpr ((h i).trans (by gcongr))⟩,he⟩

end Growth

end OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Form
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_Chart
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsQuasiProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Canonical affine charts on projective space

* `PSpace.chart`: standard affine open
* `PSpace.ratio i j`: the section `xⱼ/xᵢ` on the i-th standard open
* the sections generate freely as a ℤ-algebra (omitting j = i)
* cocycle identities
* `PSpace.exists_hom_chart`, `PSpace.hom_ext_chart`: universal property of the chart
* `PSpace.relChart`, `PSpace.relRatio`: charts and ratios on the relative
  projective space `S × PSpace ι`.
* `PSpace.relChartIso`: identification with affine space
-/

section

open CategoryTheory
noncomputable section

namespace AlgebraicGeometry.PSpace

open MvPolynomial Limits

variable {T S : Scheme.{0}} {ι : Type} (i : ι)
local notation "Idx" => { j : ι // j ≠ i }

section Relative
variable (S)

variable {S}

variable (S)

local notation "U" => relChart S i

theorem ofAffine_ratio (j : Idx) :
    (ofAffine S i).appLE _ ⊤ (preimage_ofAffine S i).ge (relRatio S i j) =
      AffineSpace.coord S j := by
  unfold ofAffine
  rw [← Scheme.Hom.appLE_appTop _ _ _ (U).ι_preimage_self.ge, CommRingCat.comp_apply,
      ← (U).topIso_inv_eq_appLE, ← relChartIso_hom_coord, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
  rfl

end Relative

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_ProjectiveLine_Line
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsQuasiProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.chartPoly_X _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.comp_an _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.id_an _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.affineMap_hom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Projective line and coordinates

`ProjectiveLine S` is the relative projective line, an abbreviation for
`S ⨯ PSpace (Fin 2)`. This file provides an API including
* `π`, projection, and `map`, base change
* `chart S i`, the open of nonvanishing i-th coordinate (i = 0, 1)
* `ofAffine S i`, open immersion of affine line onto the i-th chart
* `ofPoly R i`, similarly with Spec polynomial ring as source
* `mk`, `Lands.coord`: morphisms landing in a chart ↔ global sections
* `zero`, `infty`, closed immersions complementary to chart one, zero resp.

Signs/order: chart 0 contains zero, coordinate x₁/x₀.
-/

section
noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace ProjectiveLine

variable {S T X Y : Scheme.{0}}

lemma hom_ext {f g : X ⟶ ProjectiveLine S}
    (h : f ≫ π S = g ≫ π S)
    (h' : f ≫ prod.snd = g ≫ prod.snd) : f = g :=
  prod.hom_ext h h'

/-! ## Charts -/

variable {i j : Fin 2}

/-! ## Coordinates -/

lemma rev_ne (i : Fin 2) : i.rev ≠ i := by revert i; decide

lemma eq_rev_of_ne (h : i ≠ j) : j = i.rev := by revert i j; decide

lemma coord_congr {f g : X ⟶ ProjectiveLine S} (e : f = g)
    (hf : Lands f i) (hg : Lands g i) : hf.coord = hg.coord := by
  subst e
  rfl

lemma coord_comp {f : X ⟶ ProjectiveLine S} (h : Lands f i) (g : Y ⟶ X) :
    (h.comp g).coord = g.appTop h.coord :=
  (Scheme.Hom.appLE_appTop_apply ..).symm

lemma Lands.ext {f g : X ⟶ ProjectiveLine S} (hf : Lands f i) (hg : Lands g i)
    (h : f ≫ π S = g ≫ π S)
    (c : hf.coord = hg.coord) : f = g := by
  refine PSpace.hom_ext_relChart i hf hg h fun j hj => ?_
  rw [eq_rev_of_ne (Ne.symm hj)]
  exact c

/-! ## The affine line as a chart -/

lemma coord_ofAffine (S : Scheme.{0}) (i : Fin 2) :
    (lands_ofAffine S i).coord = AffineSpace.coord S () := by
  have h : (lands_PSpace S i).coord =
      AffineSpace.coord S (⟨i.rev, rev_ne i⟩ : {j // j ≠ i}) :=
    PSpace.ofAffine_ratio S i ⟨i.rev, rev_ne i⟩
  unfold ofAffine
  rw [coord_comp (lands_PSpace S i), h, AffineSpace.reindex_appTop_coord]

/-! ## Constructor -/

lemma coord_mk (i : Fin 2) (f : X ⟶ S) (x : Γ(X, ⊤)) :
    (lands_mk i f x).coord = x := by
  unfold mk
  rw [coord_comp (lands_ofAffine ..), coord_ofAffine, AffineSpace.homOfVector_appTop_coord]

lemma Lands.mk_coord {f : X ⟶ ProjectiveLine S} (h : Lands f i) :
    mk i (f ≫ π S) h.coord = f :=
  (lands_mk ..).ext h (mk_π ..) (coord_mk ..)

@[reassoc] lemma comp_mk (i : Fin 2) (g : Y ⟶ X) (f : X ⟶ S) (x : Γ(X, ⊤)) :
    g ≫ mk i f x = mk i (g ≫ f) (g.appTop x) := by
  refine ((lands_mk ..).comp g).ext (lands_mk ..) ?_ ?_
  · rw [Category.assoc, mk_π, mk_π]
  · rw [coord_comp (lands_mk ..), coord_mk, coord_mk]

lemma mk_inj (i : Fin 2) (f g : X ⟶ S) (x y : Γ(X, ⊤)) :
    mk i f x = mk i g y ↔ f = g ∧ x = y := by
  constructor
  · intro h
    refine ⟨(mk_π i f x).symm.trans ?_, ?_⟩
    · rw [h, mk_π]
    · simpa only [coord_mk] using coord_congr h (lands_mk ..) (lands_mk ..)
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ## Points -/

variable {A B : Type} [CommRing A] [CommRing B]

@[simp] lemma mkPt_map (i : Fin 2) (s : S.pt A) (x : A) (f : A →+* B) :
    (mkPt i s x).map f = mkPt i (s.map f) (f x) := by
  apply Scheme.pt.ext
  rw [Scheme.pt.hom_map, hom_mkPt, comp_mk, Sp.appTop_map_global, hom_mkPt, Scheme.pt.hom_map]

@[simp] lemma mkPt_inj (i : Fin 2) (s t : S.pt A) (x y : A) :
    mkPt i s x = mkPt i t y ↔ s = t ∧ x = y := by
  rw [Scheme.pt.ext_iff, hom_mkPt, hom_mkPt, mk_inj, ← Scheme.pt.ext_iff,
    Sp.global.injective.eq_iff]

/-! ## Zero and infinity -/

end ProjectiveLine

/-! ## Spec of a polynomial ring -/

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_BaseChange
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsProjective.comp _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.PSpace.instIsOpenImmersionOfAffine _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instContainsIdentitiesSchemeIsProjective _root_.AlgebraicGeometry.instIsMultiplicativeSchemeIsProjective _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsProjectiveOfIsIsoScheme _root_.AlgebraicGeometry.instIsQuasiProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Base-changing projective and quasi-projective morphisms -/

section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {X Y S X' S' : Scheme.{0}}

section BaseChange

variable {f : X ⟶ S} {f' : X' ⟶ S'} {a : X' ⟶ X} {b : S' ⟶ S}

lemma isPullback_prodLift_of_isPullback (sq : IsPullback a f' f b) (g : X ⟶ Y) :
    IsPullback a (prod.lift f' (a ≫ g)) (prod.lift f g) (prod.map b (𝟙 Y)) := by
  refine IsPullback.of_bot (v₂₁ := prod.fst) (v₂₂ := prod.fst) (h₃₁ := b) ?_ ?_ ?_
  · rw [prod.lift_fst, prod.lift_fst]; exact sq
  · ext <;> simp [sq.w]
  · refine IsPullback.of_right ?_ (prod.map_fst ..) (IsPullback.of_hasBinaryProduct' S Y).flip
    rw [prod.map_snd, Category.comp_id, terminal.comp_from]
    exact (IsPullback.of_hasBinaryProduct' S' Y).flip

lemma IsProjective.of_isPullback (sq : IsPullback a f' f b)
    (h : IsProjective f) : IsProjective f' where
  embedding := by
    obtain ⟨ι, _, g, hg⟩ := h.embedding
    exact ⟨ι, ‹_›, a ≫ g, MorphismProperty.of_isPullback
      (isPullback_prodLift_of_isPullback sq g) hg⟩

instance instIsStableUnderBaseChangeSchemeIsProjective : MorphismProperty.IsStableUnderBaseChange @IsProjective :=
  ⟨IsProjective.of_isPullback⟩

instance instIsProjectiveSndScheme [IsProjective f] : IsProjective (pullback.snd f b) :=
  IsProjective.of_isPullback (IsPullback.of_hasPullback f b) ‹IsProjective f›

instance instIsProjectiveFstScheme [IsProjective f] : IsProjective (pullback.fst b f) :=
  IsProjective.of_isPullback (IsPullback.of_hasPullback b f).flip ‹IsProjective f›

end BaseChange

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_Line
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSky _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearTower _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instScalarFOppositeObjPre _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.scalarTot _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instIsLinearCosimp _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.scalarGod _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Line bundles on a ringed space

Concrete model: identify each stalk with the ring (discontinuous framing).
We then have a sheaf structure with the property that locally it is just a
(possibly discontinuous) unit times the ring sheaf. Raw sections of every
line bundle all have the same type. The line bundles form an actual commutative
group, while isomorphisms correspond to nowhere-vanishing sections of quotients.

For ergonomic calculations we recommend working directly with regularity
predicates `L.RegAt`, `L.RegOn`, `L.Reg` on raw sections. To construct a line bundle
from local data, use `LineBundle.Atlas`. For extensionality it suffices to exhibit a
common local frame around each point (see `LineBundle.ext_frame`).

Also defines `ModSh.twist` on modules (same stalks, twisted regularity).
-/

section

namespace OAI.NumberTheory.Transcendence
noncomputable section
open Filter Topology

variable {X : Type} [TopologicalSpace X] {R : RingSh (TopSite X)}

namespace LineBundle

variable {L M : LineBundle R} {s t : R.Raw} {u v : R.Rawˣ} {x : X} {U : Set X}

theorem reg_sum {ι : Type*} {I : Finset ι} {f : ι → R.Raw}
    (h : ∀ i ∈ I, L.Reg (f i)) : L.Reg (∑ i ∈ I, f i) :=
  fun x => regAt_sum fun i hi => h i hi x

end LineBundle

end
end OAI.NumberTheory.Transcendence
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_UnitOpen
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Nonvanishing open for raw sections

`Scheme.unitOpen` is the interior of the set where the value is a unit.
This is useful also when the raw function is not regular but is, for
instance, a regular section of a line bundle.
-/

section

namespace AlgebraicGeometry.Scheme

noncomputable section
open CategoryTheory TopologicalSpace Filter Topology

universe u
variable (X : Scheme.{u}) {Y : Scheme.{u}}

variable {X} {x : X} {s : X.Raw} {U : X.Opens}

lemma unitOpen_congr {t : X.Raw} (e : ∀ x ∈ U, s x = t x) :
    U ⊓ X.unitOpen s = U ⊓ X.unitOpen t := by
  apply le_antisymm
  · exact le_inf inf_le_left (le_unitOpen.mpr fun x hx => by
      rw [← e x hx.1]
      exact isUnit_of_mem_unitOpen hx.2)
  · exact le_inf inf_le_left (le_unitOpen.mpr fun x hx => by
      rw [e x hx.1]
      exact isUnit_of_mem_unitOpen hx.2)

variable (X)

variable {X}

lemma RegOn.unitOpen_eq (hs : X.RegOn U s) :
    U ⊓ X.unitOpen s = X.basicOpen hs.sectionOf := by
  rw [unitOpen_congr (t := X.rawOf U hs.sectionOf)
    (fun x hx => by rw [X.rawOf_apply _ hx, hs.germOs_sectionOf]),
    unitOpen_rawOf, inf_eq_right.mpr (X.basicOpen_le _)]

end

end AlgebraicGeometry.Scheme
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_LineScheme
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Line bundles on schemes

Use `L : X.Line`. All the `OAI.NumberTheory.Transcendence.LineBundle` API applies.
In particular, `L.RegAt x s`, `L.RegOn U s`, `L.Reg s` predicate
regularity of `s : X.Raw` as a section of `L`.

* `f.lineMap` is pullback, affine or otherwise; `h.pull` on proofs of regularity.
* `L.Isomorphic M` means `∃ u : X.Rawˣ, X.principalLine u * L = M`;
  multiplication by such a `u` is the isomorphism from `L` to `M`.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory AlgebraicGeometry

variable {X Y Z : Scheme.{0}}

namespace OAI.NumberTheory.Transcendence.LineBundle

section

variable {L M : X.Line} {s t : X.Raw} {u : X.Rawˣ} {x : X} {U : Set X}

theorem RegOn.scheme (h : (1 : X.Line).RegOn U s) : X.RegOn U s :=
  X.regOn_𝒪.mp h

theorem RegAt.left_mul' (hs : L.RegAt x s) (ht : X.RegAt x t) :
    L.RegAt x (t * s) :=
  hs.left_mul ht.to𝒪

theorem Reg.eq_principalLine (h : L.Reg u.val) : L = X.principalLine u :=
  h.eq_principal

end

end OAI.NumberTheory.Transcendence.LineBundle
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Deep_PBC_Chow
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.SFT.instMonoClosedImm _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A Chow lemma

An elementary Chow lemma for proper schemes (irreducible, or lifting one point)
with projectivity using only products of projective lines. Used for reductions to
two types of maps in comparison questions.
-/

noncomputable section

namespace AlgebraicGeometry

open CategoryTheory Limits

variable {S X Y D T : Scheme.{0}}

namespace BoxProjective

theorem isProjective {f : X ⟶ Y} (h : BoxProjective f) : IsProjective f := by
  induction h with
  | closed => exact .of_isClosedImmersion _
  | line => infer_instance
  | comp => infer_instance

theorem isProper {f : X ⟶ Y} (h : BoxProjective f) : IsProper f :=
  h.isProjective.isProper _

local notation "L" => PSpace (Fin 2)

/-- Combine any finite tuple of maps to P¹ into one box. -/
lemma box {J : Type} [Finite J] (v : J → (D ⟶ L)) :
    ∃ (B : Scheme.{0}) (m : D ⟶ B) (p : J → (B ⟶ L)), (∀ i, m ≫ p i = v i) ∧
      ∀ X : Scheme.{0}, BoxProjective (prod.fst : X ⨯ B ⟶ _) := by
  induction J using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨B, m, p, hp, h⟩ := ih fun i => v (e i)
    exact ⟨B, m, fun i => p (e.symm i), fun i => (hp _).trans (congrArg v (e.apply_symm_apply i)), h⟩
  | h_empty =>
    refine ⟨_, terminal.from _, PEmpty.elim, fun i => i.elim, fun X => .closed (Limits.prod.rightUnitor X).hom⟩
  | h_option ih =>
    obtain ⟨B, m, p, hp, h⟩ := ih fun i => v (.some i)
    refine ⟨_, prod.lift m (v none), fun i => i.elim prod.snd (fun j => prod.fst ≫ p j), ?_, ?_⟩
    · rintro (_|j)
      · exact prod.lift_snd ..
      · exact (prod.lift_fst_assoc ..).trans (hp j)
    · intro X
      simpa only [ProjectiveLine.π, prod.associator_inv, prod.lift_fst_assoc,
        prod.lift_fst] using
        (closed (Limits.prod.associator X B L).inv).comp ((line _).comp (h X))

section Chart

variable {J : Type}

open ProjectiveLine

lemma mark_lands (S : Scheme.{0}) (j : J) : Lands (mark S j) 0 :=
  lands_mk ..

lemma mark_ext {f g : X ⟶ 𝔸(J; S)}
    (hb : f ≫ 𝔸(J; S) ↘ S = g ≫ 𝔸(J; S) ↘ S)
    (h : ∀ j, f ≫ mark S j = g ≫ mark S j) : f = g := by
  refine AffineSpace.hom_ext hb fun j => ?_
  specialize h j
  rw [mark, comp_mk, comp_mk, mk_inj] at h
  exact h.2

lemma mark_lift (s : X ⟶ S) (p : J → (X ⟶ ProjectiveLine S))
    (hb : ∀ j, p j ≫ π S = s)
    (h : ∀ j, Lands (p j) 0) :
    ∃ m : X ⟶ 𝔸(J; S), m ≫ 𝔸(J; S) ↘ S = s ∧ ∀ j, m ≫ mark S j = p j := by
  refine ⟨AffineSpace.homOfVector s (fun j => (h j).coord), AffineSpace.homOfVector_over .., fun j => ?_⟩
  rw [mark, comp_mk, AffineSpace.homOfVector_over, AffineSpace.homOfVector_appTop_coord, ← hb j]
  exact (h j).mk_coord

lemma denseFactor (d : D ⟶ Y) [IsSchemeTheoreticallyDominant d] [QuasiCompact d]
    (g : X ⟶ Y) [Flat g] [Mono g] (l : D ⟶ X) (h : l ≫ g = d) :
    IsSchemeTheoreticallyDominant l :=
  .of_isPullback (pX := 𝟙 D) (f := d) (g := g)
    (.of_horiz_isIso_mono ⟨by rw [h, Category.id_comp]⟩)

/--
Suppose given a chart U in X/S with a closed embedding in affine space.
On Y over X, projective coordinates record this chart along the dense D.
Then Y→X is determined by these coordinates and base S whenever the
chart applies.
-/
lemma chart_ext [Finite J] (f : X ⟶ S) [IsSeparated f]
    {U : Scheme.{0}} (u : U ⟶ X) [IsOpenImmersion u]
    (e : U ⟶ 𝔸(J; S)) [IsClosedImmersion e] (ef : e ≫ 𝔸(J; S) ↘ S = u ≫ f)
    (d : D ⟶ Y) [IsSchemeTheoreticallyDominant d] [QuasiCompact d]
    (z : Y ⟶ X) (l : D ⟶ U) (hl : d ≫ z = l ≫ u)
    (p : J → (Y ⟶ ProjectiveLine S))
    (pb : ∀ j, p j ≫ π S = z ≫ f)
    (pl : ∀ j, d ≫ p j = l ≫ e ≫ mark S j)
    (a b : T ⟶ Y)
    (base : a ≫ z ≫ f = b ≫ z ≫ f)
    (eq : ∀ j, a ≫ p j = b ≫ p j)
    (c : T ⟶ U) (hc : a ≫ z = c ≫ u) :
    a ≫ z = b ≫ z := by
  -- Over U, coordinates agree
  have claim (j : J) : b ≫ p j = c ≫ e ≫ mark S j := by
    have := denseFactor d (pullback.fst z u) (pullback.lift _ _ hl) (pullback.lift_fst ..)
    have h : pullback.fst z u ≫ p j = pullback.snd z u ≫ e ≫ mark S j := by
      refine IsSchemeTheoreticallyDominant.ext (π S) ?_ (pullback.lift _ _ hl) ?_
      · rw [Category.assoc, pb, pullback.condition_assoc, Category.assoc, Category.assoc,
          mark, mk_π, ef]
      · rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, pl]
    rw [← eq]
    simpa only [pullback.lift_fst_assoc, pullback.lift_snd_assoc] using pullback.lift _ _ hc ≫= h

  -- Finite-coordinate locus, through which b factors
  let W : Y.Opens := ⨅ j, p j ⁻¹ᵁ chart S 0
  have lands (j : J) : Lands (W.ι ≫ p j) 0 := by
    intro x _
    have : W ≤ p j ⁻¹ᵁ chart S 0 := iInf_le _ j
    exact this x.2
  obtain ⟨m, mb, mp⟩ := mark_lift (W.ι ≫ z ≫ f) _ (fun j => by rw [Category.assoc, pb]) lands
  have factor {R : Scheme.{0}} (r : R ⟶ Y) (k : R ⟶ U)
      (h : ∀ j, r ≫ p j = k ≫ e ≫ mark S j)
      (hb : r ≫ z ≫ f = k ≫ u ≫ f) :
      ∃ r' : R ⟶ W, r' ≫ W.ι = r ∧ r' ≫ m = k ≫ e := by
    have hr : Set.range r ⊆ Set.range W.ι := by
      rw [W.range_ι, TopologicalSpace.Opens.coe_iInf]
      rintro _ ⟨x, rfl⟩
      apply Set.mem_iInter.mpr
      intro j
      change (r ≫ p j) x ∈ chart S 0
      rw [h]
      exact (mark_lands ..).mem _
    refine ⟨_, IsOpenImmersion.lift_fac _ _ hr, mark_ext ?_ fun j => ?_⟩
    · rw [Category.assoc, mb, IsOpenImmersion.lift_fac_assoc, hb, Category.assoc, ef]
    · rw [Category.assoc, mp, IsOpenImmersion.lift_fac_assoc, h, Category.assoc]
  obtain ⟨d', hd', hd⟩ := factor d l pl (by rw [← Category.assoc, hl, Category.assoc])
  obtain ⟨b', hb', hb⟩ := factor b c claim (by rw [← base, ← Category.assoc, hc, Category.assoc])

  -- W maps to U
  have := denseFactor d W.ι d' hd'
  obtain ⟨w, hw⟩ := IsSchemeTheoreticallyDominant.exists_lift d' m l e hd
  have hwz : W.ι ≫ z = w ≫ u := by
    refine IsSchemeTheoreticallyDominant.ext f ?_ d' ?_
    · rw [Category.assoc, ← mb, ← hw, Category.assoc, ef, Category.assoc]
    · have : l = d' ≫ w := by rw [← cancel_mono e, Category.assoc, hw, hd]
      rw [← Category.assoc, hd', hl, this, Category.assoc]
  have : c = b' ≫ w := by rw [← cancel_mono e, Category.assoc, hw, hb]
  rw [hc, this, Category.assoc, ← hwz, ← Category.assoc, hb']

end Chart

open ProjectiveLine

/-- Construction when d lands in all the members of a finite chart cover. -/
lemma build (f : X ⟶ S) [IsProper f] [IsAffine S]
    {ι : Type} [Finite ι] (U : ι → X.Opens) (aff : ∀ i, IsAffineOpen (U i))
    (cov : ∀ x : X, ∃ i, x ∈ U i)
    (d : D ⟶ X) [QuasiCompact d] (land : ∀ i, Set.range d ⊆ ↑(U i)) :
    ∃ (Y : Scheme.{0}) (z : Y ⟶ X) (g : D ⟶ Y), g ≫ z = d ∧ QuasiCompact g ∧
      IsSchemeTheoreticallyDominant g ∧ BoxProjective z ∧ BoxProjective (z ≫ f) := by
  have (i : ι) : IsAffine (U i) := aff i
  choose J fin e ef closedEmb using fun i => exists_isClosedImmersion_affineSpace ((U i).ι ≫ f)
  choose l hl using fun i => show ∃ l, l ≫ (U i).ι = d from
    ⟨_, IsOpenImmersion.lift_fac _ _ (by rw [Scheme.Opens.range_ι]; exact land i)⟩
  obtain ⟨B, m, p, hp, hB⟩ := box (fun ij : Σ i, J i =>
    l ij.1 ≫ e ij.1 ≫ mark S ij.2 ≫ prod.snd)
  have := (hB X).isProper
  have := (hB S).isProper
  let h := prod.lift d m
  have : QuasiCompact (h ≫ prod.fst) := by rw [prod.lift_fst]; infer_instance
  have := QuasiCompact.of_comp h prod.fst
  let z := h.imageι ≫ prod.fst
  have hz : h.toImage ≫ z = d := by rw [Scheme.Hom.toImage_imageι_assoc, prod.lift_fst]
  have bz : BoxProjective z := (.comp (.closed _) (hB X))
  refine ⟨_, z, h.toImage, hz, inferInstance, inferInstance, bz, ?_⟩
  have := bz.isProper
  let k := prod.lift (z ≫ f) (h.imageι ≫ prod.snd)
  have kf : k ≫ prod.fst = z ≫ f := prod.lift_fst ..
  have ks : k ≫ prod.snd = h.imageι ≫ prod.snd := prod.lift_snd ..
  have : IsProper (k ≫ prod.fst) := by rw [kf]; infer_instance
  suffices Mono k by
    have : IsClosedImmersion k := (IsClosedImmersion.iff_isProper_and_mono k).mpr
      ⟨IsProper.of_comp k prod.fst, this⟩
    rw [← kf]
    exact (.comp (.closed _) (hB S))
  constructor
  intro T a b eq
  rw [← cancel_mono h.imageι]
  refine prod.hom_ext ?_ ?_
  swap
  · rw [Category.assoc, Category.assoc, ← ks, ← Category.assoc, eq, Category.assoc]
  rw [Category.assoc, Category.assoc]
  change a ≫ z = b ≫ z
  refine Scheme.hom_ext_of_forall _ _ fun t => ?_
  obtain ⟨i, hi⟩ := cov ((a ≫ z) t)
  refine ⟨(a ≫ z) ⁻¹ᵁ U i, hi, ?_⟩
  let marks (j : J i) : h.image ⟶ ProjectiveLine S :=
    k ≫ prod.map (𝟙 _) (p ⟨i, j⟩)
  have mb (j : J i) : marks j ≫ π S = z ≫ f := by
    rw [π, Category.assoc, prod.map_fst, Category.comp_id, kf]
  rw [← Category.assoc _ a z, ← Category.assoc _ b]
  refine chart_ext f (U i).ι (e i) (ef i) h.toImage z (l i)
    (hz.trans (hl i).symm) marks mb ?_ _ _ ?_ ?_ ((a ≫ z) ∣_ U i) ?_
  · intro j
    refine ProjectiveLine.hom_ext ?_ ?_
    · rw [Category.assoc, mb, ← Category.assoc, hz, Category.assoc, Category.assoc,
        mark, mk_π, ef, ← Category.assoc, hl]
    · rw [Category.assoc, Category.assoc, prod.map_snd, ← Category.assoc k, ks,
        Category.assoc, Scheme.Hom.toImage_imageι_assoc, prod.lift_snd_assoc,
        Category.assoc, Category.assoc]
      exact hp ⟨i, j⟩
  · rw [← kf, Category.assoc, ← Category.assoc a k, eq, Category.assoc, Category.assoc]
  · intro j
    dsimp only [marks]
    rw [Category.assoc, ← Category.assoc a k, eq, Category.assoc, Category.assoc]
  · rw [morphismRestrict_ι, Category.assoc]

/--
A Chow lemma. Over an affine base, an irreducible proper scheme has a projective
modification, projective in the special way here, both absolutely (over the base)
and relatively. The isomorphism is over a dense open and the resulting open in Y
is schematically dense as well.
-/
theorem chow (f : X ⟶ S) [IsProper f] [IsAffine S] [IrreducibleSpace X] :
    ∃ (Y : Scheme.{0}) (z : Y ⟶ X) (V : X.Opens) (g : (V : Scheme) ⟶ Y),
      IsAffineOpen V ∧ Dense (V : Set X) ∧ IsPullback g (𝟙 _) z V.ι ∧
      QuasiCompact g ∧ IsSchemeTheoreticallyDominant g ∧
      Surjective z ∧ BoxProjective z ∧ BoxProjective (z ≫ f) := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  have := quasiSeparatedSpace_of_quasiSeparated f
  choose W aff mem _ using fun x : X =>
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (W x : Set X)) (fun x => (W x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, mem x⟩)
  let U (i : s) := W i
  have cov (x : X) : ∃ i, x ∈ U i := by
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨i, hi⟩, hx⟩
  have h : genericPoint X ∈ ((⨅ i, U i : X.Opens) : Set X) := by
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr fun i =>
      (genericPoint_specializes i.val).mem_open (U i).isOpen (mem _)
  obtain ⟨V, hV, hv, hVU⟩ := exists_isAffineOpen_mem_and_subset h
  have : IsAffine V := hV
  obtain ⟨Y, z, g, hg, qc, sch, bz, bz'⟩ := build f U (fun i => aff _) cov V.ι (fun i => by
    rw [V.range_ι]
    exact hVU.trans (show (⨅ i, U i) ≤ U i from iInf_le _ i))
  have := bz.isProper
  have dense := V.isOpen.dense ⟨_, hv⟩
  have : IsDominant (g ≫ z) := by
    rw [hg, isDominant_iff, DenseRange, V.range_ι]
    exact dense
  have := IsDominant.of_comp g z
  refine ⟨Y, z, V, g, hV, dense, ?_, qc, sch, ?_, bz, bz'⟩
  · refine IsSchemeTheoreticallyDominant.isPullback_of_lift_closed _ _ _ _ (by simpa) ?_
    refine @IsClosedImmersion.of_comp _ _ _ _ (pullback.snd _ _) ?_ inferInstance
    rw [pullback.lift_snd]
    infer_instance
  · exact surjective_of_isDominant_of_isClosed_range z z.isClosedMap.isClosed_range

end BoxProjective

end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_DiffSh_Universal
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSky _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearTower _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instScalarFOppositeObjPre _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.scalarTot _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instIsLinearCosimp _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.scalarGod _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Universal property of differential sheaf

For any of our differential calculi, the 1-forms represent sheaf derivations
satisfying the stated relations (including log, base-relative, chain rules as
appropriate). In the ordinary case (or more generally strict relative) the
log part can be left out.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.DiffSh

variable {X : Site} {A : RingSh X} {P : PrelogSh A} (D : DiffSh P)

variable (N : ModSh A)

variable {D N}

variable {Y : Site} {B : RingSh Y} {Q : PrelogSh B}
  {f : Geom X Y} {a : RingSh.Map f B A} {φ : Q.Map P a}

lemma generates_dx (h : φ.IsStrict) :
    (rel φ).omega.Generates A.sheets (fun p => ((rel φ).stalk p).dx) where
  good := (rel φ).map_dx
  span p := by
    refine top_unique (fun w hw => ?_)
    clear hw
    obtain ⟨w,rfl⟩ := (Diff.rel_ordinary_bijective (h p)).surjective w
    induction w using Diff.triv_induction with
    | dx a =>
      exact Submodule.subset_span ⟨a, (((rel φ).stalk p).ordinary_allows.omegaMap_dx a).symm⟩
    | add _ _ h k => rw [map_add]; exact add_mem h k
    | smul _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem ordinary_universal (h : φ.IsStrict) (N : ModSh A) :
    Function.Bijective (fun f : (rel φ).omega.Hom N =>
      ((rel φ).derivation.postcomp f).ordinary) := by
  constructor
  · intro f g e
    refine ModSh.Hom.ext (funext fun p => LinearMap.ext_on ((generates_dx h).span p) ?_)
    rintro _ ⟨x,rfl⟩
    exact congrArg (fun δ => δ.dx p x) e
  · intro δ
    choose τ d using fun p => Diff.IsOrd.rel_lift (δ.spec p) (h p)
    refine ⟨⟨fun p => (d p).lift, ?_⟩, ?_⟩
    · exact ((generates_dx h).map_iff N _).mpr fun _ _ k =>
        (δ.dx.map k).congr fun p _ => ((d p).lift_dx _).symm
    · ext p a; exact (d p).lift_dx a

end OAI.NumberTheory.Transcendence.DiffSh
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Dimension
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dimension and transcendence degree for schemes

`Order.height x` is dimension of the closure, `Order.coheight x`
dimension of stalk; both in ℕ∞. `topologicalKrullDim X = Order.krullDim X`,
supremum of heights or coheights in `WithBot ℕ∞`.

For schemes locally of finite type over a field:

* height equals residual transcendence degree;
* height plus codimension in any larger irreducible subset
  equals height of that subset;
* finite dimension if quasi-compact.
-/

section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u
variable {X Y Z : Scheme.{u}}
variable {A : Type u} [CommRing A] {k : Type u} [Field k]

namespace Scheme.Hom

variable (f : X ⟶ Sp k) [LocallyOfFiniteType f]

include f in
lemma coheight_lt_top (x : X) : Order.coheight x < ⊤ := by
  obtain ⟨A,i,hi,a,rfl⟩ := through_affine x
  rw [coheight_eq_of_isOpenImmersion]
  exact WithBot.coe_lt_coe.mp (lt_of_le_of_lt (coheight_le_dim a) (Sp.finite_affine (i ≫ f)))

end Scheme.Hom

open Scheme.IdealSheafData TopologicalSpace

namespace Scheme.IdealSheafData

lemma integral_vanishingIdeal {s : Closeds X} (h : IsIrreducible (s : Set X)) :
    IsIntegral (vanishingIdeal s).subscheme := by
  have : IrreducibleSpace (vanishingIdeal s).subscheme := by
    change IrreducibleSpace ((vanishingIdeal s).support : Set X)
    rw [coe_support_vanishingIdeal]
    exact isIrreducible_iff_irreducibleSpace.mp h
  exact isIntegral_of_irreducibleSpace_of_isReduced _

instance instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions (x : X) : IsIntegral (vanishingIdeal (Closeds.closure {x})).subscheme :=
  integral_vanishingIdeal isIrreducible_singleton.closure

end Scheme.IdealSheafData

namespace Scheme.Hom

variable (f : X ⟶ Sp k) [LocallyOfFiniteType f]
include f

/-- Codimension in any larger irreducible subset. -/
lemma altitude (y : X) (x : Set.Iic y) :
    Order.height x.val + Order.coheight x = Order.height y := by
  let I := vanishingIdeal (Closeds.closure {y})
  let i := I.subschemeι
  have hi (z : X) : z ∈ Set.range i ↔ z ≤ y := by
    rw [range_subschemeι, coe_support_vanishingIdeal]
    exact specializes_iff_mem_closure.symm
  obtain ⟨η,hη⟩ := (hi y).mpr le_rfl
  obtain ⟨z,hz⟩ := (hi x.val).mpr x.property
  have hd : topologicalKrullDim I.subscheme = Order.height y := by
    rw [dim_eq_height (x := η), ← i.height_of_isClosedImmersion, hη]
    intro w
    rw [← i.le_iff_of_isPreimmersion, hη]
    exact (hi _).mp (Set.mem_range_self _)
  let emb : I.subscheme ↪o Set.Iic y :=
    ⟨⟨fun w => ⟨i w,(hi _).mp (Set.mem_range_self _)⟩,
      fun _ _ e => i.isEmbedding.injective (congrArg (fun p : Set.Iic y => p.val) e)⟩,
      i.le_iff_of_isPreimmersion⟩
  let e := OrderIso.ofSurjective emb (fun p => by
    obtain ⟨w,hw⟩ := (hi _).mpr p.property
    exact ⟨w,Subtype.ext hw⟩)
  have h := (i ≫ f).height_add_coheight z
  rw [← i.height_of_isClosedImmersion, hz, ← Order.coheight_orderIso e,
    show e z = x from Subtype.ext hz, hd, WithBot.coe_eq_coe] at h
  exact h

lemma height_le_height_add_coheight {x y : X} (h : x ≤ y) :
    Order.height y ≤ Order.height x + Order.coheight x := by
  let a : Set.Iic y := ⟨x,h⟩
  rw [← f.altitude y a]
  exact add_le_add le_rfl (Order.coheight_le_coheight_apply_of_strictMono _
    (Subtype.strictMono_coe _) a)

/-- Choose a component of maximal dimension through x. -/
lemma exists_height_eq_height_add_coheight (x : X) :
    ∃ y, x ≤ y ∧ IsMax y ∧ Order.height y = Order.height x + Order.coheight x := by
  obtain ⟨p,hp,hℓ⟩ := Order.exists_series_of_coheight_eq_coe x
    (ENat.natCast_toNat (f.coheight_lt_top x).ne).symm
  let q := LTSeries.mk p.length (fun i => (⟨p i,p.strictMono.monotone (Fin.le_last _)⟩ :
    Set.Iic p.last)) (fun _ _ h => p.strictMono h)
  have he : (p.length : ℕ∞) = Order.coheight x := by
    rw [hℓ, ENat.natCast_toNat (f.coheight_lt_top x).ne]
  have hxy : x ≤ p.last := by rw [← hp]; exact p.head_le_last
  have ht : Order.height p.last = Order.height x + Order.coheight x := by
    refine le_antisymm (f.height_le_height_add_coheight hxy) ?_
    rw [← f.altitude p.last q.head, show q.head.val = x from hp, ← he]
    exact add_le_add le_rfl (Order.length_le_coheight_head (p := q))
  refine ⟨_,hxy,fun y h => ?_,ht⟩
  by_contra n
  have hlt := Order.height_strictMono (lt_of_le_not_ge h n) (f.height_lt_top _)
  rw [ht] at hlt
  exact hlt.not_ge (f.height_le_height_add_coheight (hxy.trans h))

/-- Dimension is height of the generic point on an irreducible scheme,
without reducedness. -/
lemma height_add_coheight_of_irreducible [IrreducibleSpace X] (x : X) :
    ((Order.height x + Order.coheight x : ℕ∞) : WithBot ℕ∞) = topologicalKrullDim X := by
  obtain ⟨y,_,hy,he⟩ := f.exists_height_eq_height_add_coheight x
  rw [← he]
  exact (dim_eq_height (x := y) (fun z => by
    have ht (w : X) : w ≤ genericPoint X :=
      (genericPoint_spec X).specializes trivial
    exact (ht z).trans (hy (ht y)))).symm

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Ideal_Multiplicity
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Multiplicities for ideal sheaves

Colength in a stalk; finite precisely at a point outside support or generic
in support (locally noetherian case). Generic points in support of an
effective Cartier divisor have codimension one.
-/

section

noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme

open IdealSheafData

universe u
variable {X Y : Scheme.{u}} {x : X}

namespace Hom

variable (i : Y ⟶ X) [IsClosedImmersion i]

lemma mem_support_ker (x : X) : x ∈ i.ker.support ↔ x ∈ Set.range i := by
  change x ∈ (i.ker.support : Set X) ↔ _
  rw [support_ker,i.isClosedEmbedding.isClosed_range.closure_eq]

end Hom

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Ideal_Decompose
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decomposing Cartier divisors

A Cartier divisor supported in a finite union of integral effective Cartier
divisors is a product of their powers, exponents given by colengths at the
generic points (assuming no repeats).
-/

section

open CategoryTheory TopologicalSpace
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u
variable {X : Scheme.{u}} {I J K : X.IdealSheafData} {ι : Type*}
variable {D : ι → X.IdealSheafData}

variable [IsLocallyNoetherian X]

lemma IsCartier.of_support_le (h : J.IsCartier) (hs : I.support ≤ J.support)
    (hp : ∀ x, ∃ a, I.stalk x = Ideal.span {a}) : I.IsCartier := by
  refine ⟨I.fg, fun x => ?_⟩
  obtain ⟨a,ha⟩ := hp x
  obtain ⟨b,hb,he⟩ := h.exists_stalk x
  have g := stalk_mono (le_support_iff_le_vanishingIdeal.mp hs) x
  rw [vanishingIdeal_support, stalk_radical,ha,he] at g
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp (g (Ideal.subset_span rfl))
  obtain ⟨c,hc⟩ := Ideal.mem_span_singleton'.mp hn
  exact ⟨a,(mul_mem_nonZeroDivisors.mp (hc.symm ▸ pow_mem hb n)).2,ha⟩

end AlgebraicGeometry.Scheme.IdealSheafData
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Scheme_FP
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Spread.instSpreadsIsFP
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Morphisms of finite presentation

Terminology as in Stacks: locally of finite presentation + quasi-compact + quasi-separated.
-/

section
noncomputable section
open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

namespace IsFP

lemma of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsFP (f ≫ g)]
    [QuasiSeparated g] [LocallyOfFiniteType g] :
    IsFP f where
  toQuasiCompact := QuasiCompact.of_comp f g
  toQuasiSeparated := QuasiSeparated.of_comp f g
  toLocallyOfFinitePresentation := lfp_of_comp f g

instance instHasOfPostcompPropertyScheme : MorphismProperty.HasOfPostcompProperty @IsFP @IsFP where
  of_postcomp f g _ _ := of_comp f g

end IsFP

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Limit_Base
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Spread.RingTower.instIsAffineObjSpec _root_.OAI.NumberTheory.Transcendence.Spread.Tower.instGoodGammaOfStagesOfGood
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Good towers: reindexing, cartesian change, morphism descent -/

section
noncomputable section
open Filter CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Spread.Tower
universe u
variable {I J : Type u} [Preorder I] [Preorder J] [OrderTop I] [OrderTop J]

variable (X : Tower I)

variable [Stages I]

section Pullback
omit [OrderTop I] [Stages I]

variable {X} {Y S : Tower I}
  {f : ∀ i, X.obj i ⟶ S.obj i} {g : ∀ i, Y.obj i ⟶ S.obj i}

variable (hf : X.Natural S f) (hg : Y.Natural S g)

lemma Cartesian.pb_snd (hc : X.Cartesian S f) :
    (pb hc.natural hg).Cartesian Y (fun i => pullback.snd (f i) (g i)) :=
  hc.ofPullback ..

end Pullback

end OAI.NumberTheory.Transcendence.Spread.Tower
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Limit_Examples
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Example towers

* `fg`: algebra as union of finitely generated subalgebras
* `alg`: field extension as union of intermediate fields, finite-dimensional
  in case of an algebraic extension (e.g. algebraic numbers from number fields)
* `localizeAlong`: sequence of localizations away from single elements
* `localize`: localization at a submonoid
* `factorial`: localize away from `n!` (e.g. approximating a number field
  by localizations of the ring of integers)
-/

section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Spread.RingTower

universe u

section Alg

variable {K : Type*} [Field K] {L : Type u} [Field L] [Algebra K L]
variable {I : Type u} [Preorder I] (s : I → IntermediateField K L) (hs : Monotone s)

lemma good_intermediateFields (h : ∀ x : L, ∃ i, x ∈ s i) : (intermediateFields s hs).Good := by
  unfold intermediateFields
  apply good_withTop
  · intro x
    obtain ⟨i,hi⟩ := h x
    exact ⟨i,(⟨x,hi⟩ : s i),rfl⟩
  · intro i a b e
    have : a = b := Subtype.ext e
    exact ⟨i, le_rfl, by rw [this]⟩

variable (K L)

lemma finite_alg [Algebra.IsAlgebraic K L] (i : Finset L) :
    FiniteDimensional K (IntermediateField.adjoin K (i : Set L)) :=
  IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _

instance instGoodWithTopFinsetAlg : (alg K L).Good :=
  good_intermediateFields _ _ (fun x => ⟨{x}, IntermediateField.subset_adjoin K _ (by simp)⟩)

end Alg

end OAI.NumberTheory.Transcendence.Spread.RingTower
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Point_ACRange
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Range on geometric points -/

section
open CategoryTheory Limits

namespace AlgebraicGeometry
universe u
variable {K : Type u} [Field K] [IsAlgClosed K]

namespace Scheme.Hom
variable {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
lemma ac_mem_range (f : X ⟶ Y) [LocallyOfFiniteType f] (y : Y.pt K) :
    y ∈ Set.range f.pt ↔ y.support ∈ Set.range f := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.support, rfl⟩
  intro hy
  have e : IsLocalRing.closedPoint K ∈ Set.range (pullback.fst y.hom f) := by
    rw [Scheme.Pullback.range_fst]
    exact hy
  have := LocallyOfFiniteType.jacobsonSpace (pullback.fst y.hom f)
  obtain ⟨x,-⟩ := e
  obtain ⟨z,-,hz⟩ := nonempty_inter_closedPoints ⟨x,Set.mem_univ _⟩ isOpen_univ.isLocallyClosed
  refine ⟨⟨pointOfClosedPoint (pullback.fst y.hom f) z hz ≫ pullback.snd _ _⟩, ?_⟩
  apply Scheme.pt.ext
  change (_ ≫ _) ≫ _ = _
  rw [Category.assoc, ← pullback.condition, ← Category.assoc,
      pointOfClosedPoint_comp, Category.id_comp]

lemma ac_surjective (f : X ⟶ Y) [LocallyOfFiniteType f] [Surjective f] :
    Function.Surjective (f.pt : X.pt K → _) :=
  fun y ↦ (f.ac_mem_range y).mpr (f.surjective _)

end Scheme.Hom

end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Point_AChart
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.chartPoly_X _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.PSpace.prod_lift_rawMap_relX _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.comp_an _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.id_an _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Algebraic affine charts

We use `AChart f` to package an affine open of a scheme together with
coordinates as a closed subscheme of affine space over the base.
We include construction and manipulation via raw coordinates.

`pt.Reads` is a helper for evaluation without assuming the test ring local.
-/

section
noncomputable section

open CategoryTheory MvPolynomial

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}
variable {A B R : Type u} [CommRing A] [CommRing B] [CommRing R]

namespace Scheme.pt

variable {x : X.pt A} {s t : X.Raw} {a b : A}

lemma Reads.unique (h : x.Reads s a) (h' : x.Reads s b) : a = b :=
  Sp.raw_injective (h.symm.trans h')

lemma reads_pt_iff (x : X.pt A) (f : X ⟶ Y) (s : Y.Raw) (a : A) :
    (f.pt x).Reads s a ↔ x.Reads (f.rawMap s) a := by
  change (x.hom ≫ f).rawMap s = _ ↔ _
  rw [Hom.comp_rawMap]
  rfl

lemma reads_raw (x : (Sp R).pt A) (r : R) :
    x.Reads (Sp.raw r) (x.toRingHom r) := by
  change x.hom.spCoord r = _
  funext y
  rw [Hom.spCoord_apply, Sp.raw_apply]
  nth_rw 1 [← Sp.pt_toRingHom ((Sp A).ptOs y)]
  rw [pt_hom, Sp.toRingHom_map]
  rfl

lemma Reads.map (h : x.Reads s a) (f : A →+* B) :
    (x.map f).Reads s (f a) := by
  rw [← pt_hom, reads_pt_iff]
  rw [show x.hom.rawMap s = _ from h]
  simpa using reads_raw (Sp.pt f) a

lemma Reads.congr (h : x.Reads s a) (he : ∀ y, s (x.hom y) = t (x.hom y)) :
    x.Reads t a := by
  rw [Reads, ← h]
  funext y
  rw [Hom.rawMap_apply, Hom.rawMap_apply, he]

lemma Reads.eval [IsLocalRing A] (h : x.Reads s a) :
    x.eval s = a := by
  have e := eval_pt x.hom (Sp.pt (.id A)) s
  rw [pt_hom_id, h, Sp.eval_raw, Sp.toRingHom_pt] at e
  exact e

lemma exists_reads_of_reg (x : X.pt A)
    (h : ∀ y, X.RegAt (x.hom y) s) : ∃ a, x.Reads s a := by
  obtain ⟨a, ha⟩ := Sp.exists_raw (x.hom.rawMap s)
    fun y _ => (h y).map _ y
  exact ⟨a, ha.symm⟩

lemma reads_of_reg [IsLocalRing A] (x : X.pt A) (h : X.RegAt x.support s) :
    x.Reads s (x.eval s) := by
  obtain ⟨u, hm, hu⟩ := h.exists_regOn
  obtain ⟨a, ha⟩ := x.exists_reads_of_reg
    fun y => hu _ ((x.specializes_support y).mem_open u.isOpen hm)
  rwa [ha.eval]

lemma reads_eval₂ {I : Type*} (f : X ⟶ Sp R) (x : X.pt A)
    (z : I → X.Raw) (v : I → A) (h : ∀ i, x.Reads (z i) (v i))
    (p : MvPolynomial I R) :
    x.Reads (eval₂ f.spCoord z p)
      (eval₂ (f.pt x).toRingHom v p) := by
  unfold Reads
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C, eval₂_C]
    exact (reads_pt_iff ..).mp (reads_raw (f.pt x) a)
  | add _ _ ih jh => rw [eval₂_add, eval₂_add, map_add, map_add, ih, jh]
  | mul_X _ i ih =>
    rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X, map_mul, map_mul, ih, h i]

end Scheme.pt

/-! ## Affine point dictionary -/

namespace IsAffineOpen

variable {U : X.Opens} (h : IsAffineOpen U)

lemma generic_mem (y : Sp Γ(X, U)) : h.genericPt.hom y ∈ U :=
  h.range_fromSpec.le ⟨y, rfl⟩

lemma exists_map_generic (x : X.pt A) (hx : ∀ y, x.hom y ∈ U) :
    ∃ f, h.genericPt.map f = x := by
  let z : (Sp Γ(X, U)).pt A :=
    ⟨IsOpenImmersion.lift h.fromSpec x.hom (by rintro _ ⟨y, rfl⟩; exact h.range_fromSpec.ge (hx y))⟩
  refine ⟨z.toRingHom, ?_⟩
  rw [← Scheme.pt.pt_hom, Sp.pt_toRingHom]
  exact Scheme.pt.ext (IsOpenImmersion.lift_fac ..)

set_option backward.isDefEq.respectTransparency false in
lemma generic_reads (a : Γ(X, U)) :
    h.genericPt.Reads (X.rawOf U a) a := by
  -- Compare the germ computation also used in Geo.Smooth.Affine.
  change h.fromSpec.rawMap _ = _
  funext y
  have hy : h.fromSpec y ∈ U := h.generic_mem y
  rw [Scheme.Hom.rawMap_apply, X.rawOf_apply a hy, Scheme.Hom.mapOs_germOs, Sp.raw_eq_germ,
    h.fromSpec_app_self, ConcreteCategory.comp_apply, Scheme.germOs_res]
  rfl

lemma eq_of_reads {s t : X.Raw} {a}
    (hs : h.genericPt.Reads s a) (ht : h.genericPt.Reads t a)
    (x : X) (hx : x ∈ U) : s x = t x := by
  obtain ⟨f, hf⟩ := h.exists_map_generic (X.ptOs x) fun y =>
    ((X.ptOs x).specializes_support y).mem_open U.isOpen (by simpa)
  have s' := (hs.map f).eval
  have t' := (ht.map f).eval
  rw [hf, Scheme.pt.eval_ptOs] at s' t'
  exact s'.trans t'.symm

include h in
lemma pt_ext_reads {x y : X.pt A}
    (hx : ∀ t, x.hom t ∈ U) (hy : ∀ t, y.hom t ∈ U)
    (he : ∀ s, X.RegOn U s → ∀ a b, x.Reads s a → y.Reads s b → a = b) :
    x = y := by
  obtain ⟨f, rfl⟩ := h.exists_map_generic x hx
  obtain ⟨g, rfl⟩ := h.exists_map_generic y hy
  congr 1
  exact RingHom.ext fun a => he _ (X.regOn_rawOf U a) _ _
    ((h.generic_reads a).map f) ((h.generic_reads a).map g)

end IsAffineOpen

namespace AChart

variable {f : X ⟶ Sp R} (c : AChart f)

lemma pt_ext_of_reads {x y : X.pt A} (hx : ∀ t, x.hom t ∈ c.U) (hy : ∀ t, y.hom t ∈ c.U)
    (he : f.pt x = f.pt y) (v : c.I → A)
    (vx : ∀ i, x.Reads (c.z i) (v i)) (vy : ∀ i, y.Reads (c.z i) (v i)) : x = y := by
  apply c.aff.pt_ext_reads hx hy
  intro s hs a b ha hb
  obtain ⟨p, hp⟩ := c.gen s hs
  rw [ha.unique ((x.reads_eval₂ f _ _ vx p).congr fun t => hp _ (hx t)),
      hb.unique ((y.reads_eval₂ f _ _ vy p).congr fun t => hp _ (hy t)), he]

lemma pt_ext [IsLocalRing A] {x y : X.pt A} (hx : x.support ∈ c.U) (hy : y.support ∈ c.U)
    (he : f.pt x = f.pt y) (h : c.ev x = c.ev y) : x = y :=
  c.pt_ext_of_reads
    (fun _ => (x.specializes_support _).mem_open c.U.isOpen hx)
    (fun _ => (y.specializes_support _).mem_open c.U.isOpen hy)
    he (c.ev x) (fun i => x.reads_of_reg (c.reg i _ hx))
    (by rw [h]; exact fun i => y.reads_of_reg (c.reg i _ hy))

end AChart

/-! ## Generation and existence -/

namespace AChart

variable (f : X ⟶ Sp R) {U : X.Opens} (h : IsAffineOpen U)
variable {I : Type*} (z : I → X.Raw)

lemma gen_iff (a : I → Γ(X, U)) (ha : ∀ i, h.genericPt.Reads (z i) (a i)) :
    Gen f z U ↔ Function.Surjective
      (eval₂ (f.pt h.genericPt).toRingHom a) := by
  constructor
  · intro gen b
    obtain ⟨p, hp⟩ := gen _ (X.regOn_rawOf U b)
    exact ⟨p, (h.genericPt.reads_eval₂ f _ _ ha p).unique
      ((h.generic_reads b).congr fun y => (hp _ (h.generic_mem y)).symm)⟩
  · intro gen s hs
    obtain ⟨b, hb⟩ := h.genericPt.exists_reads_of_reg fun y => hs _ (h.generic_mem y)
    obtain ⟨p, rfl⟩ := gen b
    exact ⟨p, h.eq_of_reads (h.genericPt.reads_eval₂ f _ _ ha p) hb⟩

include h in
theorem exists_chart [LocallyOfFiniteType f] : ∃ c : AChart f, c.U = U := by
  classical
  let r := (f.pt h.genericPt).toRingHom
  have hmap : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom r)) := by
    rw [show Spec.map (CommRingCat.ofHom r) = h.fromSpec ≫ f from
      congrArg Scheme.pt.hom (Sp.pt_toRingHom (f.pt h.genericPt))]
    infer_instance
  have hf : RingHom.FiniteType r := HasRingHomProperty.Spec_iff.mp hmap
  let := r.toAlgebra
  obtain ⟨s, F, surj⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (show Algebra.FiniteType R Γ(X, U) from hf)
  rw [aeval_unique F] at surj
  let a := F ∘ MvPolynomial.X
  refine ⟨{ U := U, aff := h, I := s, z := fun i => X.rawOf U (a i)
            reg := fun _ => X.regOn_rawOf _ _
            gen := ?_ }, rfl⟩
  exact (gen_iff f h _ a (fun _ => h.generic_reads _)).mpr surj

end AChart

/-! ## Localization -/

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Point_Yoneda
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Working via points

Yoneda for affine tests (`Scheme.Hom.ofPt`) and accompanying API, including
pullbacks and detection of mono/iso, and relative versions (`SFT.Hom.ofPt`).
-/

section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe v u
variable {X Y Z S P : Scheme.{u}}
variable {R T : Type u} [CommRing R] [CommRing T]

namespace Scheme

lemma pt.ext_local {x y : X.pt R}
    (h : ∀ {A : Type u} [CommRing A] [IsLocalRing A] (f : R →+* A), x.map f = y.map f) :
    x = y := by
  apply pt.ext
  apply Hom.ext_local_pt
  intro A _ _ z
  obtain ⟨f, rfl⟩ := Sp.ptEquiv.symm.surjective z
  exact h f

end Scheme

end AlgebraicGeometry

open AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_Ample
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsQuasiProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ample line bundles

Ample and globally generated are absolute notions; very ample is relative
to a base, and uses an immersion into a **finite trivial** projective space.

Basic properties, such as the characterization of ample: some power is the
pullback of O(1) by an **affine** morphism to projective space (in particular
X is separated). We also include the characterization of quasi-affineness by
ampleness of the trivial bundle.
-/

section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence TopologicalSpace

variable {X Y Z S : Scheme.{0}}

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {L M : X.Line} {ι : Type}

theorem Reg.isAffineHom {s : X.Raw} (h : L.Reg s) :
    IsAffineHom (X.unitOpen s).ι := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro x
  obtain ⟨u, hu⟩ := L.exists_frame' x
  obtain ⟨W, hw, hu⟩ := hu.exists_regOn
  obtain ⟨V, ha, hv, hw⟩ := exists_isAffineOpen_mem_and_subset (X := X) hw
  refine ⟨V, hv, ha, ?_⟩
  have hr := (hu.mono hw).frame_iff'.mp (h.regOn _)
  have he := hr.unitOpen_eq
  rw [Scheme.unitOpen_mul, Scheme.unitOpen_coe_unit, top_inf_eq] at he
  rw [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (X.unitOpen s).ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm, he]
  exact ha.basicOpen _

theorem Reg.isAffineOpen_inf {s : X.Raw} (h : L.Reg s) {U : X.Opens}
    (ha : IsAffineOpen U) : IsAffineOpen (U ⊓ X.unitOpen s) := by
  have := h.isAffineHom
  have := ha.preimage (X.unitOpen s).ι
  rwa [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (X.unitOpen s).ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_comm] at this

theorem Reg.isCompact [CompactSpace X] {s : X.Raw} (h : L.Reg s) :
    IsCompact (X.unitOpen s : Set X) := by
  have := h.isAffineHom
  exact isCompact_iff_compactSpace.mpr (QuasiCompact.compactSpace_of_compactSpace (X.unitOpen s).ι)

theorem globallyGenerated_one : (1 : X.Line).GloballyGenerated :=
  fun _ => ⟨1, reg_one _, isUnit_one⟩

end OAI.NumberTheory.Transcendence.LineBundle

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {L : X.Line} {ι : Type}

variable {f : X ⟶ S}

theorem IsVeryAmple.pull_immersion (h : L.IsVeryAmple f) (p : Y ⟶ X) [IsImmersion p] :
    (p.lineMap L).IsVeryAmple (p ≫ f) := by
  obtain ⟨_, hσ, g, _, e⟩ := h
  exact ⟨_, hσ, p ≫ g, by rw [← prod.comp_lift]; infer_instance,
    by rw [Scheme.Hom.comp_lineMap]; exact e.pull p⟩

end OAI.NumberTheory.Transcendence.LineBundle
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_Finite
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSky _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearTower _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instScalarFOppositeObjPre _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.scalarTot _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instIsLinearCosimp _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.scalarGod _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finiteness properties on ringed spaces

This file records stalk consequences of finite type / finite presentation /
vector bundle hypotheses and criteria for propagating facts at one stalk to a
neighborhood. It also shows how to extract finitely many generators over a
compact set. Finally we show that pullback preserves presentations, hence
quasi-coherence and the finiteness properties.

Highlights:
* `FTAt.eventually_surjective`, `FPAt.eventually_bijective`
* `FPAt.exists_homRegAt`: spreading a map from the stalk
* `FPAt.vbAt_of_free`
* `RingSh.freeSec`, `FreeOn.isBC_germ`: sections on compact opens
* `IsPullOn`: local realization of a pullback; preservation properties
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

variable {X : Type} [TopologicalSpace X]
variable {R : RingSh (TopSite X)} {M N P : ModSh R}
variable {x : X} {U : Set X} {ι κ : Type*}

/-! ## Descending and lifting maps -/

/-! ## Sections of a free sheaf -/

/-! ## Pullback -/

namespace ModSh

variable {Y : Type} [TopologicalSpace Y] {S : RingSh (TopSite Y)}

namespace IsPullOn

open OAI.NumberTheory.Transcendence.QC

variable {L : ModSh S} {W : Set Y} {f : Y → X}
  {σ : ∀ y, R (f y) → S y} {i : ∀ y, M (f y) → L y}
  (h : IsPullOn M L W f σ i)

include h

lemma mono {W' : Set Y} (he : W' ⊆ W) : IsPullOn M L W' f σ i where
  continuousAt _ hy := h.continuousAt _ (he hy)
  map_zero := h.map_zero
  regAt_ring hy _ hs := h.regAt_ring (he hy) hs
  regAt hy _ hs := h.regAt (he hy) hs
  bc _ hy := h.bc _ (he hy)

variable {y : Y}

lemma regOn (hf : Set.MapsTo f W U) {s : M.Raw} (hs : M.RegOn U s) :
    L.RegOn W (fun y ↦ i y (s (f y))) :=
  fun _ hy ↦ h.regAt hy (hs (hf hy))

lemma freeOn (hf : Set.MapsTo f W U) (hm : M.FreeOn U ι) :
    L.FreeOn W ι := by
  obtain ⟨s, hs, hb⟩ := freeOn_iff_basis.mp hm
  refine freeOn_iff_basis.mpr ⟨_, fun j ↦ h.regOn hf (hs j), fun y hy ↦ ?_⟩
  obtain ⟨_, _, hbc⟩ := h.bc y hy
  obtain ⟨b, e⟩ := hb _ (hf hy)
  exact ⟨hbc.basis b, fun j ↦ by rw [IsBC.basis_apply, e]⟩

lemma freeAt (hy : W ∈ 𝓝 y) (hm : M.FreeAt (f y) ι) :
    L.FreeAt y ι := by
  obtain ⟨U, hU, hm'⟩ := hm
  exact ⟨W ∩ f ⁻¹' U, inter_mem hy (h.continuousAt y (mem_of_mem_nhds hy) hU),
    (h.mono Set.inter_subset_left).freeOn (fun _ h ↦ h.2) hm'⟩

end IsPullOn

end ModSh
end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_AmplePowers
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Powers of ample line bundles

Basis of opens, immersion pullback, very ample powers.
-/

section

open CategoryTheory Limits AlgebraicGeometry

namespace AlgebraicGeometry

variable {X S : Scheme.{0}} (f : X ⟶ S) [IsAffine S]

theorem IsQuasiProjective.exists_isAmple [IsQuasiProjective f] :
    ∃ L : X.Line, L.IsAmple := by
  have : QuasiCompact f := IsQuasiProjective.quasiCompact
  have := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨L, h⟩ := exists_isVeryAmple f
  exact ⟨L, h.isAmple⟩

theorem IsProjective.exists_isAmple [IsProjective f] :
    ∃ L : X.Line, L.IsAmple :=
  have := isQuasiProjective f
  IsQuasiProjective.exists_isAmple f

end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_General
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choosing general coefficients

A filter corresponding to nonempty Zariski open conditions on affine space.
A general linear combination avoids vanishing if at least one coefficient
is nonvanishing there.
-/

section
noncomputable section

open CategoryTheory MvPolynomial Filter

namespace AlgebraicGeometry

variable {ι K : Type} [Field K]

/-- A tuple of general coefficients maps into every nonempty open
(equivalently converges to every point). -/
theorem tendsto_eval_support (x : Sp (MvPolynomial ι K)) :
    Tendsto (fun c => (Sp.pt (eval c)).support) (generalCoefficients ι K) (nhds x) := by
  intro U hU
  obtain ⟨_, ⟨p, rfl⟩, hx, hp⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.mp hU
  refine ⟨p, fun e => (PrimeSpectrum.mem_basicOpen p x).mp hx (e.symm ▸ Ideal.zero_mem _),
    fun c hc => hp ((PrimeSpectrum.mem_basicOpen p _).mpr ?_)⟩
  exact fun h => h (isUnit_iff_ne_zero.mpr hc)

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_Vector
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsQuasiProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Points of projective space and homogeneous coordinates

For every ring:

* `InChart x i`, with the vector of affine coordinates `normVec i x`
  (totalized zero outside), and `ofChart` to go back
* `Rep x v` (vector represents point), `Unimod v` (unimodular), `ofVec`

Vectors represent points modulo units. Of course this only reaches points
with trivial `O(1)`, but that includes all points over local rings
(`exists_rep`). We allow infinitely many coordinates.
-/

section
noncomputable section

open CategoryTheory
namespace AlgebraicGeometry

universe u
variable {R : Type u} [CommRing R]


lemma Scheme.pt.rawMap_rawOf_appLE {X : Scheme.{u}} (x : X.pt R)
    (U : X.Opens) (h : ⊤ ≤ x.hom ⁻¹ᵁ U) (s : Γ(X, U)) :
    x.hom.rawMap (X.rawOf U s) = Sp.raw (Sp.global.symm (x.hom.appLE U ⊤ h s)) := by
  funext i
  have hi : x.hom i ∈ U := h trivial
  rw [Scheme.Hom.rawMap_apply, X.rawOf_apply s hi, Scheme.Hom.mapOs_germOs,
    Sp.raw_eq_germ, RingEquiv.apply_symm_apply]
  exact ((Sp R).germOs_res (homOfLE h) i trivial _).symm

lemma Scheme.pt.eval_rawOf_appLE [IsLocalRing R] {X : Scheme.{u}} (x : X.pt R)
    (U : X.Opens) (h : ⊤ ≤ x.hom ⁻¹ᵁ U) (s : Γ(X, U)) :
    x.eval (X.rawOf U s) = Sp.global.symm (x.hom.appLE U ⊤ h s) := by
  conv_lhs => rw [← x.pt_hom_id, Scheme.pt.eval_pt]
  rw [x.rawMap_rawOf_appLE U h, Sp.eval_raw, Sp.toRingHom_pt, RingHom.id_apply]

end AlgebraicGeometry

namespace AlgebraicGeometry.PSpace

variable {ι : Type} {R S : Type} [CommRing R] [CommRing S]


variable {x y : (PSpace ι).pt R} {i j : ι}

lemma exists_inChart [IsLocalRing R] (x : (PSpace ι).pt R) : ∃ i, InChart x i := by
  simp only [inChart_iff]
  exact exists_mem_chart x.support

namespace InChart

lemma map (h : InChart x i) (f : R →+* S) : InChart (x.map f) i :=
  fun k _ => @h (Sp.map f k) trivial

lemma normVec_def (h : InChart x i) (j : ι) :
    normVec i x j = Sp.global.symm (x.hom.appLE _ _ h (ratio i j)) :=
  OAI.dite_eq_left h

lemma normVec_self (h : InChart x i) : normVec i x i = 1 := by
  rw [h.normVec_def, ratio_self, map_one, map_one]

lemma normVec_eq_eval [IsLocalRing R] (h : InChart x i) (j : ι) :
    normVec i x j = x.eval ((PSpace ι).rawOf _ (ratio i j)) := by
  rw [x.eval_rawOf_appLE _ h, h.normVec_def]

lemma normVec_map (h : InChart x i) (f : R →+* S) (j : ι) :
    normVec i (x.map f) j = f (normVec i x j) := by
  rw [(h.map f).normVec_def, h.normVec_def]
  unfold Scheme.pt.map
  dsimp only
  rw [← (Sp.map f).appLE_appTop_apply _ _ h]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)) _


lemma ext (h : InChart x i) (h' : InChart y i)
    (e : ∀ j, normVec i x j = normVec i y j) : x = y := by
  apply Scheme.pt.ext
  refine hom_ext_chart i h h' (fun j _ => Sp.global.symm.injective ?_)
  rw [← h.normVec_def, ← h'.normVec_def, e]

end InChart

/-! ## Local tests and transitions -/

private lemma local_eq {a b : R}
    (h : ∀ {T : Type} [CommRing T] [IsLocalRing T] (f : R →+* T), f a = f b) :
    a = b :=
  Sp.raw_injective (funext fun _ => h _)

private lemma local_chart
    (h : ∀ {T : Type} [CommRing T] [IsLocalRing T] (f : R →+* T), InChart (x.map f) i) :
    InChart x i := by

  intro k _
  have hh := inChart_iff.mp (h ((Sp R).ptOs k).toRingHom)
  rw [← x.pt_hom, Sp.pt_toRingHom, Scheme.pt.support_pt, Scheme.pt.support_ptOs] at hh
  exact hh

namespace InChart

private lemma evalOs_formula [IsLocalRing R] (h : InChart x i) (j : ι) :
    normVec i x j =
      x.evalOs ((PSpace ι).germOs _ _ (inChart_iff.mp h) (ratio i j)) := by
  rw [h.normVec_eq_eval, x.eval_def, (PSpace ι).rawOf_apply _ (inChart_iff.mp h)]

private lemma unit_local [IsLocalRing R] (h : InChart x i) (j : ι) :
    IsUnit (normVec i x j) ↔ InChart x j := by
  rw [h.evalOs_formula, isUnit_map_iff, inChart_iff (i := j)]
  exact isUnit_germ_ratio ..

private lemma mul_local [IsLocalRing R] (h : InChart x i) (h' : InChart x j) (k : ι) :
    normVec i x j * normVec j x k = normVec i x k := by
  rw [h.evalOs_formula, h'.evalOs_formula, h.evalOs_formula, ← map_mul]
  exact congrArg x.evalOs (germ_ratio_mul ..)

lemma normVec_mul (h : InChart x i) (h' : InChart x j) (k : ι) :
    normVec i x j * normVec j x k = normVec i x k := by
  apply local_eq
  intro T _ _ f
  rw [map_mul, ← h.normVec_map, ← h'.normVec_map, ← h.normVec_map]
  exact (h.map f).mul_local (h'.map f) _


lemma isUnit_normVec_iff (h : InChart x i) (j : ι) :
    IsUnit (normVec i x j) ↔ InChart x j := by
  constructor
  · intro hu
    apply local_chart
    intro T _ _ f
    rw [← (h.map f).unit_local, h.normVec_map]
    exact hu.map _
  · intro hj
    exact isUnit_iff_exists_inv.mpr ⟨_, (h.normVec_mul hj _).trans h.normVec_self⟩

end InChart

/-! ## Unimodular vectors and representation -/

variable {v w : ι → R}

lemma unimod_of_isUnit (h : IsUnit (v i)) : Unimod v :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self i)) h

lemma Unimod.exists_isUnit [IsLocalRing R] (h : Unimod v) : ∃ i, IsUnit (v i) := by
  by_contra! hh
  have e : Ideal.span (Set.range v) ≤ IsLocalRing.maximalIdeal R :=
    Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hh i)
  rw [h] at e
  exact Ideal.IsPrime.ne_top inferInstance (top_unique e)

lemma Unimod.map (h : Unimod v) (f : R →+* S) : Unimod (f ∘ v) := by
  rw [Unimod, Set.range_comp, ← Ideal.map_span, h, Ideal.map_top]


lemma Unimod.unit_smul (h : Unimod v) (u : Rˣ) : Unimod (u • v) := by
  apply top_unique
  rw [← h]
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have e : (u • v) i ∈ Ideal.span (Set.range (u • v)) :=
    Ideal.subset_span (Set.mem_range_self i)
  have := Ideal.mul_mem_left _ (↑(u⁻¹) : R) e
  change ↑(u⁻¹) * (u * v i) ∈ _ at this
  rwa [← mul_assoc, Units.inv_mul, one_mul] at this

lemma Unimod.exists_coeff (h : Unimod v) :
    ∃ (s : Finset ι) (c : ι → R), ∑ i ∈ s, c i * v i = 1 := by
  have h1 : 1 ∈ Ideal.span (Set.range v) := h ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := R)).mp h1
  exact ⟨c.support, c, hc⟩

lemma Unimod.isUnit_factor (h : Unimod v) (a : R) (h' : ∀ i, v i = a * w i) :
    IsUnit a := by
  obtain ⟨s, c, hc⟩ := h.exists_coeff
  apply isUnit_iff_exists_inv.mpr
  refine ⟨∑ i ∈ s, c i * w i, ?_⟩
  rw [Finset.mul_sum, ← hc]
  exact Finset.sum_congr rfl fun i _ => by rw [h', mul_left_comm]


lemma Unimod.exists_unit_smul (hv : Unimod v) (hw : Unimod w)
    (h : ∀ i j, v i * w j = v j * w i) : ∃ u : Rˣ, u • v = w := by
  obtain ⟨s, c, hc⟩ := hv.exists_coeff
  let a := ∑ i ∈ s, c i * w i
  have e (j) : w j = a * v j := calc
    _ = (∑ i ∈ s, c i * v i) * w j := by rw [hc, one_mul]
    _ = _ := by
      dsimp only [a]
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mul_assoc, h, mul_comm (v j), mul_assoc]
  exact ⟨(hw.isUnit_factor a e).unit, funext fun j => (e j).symm⟩

namespace Rep

lemma map (h : Rep x v) (f : R →+* S) : Rep (x.map f) (f ∘ v) := by
  refine ⟨h.unimod.map _, ?_⟩
  intro T _ _ g i
  rw [Scheme.pt.map_map]
  exact h.on_chart (g.comp f) i


lemma mul_normVec (h : Rep x v) (hi : InChart x i) (j : ι) :
    v i * normVec i x j = v j := by
  apply local_eq
  intro T _ _ f
  rw [map_mul, ← hi.normVec_map]
  exact h.on_chart f i (hi.map f) j

lemma inChart_iff (h : Rep x v) : InChart x i ↔ IsUnit (v i) := by
  constructor
  · exact fun hi => h.unimod.isUnit_factor _ (fun _ => (h.mul_normVec hi _).symm)
  · intro hi
    apply local_chart
    intro T _ _ f
    obtain ⟨j, hj⟩ := exists_inChart (x.map f)
    rw [← hj.isUnit_normVec_iff]
    have hu := hi.map f
    rw [← h.on_chart f j hj i] at hu
    exact isUnit_of_mul_isUnit_right hu

lemma unit_smul (h : Rep x v) (u : Rˣ) : Rep x (u • v) := by
  refine ⟨h.unimod.unit_smul _, ?_⟩
  intro T _ _ f i hi j
  change f (u * v i) * _ = f (u * v j)
  rw [map_mul, mul_assoc, h.on_chart f i hi, map_mul]

lemma cross (h : Rep x v) (k : Rep x w) (i j : ι) : v i * w j = v j * w i := by
  apply local_eq
  intro T _ _ f
  obtain ⟨a, ha⟩ := exists_inChart (x.map f)
  rw [map_mul, map_mul, ← h.on_chart f a ha i, ← h.on_chart f a ha j,
    ← k.on_chart f a ha i, ← k.on_chart f a ha j]
  ac_rfl


lemma exists_unit_smul (h : Rep x v) (k : Rep x w) : ∃ u : Rˣ, u • v = w :=
  h.unimod.exists_unit_smul k.unimod (h.cross k)

lemma unique (h : Rep x v) (k : Rep y v) : x = y := by
  apply Scheme.pt.ext_local
  intro T _ _ f
  obtain ⟨a, ha⟩ := exists_inChart (x.map f)
  have hu : IsUnit (f (v a)) := (h.map f).inChart_iff.mp ha
  have hy := (k.map f).inChart_iff.mpr hu
  exact ha.ext hy (fun i => hu.mul_right_inj.mp
    ((h.on_chart f a ha i).trans (k.on_chart f a hy i).symm))

lemma eq_iff (h : Rep x v) (k : Rep y w) :
    x = y ↔ ∃ u : Rˣ, u • v = w := by
  constructor
  · rintro rfl
    exact h.exists_unit_smul k
  · rintro ⟨u, rfl⟩
    exact (h.unit_smul u).unique k

lemma eq_iff_cross (h : Rep x v) (k : Rep y w) :
    x = y ↔ ∀ i j, v i * w j = v j * w i := by
  constructor
  · rintro rfl; exact h.cross k
  · exact fun hh => (h.eq_iff k).mpr (h.unimod.exists_unit_smul k.unimod hh)

end Rep

lemma InChart.rep (hi : InChart x i) : Rep x (normVec i x) := by
  refine ⟨unimod_of_isUnit (i := i) (by rw [hi.normVec_self]; exact isUnit_one), ?_⟩
  intro T _ _ f j hj k
  rw [← hi.normVec_map, ← hi.normVec_map]
  exact (hi.map f).normVec_mul hj k


lemma InChart.rep_iff (hi : InChart x i) :
    Rep x v ↔ IsUnit (v i) ∧ ∀ j, v i * normVec i x j = v j := by
  constructor
  · exact fun h => ⟨h.inChart_iff.mp hi, h.mul_normVec hi⟩
  · rintro ⟨hu, hv⟩
    have e : hu.unit • normVec i x = v := funext hv
    exact e ▸ hi.rep.unit_smul hu.unit

/-! ## Existence -/

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_VectorLine
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsQuasiProjectiveFstSchemeOfFinite _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Points of projective space via line bundles

* `HasCoords` iff the sections evaluate to representative vectors at all local points
* An arbitrary ring point has a representative vector iff O(1) pulls back to a trivial line
* `Rep` corresponds exactly to `HasCoords` for the morphism from Spec
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory

namespace AlgebraicGeometry.PSpace

variable {ι : Type} {T : Scheme.{0}} {f : T ⟶ PSpace ι} {s : ι → T.Raw}

section

variable {R : Type} [CommRing R] [IsLocalRing R]

theorem isUnit_eval_X (x : (PSpace ι).pt R) (i : ι) :
    IsUnit (x.eval (X i)) ↔ InChart x i := by
  rw [x.eval_def, isUnit_map_iff, isUnit_X, inChart_iff]

theorem rep_eval_X (x : (PSpace ι).pt R) :
    Rep x (fun i => x.eval (X i)) := by
  obtain ⟨i, hi⟩ := exists_inChart x
  refine hi.rep_iff.mpr ⟨(isUnit_eval_X x i).mpr hi, fun j => ?_⟩
  rw [hi.normVec_eq_eval]
  rw [← map_mul]
  apply x.eval_congr
  rw [Pi.mul_apply, (PSpace ι).rawOf_apply _ (inChart_iff.mp hi), X_mul_ratio]

theorem HasCoords.rep (h : HasCoords f s) (x : T.pt R) :
    Rep (f.pt x) (fun i => x.eval (s i)) := by
  obtain ⟨u, hu⟩ := h
  have : (fun i => x.eval (s i)) =
      (Units.map x.eval.toMonoidHom u) • (fun i => (f.pt x).eval (X i)) := by
    funext i
    change x.eval (s i) = x.eval u * (f.pt x).eval (X i)
    rw [x.eval_pt, ← hu, map_mul]
  rw [this]
  exact (rep_eval_X _).unit_smul _

theorem HasCoords.unimod (h : HasCoords f s) (x : T.pt R) :
    Unimod (fun i => x.eval (s i)) :=
  (h.rep x).unimod

end

end AlgebraicGeometry.PSpace
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smoothness and coordinates on schemes: basics

Local algebra of `FPAt`, `SmoothAt`, `Coord`, `EtaleAt`, `Chart`.
Global smoothness (resp. étaleness) iff smoothness
(resp. étaleness) at all points. See also the `eventually` and
`nhds` lemmas for `SmoothAt` and `EtaleAt`; these identify the
former with the usual Zariski-locally-defined smooth/étale loci.

For composition, the scheme morphisms are taken in diagrammatic
order; the sum-type coordinates are listed as in the ring case,
i.e. coordinates pulled back from the base come first.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}

namespace Scheme.Hom

variable {x : X}

variable {X' Y' : Scheme.{u}} {f' : X' ⟶ Y'} {i : X' ⟶ X} {j : Y' ⟶ Y} {x' : X'}

lemma FPAt.baseChange (sq : IsPullback i f' f j) (hf : f.FPAt (i x')) :
    f'.FPAt x' := by
  obtain ⟨U, hx, hU⟩ := hf
  exact ⟨i ⁻¹ᵁ U, hx, MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
    ((isPullback_morphismRestrict i U).paste_vert sq) hU⟩


variable {ι κ : Type*} {z : ι → X.Os x} {t : κ → Y.Os (f x)}

lemma Coord.comp (hf : f.Coord x z) (hg : g.Coord (f x) t) :
    (f ≫ g).Coord x (Sum.elim (f.mapOs x ∘ t) z) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩

lemma Chart.comp (hf : f.Chart x z) (hg : g.Chart (f x) t) :
    (f ≫ g).Chart x (Sum.elim (f.mapOs x ∘ t) z) :=
  ⟨hf.fpAt.comp hg.fpAt, by rw [comp_mapOs]; exact hg.formal.comp hf.formal⟩

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Lift
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smooth coordinates as a lifting property of local points

`Coord.lift` lifts points along nilpotent thickenings of local rings,
with prescribed values for coordinates. `Chart.ext` gives uniqueness.
The converses use the same universe of test local rings as the schemes.

As an application, stability of both `Coord` and `Chart` under base change.
-/

section
noncomputable section

open CategoryTheory Function

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {x : X} {ι : Type*} {z : ι → X.Raw}

open Scheme.pt
variable {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]

lemma Coord.lift (z : ι → X.Raw) (hf : f.Coord x (fun i ↦ z i x))
    {p : B →+* A} (surj : Function.Surjective p) (nilp : IsNilpotent (RingHom.ker p))
    {r : S.pt B} {a : X.pt A} (hx : a.support = x) (hr : r.map p = f.pt a)
    (v : ι → B) (hv : ∀ i, p (v i) = a.eval (z i)) :
    ∃ b : X.pt B, b.map p = a ∧ f.pt b = r ∧ ∀ i, b.eval (z i) = v i := by
  have := IsLocalHom.of_surjective p surj
  have hs : r.support = f x := by rw [← support_map r p, hr, support_pt, hx]
  have hc : p.comp (r.evalOs' _ hs) = (a.evalOs' x hx).comp (f.mapOs x) := by
    apply ptOs_map_injective
    rw [← ptOs_pt_map, ← map_map, ptOs_map_evalOs', ptOs_map_evalOs', hr]
  obtain ⟨b, hp, hb, hz⟩ := hf.formal.lift surj nilp hc v
    (fun i ↦ (hv i).trans (eval_def' a x hx (z i)))
  have hm : ((X.ptOs x).map b).map p = a := by rw [map_map, hp, ptOs_map_evalOs']
  have hs' : ((X.ptOs x).map b).support = x := by rw [← support_map _ p, hm, hx]
  exact ⟨_, hm, by rw [ptOs_pt_map, hb, ptOs_map_evalOs'],
    fun i ↦ (eval_ptOs_map b hs' (z i)).trans (hz i)⟩

lemma pt_ext_of_unramCoord (z : ι → X.Raw)
    (hf : (f.mapOs x).UnramCoord (fun i ↦ z i x))
    {p : B →+* A} [IsLocalHom p] (nilp : IsNilpotent (RingHom.ker p))
    {a b : X.pt B} (hx : a.support = x) (hp : a.map p = b.map p)
    (he : f.pt a = f.pt b) (hz : ∀ i, a.eval (z i) = b.eval (z i)) :
    a = b := by
  have hy : b.support = x := by rw [← support_map b p, ← hp, support_map, hx]
  apply eq_of_evalOs' _ _ x hx hy
  apply hf.ext nilp
  · apply ptOs_map_injective
    rw [← map_map, ptOs_map_evalOs', ← map_map, ptOs_map_evalOs', hp]
  · apply ptOs_map_injective
    rw [← ptOs_pt_map, ptOs_map_evalOs', ← ptOs_pt_map, ptOs_map_evalOs', he]
  · intro i
    simpa only [eval_def' a _ hx, eval_def' b _ hy] using hz i

lemma SmoothAt.lift (hf : f.SmoothAt x)
    {p : B →+* A} (surj : Function.Surjective p) (nilp : IsNilpotent (RingHom.ker p))
    {r : S.pt B} {a : X.pt A} (hx : a.support = x) (hr : r.map p = f.pt a) :
    ∃ b : X.pt B, b.map p = a ∧ f.pt b = r := by
  obtain ⟨b, hb, hb', -⟩ := Coord.lift Empty.elim (coord_empty.mpr hf)
    surj nilp hx hr Empty.elim isEmptyElim
  exact ⟨b, hb, hb'⟩

variable {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {i : X' ⟶ X}
  {j : S' ⟶ S} {x' : X'}

omit [IsLocalRing A] in
private lemma pt_sq (sq : IsPullback i f' f j) (a : X'.pt A) :
    f.pt (i.pt a) = j.pt (f'.pt a) := by
  rw [← pt_comp, ← pt_comp, sq.w]

omit [IsLocalRing A] in
private lemma pt_sq_exists (sq : IsPullback i f' f j) {a : X.pt A} {r : S'.pt A}
    (he : f.pt a = j.pt r) : ∃ b, i.pt b = a ∧ f'.pt b = r :=
  ⟨⟨sq.lift a.hom r.hom (congrArg Scheme.pt.hom he)⟩,
    Scheme.pt.ext (sq.lift_fst ..), Scheme.pt.ext (sq.lift_snd ..)⟩

omit [IsLocalRing A] in
private lemma pt_sq_ext (sq : IsPullback i f' f j) {a b : X'.pt A}
    (he : i.pt a = i.pt b) (he' : f'.pt a = f'.pt b) : a = b :=
  Scheme.pt.ext (sq.hom_ext (congrArg Scheme.pt.hom he) (congrArg Scheme.pt.hom he'))

private lemma extend_raw (w : ι → X.Os x) :
    ∃ z : ι → X.Raw, (fun k ↦ z k x) = w := by
  choose z _ hz using (fun k ↦ X.exists_regAt (w k))
  exact ⟨z, funext hz⟩

lemma Coord.baseChange (sq : IsPullback i f' f j) {w : ι → X.Os (i x')}
    (hf : f.Coord (i x') w) :
    f'.Coord x' (i.mapOs x' ∘ w) := by
  obtain ⟨z, rfl⟩ := extend_raw w
  apply of_lift (fun k ↦ i.rawMap (z k)) (hf.fpAt.baseChange sq)
  intro A B _ _ _ _ p _ surj sq0 r a hx hr v hv
  obtain ⟨b, hp, hb, hz⟩ := hf.lift z surj ⟨2, sq0⟩ (a := i.pt a) (r := j.pt r)
    (show i a.support = _ by rw [hx]) (by rw [pt_sq sq, ← pt_map, hr]) v
    (fun k ↦ by rw [hv, eval_pt])
  obtain ⟨c, hc, hc'⟩ := pt_sq_exists sq hb
  refine ⟨c, pt_sq_ext sq (by rw [pt_map, hc, hp]) (by rw [pt_map, hc', hr]), hc',
    fun k ↦ ?_⟩
  rw [← eval_pt, hc, hz]

lemma unramCoord_baseChange (sq : IsPullback i f' f j) {w : ι → X.Os (i x')}
    (hf : (f.mapOs (i x')).UnramCoord w) :
    (f'.mapOs x').UnramCoord (i.mapOs x' ∘ w) := by
  obtain ⟨z, rfl⟩ := extend_raw w
  apply unramCoord_of_pt_ext (fun k ↦ i.rawMap (z k))
  intro A B _ _ _ _ p _ _ sq0 a b hx hp he hz
  refine pt_sq_ext sq (pt_ext_of_unramCoord z hf ⟨2, sq0⟩ ?_ ?_ ?_ ?_) he
  · rw [support_pt, hx]
  · rw [← pt_map, ← pt_map, hp]
  · rw [pt_sq sq, pt_sq sq, he]
  · intro k; rw [eval_pt, eval_pt, hz]

lemma Chart.baseChange (sq : IsPullback i f' f j) {w : ι → X.Os (i x')}
    (hf : f.Chart (i x') w) :
    f'.Chart x' (i.mapOs x' ∘ w) :=
  chart_iff.mpr ⟨hf.coord.baseChange sq, unramCoord_baseChange sq hf.formal.unramCoord⟩

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_TangentDefs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relative tangent vectors at points of a scheme

See `RingHom.Tangent` for the underlying derivations. Since we model
at a stalk, application to raw functions (`v.raw`) makes sense on the
nose. This is handy for functoriality and changing the point.
-/

section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X Y S T : Scheme.{u}} {k : Type u} [CommRing k] [IsLocalRing k]

variable {f : X ⟶ S} {g : Y ⟶ T} {x : X.pt k} {y : Y.pt k}

namespace Tangent

lemma ext_regAt {v w : f.Tangent x}
    (h : ∀ s, X.RegAt x.support s → v.raw s = w.raw s) : v = w := by
  apply RingHom.Tangent.ext
  intro a
  obtain ⟨s, hs, rfl⟩ := X.exists_regAt a
  exact h s hs

lemma ext_raw {v w : f.Tangent x} (h : ∀ s, v.raw s = w.raw s) : v = w :=
  ext_regAt fun s _ ↦ h s

end Tangent

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Tangent
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.PSpace.prod_lift_rawMap_relX _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.comp_an _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.id_an _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.pt_conj _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tangent vectors and dual-number points of schemes

Also change of coefficients, compatibility with fiber products,
and finite-dimensionality.
-/

section
noncomputable section

open scoped DualNumber

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory Scheme.pt DualNumber

universe u

variable {X S : Scheme.{u}} {k ℓ : Type u} [CommRing k] [CommRing ℓ]
    [IsLocalRing k] [IsLocalRing ℓ]
    {f : X ⟶ S} {x : X.pt k} {y : X.pt ℓ}

namespace Tangent

variable (v : f.Tangent x)

lemma pt_dualPt : f.pt v.dualPt = (f.pt x).map (algebraMap k _) := by
  rw [dualPt, pt_map, pt_ptOs, map_map, RingHom.Tangent.dualHom_comp,
    ← map_map, ← map_map, ← pt_ptOs, ← pt_map _ (X.ptOs _), ptOs_map_evalOs]

lemma eval_dualPt (s : X.Raw) :
    v.dualPt.eval s = (⟨x.eval s, v.raw s⟩ : k[ε]) := by
  rw [eval_def' _ _ v.support_dualPt]
  unfold dualPt
  erw [evalOs'_ptOs_map]
  rfl

lemma dualPt_injective : Function.Injective (dualPt : f.Tangent x → _) :=
  fun _ _ h ↦ RingHom.Tangent.dualHom_injective (ptOs_map_injective x.support h)

lemma exists_dualPt (d : X.pt k[ε]) (hd : d.map (red k) = x)
    (hf : f.pt d = (f.pt x).map (algebraMap k _)) :
    ∃ v : f.Tangent x, v.dualPt = d := by
  have hs : d.support = x.support := by rw [← support_map d (red k), hd]
  have h1 : (red k).comp (d.evalOs' _ hs) = x.evalOs := by
    apply ptOs_map_injective
    rw [← map_map, ptOs_map_evalOs', hd, ptOs_map_evalOs]
  have h2 : (d.evalOs' _ hs).comp (f.mapOs x.support) =
      (algebraMap k _).comp (x.evalOs.comp (f.mapOs x.support)) := by
    apply ptOs_map_injective
    rw [← map_map, ← pt_ptOs, ← pt_map, ptOs_map_evalOs', hf,
      ← map_map, ← map_map, ← pt_ptOs, ← pt_map _ (X.ptOs _), ptOs_map_evalOs]
  obtain ⟨v, hv⟩ := RingHom.Tangent.exists_dualHom _ h1 h2
  exact ⟨v, by rw [dualPt, hv, ptOs_map_evalOs']⟩

lemma zero_dualPt : (0 : f.Tangent x).dualPt = x.map (algebraMap k _) := by
  have hd : (0 : f.Tangent x).dualHom = (algebraMap k _).comp x.evalOs := by
    ext <;> simp
  rw [dualPt, hd, ← map_map, ptOs_map_evalOs]

end Tangent

open scoped TensorProduct

section square

variable {Y T : Scheme.{u}} {g : Y ⟶ T} {w : Y.pt k}

lemma dPt_dualPt (a : X ⟶ Y) (b : S ⟶ T) (h : a ≫ g = f ≫ b)
    (e : a.pt x = w) (v : f.Tangent x) :
    (a.dPt b h e v).dualPt = a.pt v.dualPt := by
  subst w
  apply eq_of_eval _ _ (by rw [Tangent.support_dualPt, support_pt, support_pt,
    Tangent.support_dualPt])
  intro s
  rw [Tangent.eval_dualPt, eval_pt, dPt_raw, eval_pt, Tangent.eval_dualPt]


omit [IsLocalRing k] in
private lemma pb_ext {a : X ⟶ Y} {b : S ⟶ T} (sq : IsPullback a f g b)
    {p q : X.pt k} (h : a.pt p = a.pt q) (h' : f.pt p = f.pt q) : p = q :=
  Scheme.pt.ext (sq.hom_ext (congrArg Scheme.pt.hom h) (congrArg Scheme.pt.hom h'))

omit [IsLocalRing k] in
private lemma pb_dual {a : X ⟶ Y} {b : S ⟶ T} (sq : IsPullback a f g b)
    {p : Y.pt k[ε]} {q : S.pt k[ε]} (hp : p.map (red k) = a.pt x)
    (hq : q.map (red k) = f.pt x) (he : g.pt p = b.pt q) :
    ∃ d : X.pt k[ε], d.map (red k) = x ∧ a.pt d = p ∧ f.pt d = q := by
  let d : X.pt k[ε] := ⟨sq.lift _ _ (congrArg Scheme.pt.hom he)⟩
  have ha : a.pt d = p := Scheme.pt.ext (sq.lift_fst ..)
  have hf : f.pt d = q := Scheme.pt.ext (sq.lift_snd ..)
  exact ⟨d, pb_ext sq (by rw [pt_map, ha, hp]) (by rw [pt_map, hf, hq]), ha, hf⟩

lemma bijective_dPt_of_isPullback {a : X ⟶ Y} {b : S ⟶ T}
    (sq : IsPullback a f g b) (hx : a.pt x = w) :
    Function.Bijective (a.dPt b sq.w hx) := by
  subst w
  constructor
  · intro v t e
    apply Tangent.dualPt_injective
    exact pb_ext sq
      (by simpa only [dPt_dualPt] using congrArg Tangent.dualPt e)
      (by rw [Tangent.pt_dualPt, Tangent.pt_dualPt])
  · intro v
    have hc : (red k).comp (algebraMap k _) = RingHom.id _ :=
      RingHom.ext red_algebraMap
    obtain ⟨d, hd, ha, hf⟩ := pb_dual sq v.map_red_dualPt
      (q := (f.pt x).map (algebraMap k _)) (by rw [map_map, hc, map_id])
      (by rw [Tangent.pt_dualPt, pt_map, ← pt_comp, ← pt_comp, sq.w])
    obtain ⟨w, rfl⟩ := Tangent.exists_dualPt d hd hf
    exact ⟨w, Tangent.dualPt_injective (by rw [dPt_dualPt, ha])⟩

lemma relD_dualPt (a : X ⟶ Y) {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) (v : f.Tangent x) :
    (a.relD h hx v).dualPt = a.pt v.dualPt :=
  dPt_dualPt ..

lemma SmoothAt.surjective_relD {a : X ⟶ Y} {g : Y ⟶ S} (h : a ≫ g = f)
    (hx : a.pt x = w) (ha : a.SmoothAt x.support) :
    Function.Surjective (a.relD h hx) := by
  subst w
  intro v
  obtain ⟨d, hd, he⟩ := ha.lift (p := red k) red_surjective red_nilpotent
    (a := x) rfl v.map_red_dualPt
  have hf : f.pt d = (f.pt x).map (algebraMap k _) := by
    rw [← h, pt_comp, he, Tangent.pt_dualPt, pt_comp]
  obtain ⟨u, rfl⟩ := Tangent.exists_dualPt d hd hf
  exact ⟨u, Tangent.dualPt_injective (by rw [relD_dualPt, he])⟩

lemma vertIncl_injective (a : X ⟶ Y) (g : Y ⟶ S) (h : a ≫ g = f)
    (x : X.pt k) : Function.Injective (a.vertIncl g h x) := fun _ _ e ↦
  Tangent.ext_raw fun s ↦ by
    rw [← vertIncl_raw a g h, e, vertIncl_raw]

lemma exact_vertIncl_relD (a : X ⟶ Y) (g : Y ⟶ S) (h : a ≫ g = f)
    (hx : a.pt x = w) :
    Function.Exact (a.vertIncl g h x) (a.relD h hx) := by
  subst w
  intro v
  constructor
  · intro e
    have hd : a.pt v.dualPt = (a.pt x).map (algebraMap k _) := by
      simpa only [relD_dualPt, Tangent.zero_dualPt] using congrArg Tangent.dualPt e
    obtain ⟨t, ht⟩ := Tangent.exists_dualPt v.dualPt v.map_red_dualPt hd
    exact ⟨t, Tangent.dualPt_injective (by rw [vertIncl, dPt_dualPt, pt_id, ht])⟩
  · rintro ⟨t, rfl⟩
    exact Tangent.ext_raw fun s ↦ by simp

end square

variable {ι : Type*}

lemma tangentEval_apply (z : ι → X.Os x.support) (v : f.Tangent x) (i : ι) :
    f.tangentEval x z v i = v (z i) := rfl

lemma Coord.surjective_tangentEval {z : ι → X.Os x.support}
    (h : f.Coord x.support z) : Function.Surjective (f.tangentEval x z) :=
  h.formal.surjective_evalPi _

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_Separates
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.PSpace.instIsClosedImmersionSegreOfFinite _root_.AlgebraicGeometry.PSpace.isSeparated_absolute _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.AlgebraicGeometry.instIsProjectiveFstSchemeOfFinite _root_.AlgebraicGeometry.instIsQuasiProjectiveFstSchemeOfFinite _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.chartPoly_X _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.PSpace.segre_preimage_chart _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.comp_an _root_.AlgebraicGeometry.SFT.id_an _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Separating tangent vectors by sections

We use a condition `JetSeparatesAt` phrased at field-valued points.
It holds for the coordinate sections of any monomorphism into projective space,
and is stable under some operations like taking degree-d monomials.
-/

section
noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry

variable {T S : Scheme.{0}} {f : T ⟶ S} {x : T}
  {ι κ : Type} {s : ι → T.Raw} {t : κ → T.Raw}

namespace PSpace

open scoped DualNumber


set_option backward.isDefEq.respectTransparency false in
/-- Projective coordinates of a monomorphism separate first-order jets. -/
theorem HasCoords.jetSeparatesAt (f : T ⟶ S) {g : T ⟶ PSpace ι}
    [Mono (prod.lift f g)] (h : HasCoords g s) (x : T) :
    f.JetSeparatesAt x s := by
  intro K _ y hy v a hv
  have e₁ : f.pt v.dualPt = f.pt (0 : f.Tangent y).dualPt :=
    v.pt_dualPt.trans (Scheme.Hom.Tangent.pt_dualPt _).symm
  have e₂ : g.pt v.dualPt = g.pt (0 : f.Tangent y).dualPt := by
    refine ((h.rep _).eq_iff_cross (h.rep _)).mpr fun i j ↦ ?_
    simp only [Scheme.Hom.Tangent.eval_dualPt, hv, Scheme.Hom.Tangent.zero_raw]
    ext <;> simp <;> ring
  have e : v = 0 := by
    apply Scheme.Hom.Tangent.dualPt_injective
    apply Scheme.pt.ext
    rw [← cancel_mono (prod.lift f g), prod.comp_lift, prod.comp_lift]
    exact congrArg₂ prod.lift (congrArg Scheme.pt.hom e₁) (congrArg Scheme.pt.hom e₂)
  obtain ⟨i, hi⟩ := (h.unimod y).exists_isUnit
  refine ⟨e, hi.mul_left_inj.mp ?_⟩
  rw [← hv i, e, Scheme.Hom.Tangent.zero_raw, zero_mul]

end PSpace
end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Affine
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Affine-space coordinates

* `AffineSpace.raw`, `homOfRaw`: universal property in terms of
  globally regular raw functions; `AffineSpace.pt` for points.
* `AffineSpace.chart`: the raw functions on (finite-dimensional)
  affine space are coordinates.
* `coord_iff`, `chart_iff` in `AffineSpace`: relative coordinates
  correspond to a smooth (resp. étale) map to affine space near
  the point.
* `Scheme.Hom.Coord.eventually`, `Chart.eventually`: the condition
  that given regular functions form coordinates is open.
* Affine compatibility: `Sp.forall_coord_map_iff`,
  `Scheme.Hom.forall_coord_iff_affine`, `Coord.exists_affine`.
-/

section
noncomputable section
open CategoryTheory Filter Topology

namespace AlgebraicGeometry

universe u v

variable {n : Type u} {S T X Y : Scheme.{u}}

namespace Scheme.Hom

variable {f : X ⟶ S} {x : X} {ι κ : Type*}

lemma Coord.exists_affineSpace_raw [Finite n] (z : n → X.Raw)
    (h : f.Coord x (fun i ↦ z i x)) (hz : ∀ i, X.RegAt x (z i)) :
    ∃ U : X.Opens, x ∈ U ∧
      ∃ a : U.toScheme ⟶ 𝔸(n; S), Smooth a ∧ a ≫ 𝔸(n; S) ↘ S = U.ι ≫ f ∧
        ∀ i, a.rawMap (AffineSpace.raw S i) = U.ι.rawMap (z i) := by
  obtain ⟨U, hx, hU, hzU⟩ := exists_open_reg (h.eventually z hz) hz
  exact ⟨U, hx, exists_affineSpace_on_of_coord U z hzU hU⟩

lemma Coord.exists_affineSpace [Finite n] {z : n → X.Os x} (h : f.Coord x z) :
    ∃ (U : X.Opens) (hx : x ∈ U) (a : U.toScheme ⟶ 𝔸(n; S)),
      Smooth a ∧ a ≫ 𝔸(n; S) ↘ S = U.ι ≫ f ∧
      ∀ i, a.rawMap (AffineSpace.raw S i) ⟨x, hx⟩ = U.ι.mapOs ⟨x, hx⟩ (z i) := by
  choose t ht et using fun i ↦ X.exists_regAt (z i)
  rw [← funext et] at h ⊢
  obtain ⟨U, hx, a, ha, he, hc⟩ := h.exists_affineSpace_raw t ht
  exact ⟨U, hx, a, ha, he, fun i ↦ congrFun (hc i) _⟩

end Scheme.Hom

end AlgebraicGeometry
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Rdim
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.PSpace.prod_lift_rawMap_relX _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relative dimension at smooth points

Here we relate the (differential) definition of `rdim` to
tangent spaces, and use tangent spaces to compute it.
-/

section

open Module
open scoped TensorProduct KaehlerDifferential

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory

universe u

variable {X S T : Scheme.{u}} {f : X ⟶ S} {g : S ⟶ T} {x : X}
variable {A : Type u} [CommRing A] [IsLocalRing A] {a : X.pt A}

lemma SmoothAt.basis_tangent (h : f.SmoothAt a.support) :
    Nonempty (Basis (Fin (f.rdim a.support)) A (f.Tangent a)) :=
  h.formal.basis_tangent h.fpAt.essFiniteType a.evalOs

lemma SmoothAt.finrank_tangent (h : f.SmoothAt a.support) :
    finrank A (f.Tangent a) = f.rdim a.support :=
  h.formal.finrank_tangent h.fpAt.essFiniteType a.evalOs

lemma EtaleAt.rdim (h : f.EtaleAt x) : f.rdim x = 0 := by
  simpa using ((chart_empty (z := Empty.elim)).mpr h).rdim

private lemma rdim_comp_support (hf : f.SmoothAt a.support) (hg : g.SmoothAt (f a.support)) :
    (f ≫ g).rdim a.support = f.rdim a.support + g.rdim (f a.support) := by
  have hg' : g.SmoothAt (f.pt a).support := by rwa [pt.support_pt]
  obtain ⟨b⟩ := hf.basis_tangent
  obtain ⟨c⟩ := hg'.basis_tangent
  have : Module.Free A (g.Tangent (f.pt a)) := Module.Free.of_basis c
  obtain ⟨l, hl⟩ := Module.projective_lifting_property _ LinearMap.id
    (hf.surjective_relD (g := g) rfl rfl)
  obtain ⟨e, _⟩ := (exact_vertIncl_relD f g rfl rfl).splitSurjectiveEquiv
    (vertIncl_injective f g _ _) ⟨l, hl⟩
  rw [← (hf.comp hg).finrank_tangent, e.finrank_eq, finrank_eq_card_basis (b.prod c)]
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, pt.support_pt]

lemma SmoothAt.rdim_comp (hf : f.SmoothAt x) (hg : g.SmoothAt (f x)) :
    (f ≫ g).rdim x = f.rdim x + g.rdim (f x) := by
  rw [← pt.support_ptOs x] at hf hg ⊢
  exact rdim_comp_support hf hg

lemma rdim_comp (f : X ⟶ S) (g : S ⟶ T) [Smooth f] [Smooth g] (x : X) :
    (f ≫ g).rdim x = f.rdim x + g.rdim (f x) :=
  (f.smoothAt x).rdim_comp (g.smoothAt _)

lemma rdim_of_etale (f : X ⟶ S) [Etale f] (x : X) : f.rdim x = 0 :=
  (f.etaleAt x).rdim

variable {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {i : X' ⟶ X} {j : S' ⟶ S}

lemma SmoothAt.rdim_baseChange (sq : IsPullback i f' f j) {x' : X'}
    (hf : f.SmoothAt (i x')) : f'.rdim x' = f.rdim (i x') := by
  rw [← pt.support_ptOs x'] at hf ⊢
  have hf' := hf.baseChange sq
  rw [← pt.support_pt] at hf ⊢
  rw [← hf'.finrank_tangent, ← hf.finrank_tangent]
  exact (LinearEquiv.ofBijective _ (bijective_dPt_of_isPullback sq rfl)).finrank_eq

end AlgebraicGeometry.Scheme.Hom
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Criterion
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Smooth coordinates, charts and the tangent criterion

* Every partial coordinate system is finite and can be extended to a chart:
  `Coord.finite`, `Coord.exists_chart`. In particular a smooth morphism
  has étale coordinates locally: `SmoothAt.exists_chart`, `SmoothAt.exists_affineSpace`.
  Relative dimension is locally constant.
* At a smooth point, the coordinate property is equivalent to surjectivity
  on tangent spaces, the chart property to bijectivity. Similarly for
  smoothness and étaleness of any morphism between smooth schemes,
  `smoothAt_iff_surjective_relD`, `etaleAt_iff_bijective_relD`.
  These tests work even with points valued in a local ring.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S Y : Scheme.{u}} {f : X ⟶ S} {x : X}
  {ι : Type*} {z : ι → X.Os x}

lemma Coord.finite (h : f.Coord x z) : Finite ι :=
  h.formal.finite h.fpAt.essFiniteType

lemma SmoothAt.eventually_rdim (h : f.SmoothAt x) :
    ∀ᶠ y in 𝓝 x, f.rdim y = f.rdim x := by
  obtain ⟨z, hz, hc⟩ := h.exists_chart_raw
  exact (hc.eventually z hz).mono fun y hy => hy.rdim.trans (Nat.card_fin _)

lemma isLocallyConstant_rdim (f : X ⟶ S) [Smooth f] :
    IsLocallyConstant f.rdim :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x => (f.smoothAt x).eventually_rdim

variable {A K : Type u} [CommRing A] [IsLocalRing A] [Field K]

lemma coord_iff_surjective_tangentEval (x : X.pt A) (h : f.SmoothAt x.support)
    (z : ι → X.Os x.support) :
    f.Coord x.support z ↔ Function.Surjective (f.tangentEval x z) :=
  ⟨Coord.surjective_tangentEval, fun surj => ⟨h.fpAt,
    (RingHom.formalCoord_iff_surjective_evalPi h.formal h.fpAt.essFiniteType x.evalOs).mpr surj⟩⟩

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_SNCBasic
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic properties of relative strict normal crossings

Local predicate `f.SNCAt x D`, stability and locality of `f.SNC D`.
Includes an affine criterion, Cartier property and a basic spreading-out lemma.
-/

section
noncomputable section

open CategoryTheory Filter Topology
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme.Hom

open IdealSheafData

universe u

variable {X Y S T : Scheme.{u}} {ι κ : Type*}

variable {f : X ⟶ S} {x : X} {D : ι → X.IdealSheafData}

lemma sncAt_empty [IsEmpty ι] : f.SNCAt x D ↔ f.SmoothAt x :=
  ⟨SNCAt.smoothAt, fun h ↦
    ⟨inferInstance, isEmptyElim, isEmptyElim, coord_empty.mpr h, isEmptyElim⟩⟩

lemma snc_empty [IsEmpty ι] : f.SNC D ↔ Smooth f := by
  simp only [snc_iff, sncAt_empty, smooth_iff_forall_smoothAt]

variable {E : κ → X.IdealSheafData}

lemma SNCAt.exists_raw (h : f.SNCAt x D) :
    ∃ z : active x D → X.Raw,
      ∀ᶠ y in 𝓝 x, f.Coord y (fun i ↦ z i y) ∧
        (∀ i : active x D, X.RegAt y (z i) ∧ (D i).stalk y = Ideal.span {z i y}) ∧
        (∀ i, y ∈ (D i).support → x ∈ (D i).support) := by
  have := h.finite
  obtain ⟨t, hc, ht⟩ := h.coord
  choose z hz ez using fun i ↦ X.exists_regAt (t i)
  rw [← funext ez] at hc ht
  refine ⟨z, ?_⟩
  rw [eventually_and, eventually_and, eventually_all, eventually_all]
  refine ⟨hc.eventually z hz, fun i ↦ (hz i).eventually.and
    ((h.fgAt i).eventually_eq (fgAt_span_singleton (hz i)) (ht i)), fun i ↦ ?_⟩
  by_cases hx : x ∈ (D i).support
  · exact .of_forall fun _ _ ↦ hx
  · exact mem_of_superset ((D i).support.isClosed.isOpen_compl.mem_nhds hx)
      fun _ hy hy' ↦ (hy hy').elim

lemma SNCAt.eventually (h : f.SNCAt x D) : ∀ᶠ y in 𝓝 x, f.SNCAt y D := by
  have := h.finite
  obtain ⟨z, hz⟩ := h.exists_raw
  have hg := eventually_all.mpr fun i ↦ (h.fgAt i).eventually
  filter_upwards [hz, hg] with y hy hf
  let e (i : active y D) : active x D := ⟨i, hy.2.2 i i.property⟩
  exact of_coord (fun i ↦ hf i) hy.1 (e := e)
    (fun _ _ hij ↦ Subtype.ext (congrArg (fun i : active x D ↦ i.val) hij)) fun i ↦ (hy.2.1 (e i)).2

lemma isOpen_sncAt : IsOpen {x | f.SNCAt x D} :=
  isOpen_iff_mem_nhds.mpr fun _ ↦ SNCAt.eventually

variable {g : S ⟶ T}

variable {i : Y ⟶ X} {p : Y ⟶ T} {y : Y}

variable {j : T ⟶ S}

lemma SNCAt.baseChange (sq : IsPullback i p f j) (h : f.SNCAt (i y) D) :
    p.SNCAt y (fun k ↦ (D k).comap i) :=
  h.comap_of_coord fun _ hc ↦ hc.baseChange sq

lemma SNC.baseChange (sq : IsPullback i p f j) (h : f.SNC D) :
    p.SNC (fun k ↦ (D k).comap i) :=
  have := h.finite
  snc_iff.mpr fun y ↦ (h.sncAt (i y)).baseChange sq

variable {B : κ → S.IdealSheafData}

section spread

/-! Descent through morphisms inducing isomorphisms on stalks,
for spreading out the SNC property. -/

open Scheme.pt

variable {A : Type u} [CommRing A] [IsLocalRing A]

lemma bijective_mapOs_flat (f : X ⟶ S) [Flat f] [SurjectiveOnStalks f] (x : X) :
    Function.Bijective (f.mapOs x) :=
  ⟨(f.faithfullyFlat_mapOs x).injective, SurjectiveOnStalks.stalkMap_surjective f x⟩

end spread

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_Slice
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.PSpace.prod_lift_rawMap_relX _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.comp_an _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.id_an _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.AlgebraicGeometry.Sp.pt_conj _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Adding a transverse slice

A pointwise criterion for a divisor to be transverse to an SNC divisor.
-/

section
noncomputable section

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry.Scheme.Hom

open IdealSheafData

variable {X S : Scheme.{0}} {f : X ⟶ S} {x : X} {ι : Type}
  {D : ι → X.IdealSheafData} {I : X.IdealSheafData}

theorem SNCAt.option_of_inactive (h : f.SNCAt x D) (hI : x ∉ I.support) :
    f.SNCAt x (Option.elim · I D) := by
  have := h.finite
  let e : active x (Option.elim · I D) → ι
    | ⟨none, hi⟩ => (hI hi).elim
    | ⟨some i, _⟩ => i
  have he (i) : some (e i) = i.val := by
    obtain ⟨_ | _, h⟩ := i
    · exact (hI h).elim
    · rfl
  refine h.of_eventually_eq (e := e) (fun i j hij => Subtype.ext ?_) (fun i => ?_)
  · rw [← he i, ← he j, hij]
  · rw [← he i]
    exact .of_forall fun _ => rfl

theorem SNCAt.option (h : f.SNCAt x D) (hI : FGAt x I.stalk)
    {u : X.Os x} (e : I.stalk x = Ideal.span {u}) (hu : f.SliceAt x D u) :
    f.SNCAt x (Option.elim · I D) := by
  obtain hu | ⟨z, hc, hz⟩ := hu
  · exact h.option_of_inactive ((mem_support_iff_stalk_ne_top I).not.mpr
      (not_ne_iff.mpr (e.trans (Ideal.span_singleton_eq_top.mpr hu))))
  have := h.finite
  let a : active x (Option.elim · I D) → Option (active x D)
    | ⟨none, _⟩ => none
    | ⟨some i, hi⟩ => some ⟨i, hi⟩
  have ha (i) : (a i).map Subtype.val = i.val := by obtain ⟨_ | _, _⟩ := i <;> rfl
  refine SNCAt.of_coord ?_ hc (e := a) ?_ ?_
  · rintro ⟨_ | i, _⟩
    · exact hI
    · exact h.fgAt i
  · intro i j hij
    exact Subtype.ext (by rw [← ha, ← ha, hij])
  · rintro ⟨_ | i, hi⟩
    · exact e
    · exact hz ⟨i, hi⟩

theorem Coord.option_of_tangent {K : Type} [Field K] {p : X.pt K}
    {z : ι → X.Os p.support} {u : X.Os p.support} (h : f.Coord p.support z)
    (v : f.Tangent p) (hv : ∀ i, v (z i) = 0) (hu : v u ≠ 0) :
    f.Coord p.support (Option.elim · u z) := by
  refine (coord_iff_surjective_tangentEval p h.smoothAt _).mpr fun t => ?_
  obtain ⟨w, hw⟩ := h.surjective_tangentEval (t ∘ some)
  refine ⟨w + ((t none - w u) / v u) • v, ?_⟩
  funext i
  rw [tangentEval_apply, RingHom.Tangent.add_apply, RingHom.Tangent.smul_apply]
  obtain _ | i := i
  · simp [div_mul_cancel₀ _ hu]
  · simpa [tangentEval_apply, hv] using congrFun hw i

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_Incidence
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.comp_an _root_.AlgebraicGeometry.SFT.id_an _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.pt_conj _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bertini incidence estimate

At a point over the parameter space, failure of transversality gives
many independent vanishing coordinates. These are
* coordinates cutting out the active boundary divisors,
* the total section,
* partial derivatives of the section along coordinates on the stratum.

The latter two groups form part of a coordinate chart relative to
the original scheme, because they are affine-linear equations in the
parameters whose linear parts have full rank by first-jet separation.
-/

section
noncomputable section

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry.Scheme.Hom

variable {X S U P : Scheme.{0}} {f : X ⟶ S} {g : P ⟶ S}
  {q : U ⟶ X} {r : U ⟶ P}
  {K : Type} [Field K] {ι κ : Type} [Fintype ι]

theorem SmoothAt.coord_of_tangent_indep (x : X.pt K) (h : f.SmoothAt x.support)
    (z : ι → X.Os x.support)
    (hz : ∀ c : ι → K, (∀ v : f.Tangent x, ∑ i, c i * v (z i) = 0) → c = 0) :
    f.Coord x.support z := by
  classical
  rw [coord_iff_surjective_tangentEval x h, ← LinearMap.dualMap_injective_iff,
    ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro d hd
  obtain ⟨c, rfl⟩ := (dotProductEquiv K ι).surjective d
  rw [hz c, map_zero]
  exact fun v => DFunLike.congr_fun hd v

namespace Incidence

private theorem coord_lin (y : U.pt K) {c : ι → U.Os y.support} [Fintype κ]
    (hc : q.Coord y.support c)
    (b : κ → X.Os (q y.support)) (s : κ → ι → X.Os (q y.support))
    (hs : ∀ d : κ → K, (∀ i, ∑ j, d j * (q.pt y).evalOs (s j i) = 0) → d = 0) :
    q.Coord y.support (fun j => lin q c (b j) (s j)) := by
  classical
  refine hc.smoothAt.coord_of_tangent_indep y _ fun d hd => hs d fun i => ?_
  obtain ⟨v, hv⟩ := hc.surjective_tangentEval (fun k => if k = i then 1 else 0)
  have hv' (k) : v (c k) = if k = i then 1 else 0 := congrFun hv k
  simpa [lin, RingHom.Tangent.leibniz, hv', mul_ite, Scheme.pt.evalOs_pt] using! hd v

omit [Fintype ι] in
private theorem indep (x : X.pt K) {s : ι → X.Raw} (h : f.JetSeparatesAt x.support s)
    [Fintype κ] [DecidableEq κ]
    (D : κ → (f.mapOs x.support).Tangent (RingHom.id _)) (t : κ → X.Os x.support)
    (hD : ∀ i j, D i (t j) = if j = i then 1 else 0)
    (d : Option κ → K)
    (hd : ∀ i, ∑ j, d j * x.evalOs (j.elim (s i x.support) (fun k => D k (s i x.support))) = 0) :
    d = 0 := by
  let v : f.Tangent x := ∑ j, d (some j) • RingHom.Tangent.map x.evalOs (D j)
  obtain ⟨hv, e⟩ := h x rfl v (-d none) fun i => by
    specialize hd i
    rw [Fintype.sum_option] at hd
    rw [neg_mul, eq_neg_iff_add_eq_zero, add_comm]
    simpa [v, Tangent.raw, Scheme.pt.eval_def] using hd
  funext i
  obtain _ | i := i
  · exact neg_eq_zero.mp e
  · have e' : v (t i) = 0 := by rw [hv]; rfl
    simpa [v, hD, apply_ite, mul_ite] using e'

private theorem deriv_lin (sq : IsPullback q r f g) (y : U.pt K)
    (a : ι → P.Os (r y.support))
    (b : X.Os (q y.support)) (s : ι → X.Os (q y.support))
    (D : (f.mapOs (q y.support)).Tangent (RingHom.id _)) :
    ∃ v : r.Tangent y,
      (∀ z, v (q.mapOs y.support z) = y.evalOs (q.mapOs _ (D z))) ∧
      v (lin q (r.mapOs y.support ∘ a) b s) =
        y.evalOs (lin q (r.mapOs y.support ∘ a) (D b) (D ∘ s)) := by
  obtain ⟨v, hv⟩ := (bijective_dPt_of_isPullback sq (x := y) rfl).2
    (toTangent (q.pt y) D)
  have hv' (z) : v (q.mapOs y.support z) = y.evalOs (q.mapOs _ (D z)) := by
    have e : v (q.mapOs y.support z) = (q.pt y).evalOs (D z) := DFunLike.congr_fun hv z
    rw [e, Scheme.pt.evalOs_pt]
    rfl
  exact ⟨v, hv', by simp [lin, RingHom.Tangent.leibniz, hv']⟩

private theorem bad (sq : IsPullback q r f g) (y : U.pt K)
    {a : ι → P.Os (r y.support)} (ha : g.Coord _ a)
    (b : X.Os (q y.support)) (s : ι → X.Raw)
    (hs : f.JetSeparatesAt (q y.support) s)
    {z : κ → X.Os (q y.support)} (hz : f.Coord _ z) (hz' : ∀ i, z i ∈ maximalIdeal _)
    (w : U.Os y.support)
    (hw : lin q (r.mapOs _ ∘ a) b (fun i => s i (q y.support)) = w)
    (hw₀ : y.evalOs w = 0)
    (hw₁ : ∀ v : r.Tangent y, (∀ i, v (q.mapOs _ (z i)) = 0) → v w = 0) :
    Cuts (q ≫ f) y.support (f.rdim (q y.support) + 1) := by
  classical
  have := hz.finite
  obtain ⟨t, ht⟩ := hz.exists_chart
  let J := Fin (f.rdim (q y.support) - Nat.card κ)
  choose D hD using fun j : J => ht.coord.formal.surjective_evalPi (RingHom.id _)
    (Sum.elim (fun _ => 0) (fun i => if i = j then 1 else 0))
  let A (j : Option J) u := j.elim u (fun k => D k u)
  let van (j : Option J) := lin q (r.mapOs _ ∘ a) (A j b) (fun i => A j (s i (q y.support)))
  have hc : q.Coord _ van := coord_lin y (ha.baseChange sq.flip) _ _
    (indep (q.pt y) hs D t (fun i j => congrFun (hD i) (.inr j)))
  refine ⟨_, _, ?_, hc.comp hz, ?_⟩
  · have : Nat.card (Option J) = Nat.card J + 1 := by
      simp [Nat.card_eq_fintype_card]
    rw [Nat.card_sum, this, ht.rdim, Nat.card_sum, add_assoc]
  · rintro (i | j)
    · exact fun hi => hz' i ((isUnit_map_iff _ _).mp hi)
    · suffices e : y.evalOs (van j) = 0 from fun hj => (hj.map y.evalOs).ne_zero e
      obtain _ | j := j
      · exact (congrArg y.evalOs hw).trans hw₀
      obtain ⟨v, hv, e⟩ := deriv_lin sq y a b (fun i => s i (q y.support)) (D j)
      rw [hw] at e
      refine e.symm.trans (hw₁ v fun i => ?_)
      rw [hv, show D j (z i) = 0 from congrFun (hD j) (.inl i), map_zero, map_zero]

open IdealSheafData

private theorem bad_sliceAt' (sq : IsPullback q r f g) (y : U.pt K)
    {D : κ → X.IdealSheafData} (h : f.SNCAt (q y.support) D)
    {a : ι → P.Raw} (ha : g.Coord (r y.support) (fun i => a i (r y.support)))
    (b : X.Raw) {s : ι → X.Raw} (hs : f.JetSeparatesAt (q y.support) s)
    (hn : ¬ r.SliceAt y.support (fun i => (D i).comap q)
      ((q.rawMap b + ∑ i, r.rawMap (a i) * q.rawMap (s i)) y.support)) :
    Cuts (q ≫ f) y.support (f.rdim (q y.support) + 1) := by
  generalize hw : (q.rawMap b + ∑ i, r.rawMap (a i) * q.rawMap (s i)) y.support = w at hn
  obtain ⟨z, hc, hz⟩ := h.coord
  refine bad sq y ha (b _) s hs hc ?_ w ?_ ?_ ?_
  · intro i hunit
    exact (mem_support_iff_stalk_ne_top _).mp i.property
      ((hz i).trans (Ideal.span_singleton_eq_top.mpr hunit))
  · rw [← hw, Pi.add_apply, Finset.sum_apply]; rfl
  · by_contra h'
    exact hn (.inl ((isUnit_map_iff _ _).mp (isUnit_iff_ne_zero.mpr h')))
  · intro v hv
    by_contra h'
    let e := activeComap q y.support D
    refine hn (.inr ⟨_, ((hc.baseChange sq).reindex e).option_of_tangent v
      (fun i => hv _) h', fun i => ?_⟩)
    have hi : (D i).stalk _ = _ := hz (e i)
    rw [stalk_comap, hi, Ideal.map_span, Set.image_singleton]; rfl

theorem bad_sliceAt (sq : IsPullback q r f g) {y : U}
    {D : κ → X.IdealSheafData} (h : f.SNCAt (q y) D)
    {a : ι → P.Raw} (ha : g.Coord (r y) (fun i => a i (r y)))
    (b : X.Raw) {s : ι → X.Raw} (hs : f.JetSeparatesAt (q y) s)
    (hn : ¬ r.SliceAt y (fun i => (D i).comap q)
      ((q.rawMap b + ∑ i, r.rawMap (a i) * q.rawMap (s i)) y)) :
    Cuts (q ≫ f) y (f.rdim (q y) + 1) := by
  obtain ⟨k, _, p, rfl⟩ : ∃ (k : Type) (_ : Field k) (p : U.pt k), p.support = y :=
    ⟨_, _, (U.ptOs y).map (IsLocalRing.residue _),
      by rw [Scheme.pt.support_map, Scheme.pt.support_ptOs]⟩
  exact bad_sliceAt' sq p h ha b hs hn

end Incidence
end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Closed
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Closed immersions and smooth coordinates

A closed immersion between smooth schemes is locally cut out by coordinates;
the number of these is the relative codimension computed from `rdim`.
Any generating family of this size is again a coordinate system.

In particular `f.SmoothIdeal I` is equivalent to smoothness of the
associated closed subscheme together with smoothness of the ambient at all
points on the support.

Also, finite presentation for a closed immersion is equivalent to FG
for the ideal.
-/

section
noncomputable section

open CategoryTheory Topology
namespace AlgebraicGeometry.Scheme

universe u

variable {Z X S : Scheme.{u}} {f : X ⟶ S}

namespace Hom

variable {i : Z ⟶ X} [IsClosedImmersion i] {z : Z}
    {ι κ : Type*} {t : ι → X.Os (i z)} {s : κ → X.Os (i z)}

lemma Coord.rdim_closed (h : f.Coord (i z) t)
    (hk : i.ker.stalk (i z) = Ideal.span (Set.range t)) :
    f.rdim (i z) = (i ≫ f).rdim z + Nat.card ι := by
  rw [rdim,rdim,comp_mapOs]
  exact h.formal.rdim_quotient h.fpAt.essFiniteType (i.stalkMap_surjective z) (by rwa [← stalk_ker])

end Hom

variable {ι κ : Type*} {x : X}

namespace Hom
open IdealSheafData

variable {D : ι → X.IdealSheafData} {i : Z ⟶ X} [IsClosedImmersion i] {z : Z}

lemma SNCAt.rdim_stratum_range (h : f.SNCAt (i z) D)
    {e : κ → ι} (he : Function.Injective e) (hk : i.ker = ⨆ j, D (e j)) :
    f.rdim (i z) = (i ≫ f).rdim z + Nat.card κ := by
  obtain ⟨_, hc, -, he⟩ := h.exists_coord_range he (hk ▸ mem_support_image)
  exact hc.rdim_closed (by rwa [hk])

end Hom
end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Regular
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regular local rings: parameters, domains and quotients

`IsLocalRing.embeddingDim` is embedding dimension, the dimension of
`CotangentSpace`. `Ideal.cotangentImage` is the image of an ideal in
this vector space. Its dimension counts the independent linear
constraints on tangent vectors; for a quotient of a Noetherian local ring
it is exactly the drop in embedding dimension.

* A quotient of a regular local ring by equations independent in m/m²
  is regular of the predicted dimension.
* `IsRegularLocalRing.isDomain`.
* A regular quotient of a regular local ring is cut out by
  equations independent in m/m².
-/

section
noncomputable section

open IsLocalRing

section
variable {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
variable {ι : Type*}

namespace Ideal

lemma mem_cotangentImage {I : Ideal R} {v : CotangentSpace R} :
    v ∈ I.cotangentImage ↔ ∃ x : maximalIdeal R, x.val ∈ I ∧ jet R x = v := by
  rw [← Submodule.restrictScalars_mem R, restrictScalars_cotangentImage]
  rfl

end Ideal

end

namespace IsRegularLocalRing

variable (R : Type*) [CommRing R] [IsRegularLocalRing R]

variable {R} {S : Type*} [CommRing S] [IsRegularLocalRing S]

lemma injective_of_embeddingDim_le (f : R →+* S) (hf : Function.Surjective f)
    (h : embeddingDim R ≤ embeddingDim S) :
    Function.Injective f := by
  refine (injective_iff_map_eq_zero f).mpr fun x hx => ?_
  by_contra hne
  have := isDomain R
  have g := ringKrullDim_succ_le_of_surjective f hf (mem_nonZeroDivisors_iff_ne_zero.mpr hne) hx
  rw [dim_eq, dim_eq] at g
  have : embeddingDim S + 1 ≤ embeddingDim R := by exact_mod_cast g
  omega

lemma ker_eq_span {ι : Type*} [Finite ι] (f : R →+* S) (hf : Function.Surjective f)
    (x : ι → maximalIdeal R) (hx : ∀ i, f (x i) = 0)
    (hli : LinearIndependent (ResidueField R) (fun i => jet R (x i)))
    (hc : Nat.card ι = (RingHom.ker f).cotangentRank) :
    RingHom.ker f = Ideal.span (Set.range fun i => (x i).val) := by
  let J := Ideal.span (Set.range fun i => (x i).val)
  have hle : J ≤ RingHom.ker f := Ideal.span_le.mpr (Set.range_subset_iff.mpr hx)
  have : IsRegularLocalRing (R ⧸ J) := quotient_span x hli
  let g := Ideal.Quotient.lift J f hle
  have hg : Function.Surjective g := by
    rintro y
    obtain ⟨a,rfl⟩ := hf y
    exact ⟨Ideal.Quotient.mk J a,rfl⟩
  let := Fintype.ofFinite ι
  have hd : embeddingDim (R ⧸ J) = embeddingDim S := by
    have e : J.cotangentRank = (RingHom.ker f).cotangentRank := by
      rw [Ideal.cotangentRank, Ideal.cotangentImage_span_range, finrank_span_eq_card hli,
        ← Nat.card_eq_fintype_card, hc]
    have h₁ := embeddingDim_eq f hf
    have h₂ := embeddingDim_quotient J
    omega
  refine le_antisymm (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mp ?_) hle
  exact injective_of_embeddingDim_le g hg hd.le (ha.trans (map_zero g).symm)

end IsRegularLocalRing

namespace IsLocalRing

variable {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

lemma height_map_eq_add [IsNoetherianRing R] [IsNoetherianRing S] [Algebra R S]
    [Algebra.HasGoingDown R S] [h : IsLocalHom (algebraMap R S)]
    [IsLocalRing (S ⧸ (maximalIdeal R).map (algebraMap R S))] :
    (maximalIdeal S).height = (maximalIdeal R).height +
      (maximalIdeal (S ⧸ (maximalIdeal R).map (algebraMap R S))).height := by
  have : (maximalIdeal S).LiesOver (maximalIdeal R) :=
    ⟨Eq.symm (((local_hom_TFAE (algebraMap R S)).out (1-1) (5-1)).mp h)⟩
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal R) (maximalIdeal S)]
  let q := Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S))
  have he := ((local_hom_TFAE q).out (1-1) (5-1)).mp
    (IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective)
  rw [← he, Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective]

end IsLocalRing
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_RegularSmooth
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Smoothness, dimension and regularity over fields

For essentially finite type local rings over a field: formally smooth
implies regular; converse if residual extension formally smooth, e.g.
over a perfect field. Also `rdim = d + t`, with d the Krull dimension
and t the residual transcendence degree.
-/

section
noncomputable section

open IsLocalRing

namespace RingHom

section Cotangent

variable {R A : Type*} [CommRing R] [CommRing A] [IsLocalRing A]
    {f : R →+* A} {ι : Type*}

variable [IsNoetherianRing A]

lemma formalCoord_iff_jet (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (hk : ((residue A).comp f).FormallySmooth) (x : ι → maximalIdeal A) :
    f.FormalCoord (fun i => (x i).val) ↔
      LinearIndependent (ResidueField A) (fun i => jet A (x i)) := by
  refine ⟨FormalCoord.linearIndependent_jet x, fun h => ?_⟩
  obtain ⟨t,ht,hm⟩ := hk.exists_formalCoord_ker hf ft residue_surjective
    (Ideal.fg_of_isNoetherianRing _)
  rw [ker_residue] at hm
  let y := fun i => (⟨t i,hm.ge (Ideal.subset_span ⟨i,rfl⟩)⟩ : maximalIdeal A)
  have hy := Ideal.cotangentImage_span_range y
  have hy' : Submodule.span (ResidueField A) (Set.range fun i => jet A (y i)) = ⊤ := by
    rw [← hy]
    change (Ideal.span (Set.range t)).cotangentImage = ⊤
    rw [← hm]
    refine eq_top_iff.mpr fun z _ => ?_
    obtain ⟨a,rfl⟩ := (maximalIdeal A).toCotangent_surjective z
    exact Ideal.mem_cotangentImage.mpr ⟨a,a.property,rfl⟩
  rw [formalCoord_iff_surjective_evalPi hf ft (residue A)]
  intro w
  obtain ⟨ℓ,hℓ⟩ := ((Finsupp.linearCombination _ w).comp h.repr).exists_extend
  obtain ⟨v,hv⟩ := ht.surjective_evalPi (residue A) (fun j => ℓ (jet A (y j)))
  obtain ⟨d,hd⟩ := v.exists_jetDual
  have e : d = ℓ := LinearMap.ext_on hy' (by rintro _ ⟨j,rfl⟩; exact (hd _).trans (congrFun hv j))
  subst d
  refine ⟨v,funext fun i => ?_⟩
  let z : Submodule.span (ResidueField A) (Set.range fun i => jet A (x i)) :=
    ⟨_,Submodule.subset_span ⟨i,rfl⟩⟩
  refine (hd _).symm.trans ((LinearMap.congr_fun hℓ z).trans ?_)
  rw [LinearMap.comp_apply, h.repr_eq_single i z rfl]
  simp

end Cotangent

end RingHom

lemma Algebra.FormallySmooth.flat_of_local (R A : Type*) [CommRing R] [CommRing A]
    [IsNoetherianRing R] [IsLocalRing A] [Algebra R A]
    [Algebra.EssFiniteType R A] [Algebra.FormallySmooth R A] :
    Module.Flat R A := by
  obtain ⟨n,p,hp,g,s⟩ := Algebra.EssFiniteType.exists_local_presentation R A
  have : Module.Flat R (Localization.AtPrime p) := .trans _ (MvPolynomial (Fin n) R) _
  exact flat_of_algHom_of_isNoetherianRing g s

namespace RingHom

section Field

variable {k A : Type*} [Field k] [CommRing A] {f : k →+* A}

lemma FormallySmooth.of_perfectField {L : Type*} [Field L] [PerfectField k] {u : k →+* L}
    (ft : u.EssFiniteType) : u.FormallySmooth :=
  letI := u.toAlgebra
  have : Algebra.EssFiniteType k L := ft
  show Algebra.FormallySmooth k L from .of_perfectField

lemma FormallySmooth.dimension_eq [IsLocalRing A]
    (h : f.FormallySmooth) (ft : f.EssFiniteType) :
    (f.rdim : ℕ∞) = ((residue A).comp f).trdegENat + (maximalIdeal A).height :=
  have := h.isRegularLocalRing ft
  (h.regular_dimension ft).2.trans (by rw [(regular_iff A).mp ‹_›])

end Field

section QuotientBase

variable {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} {ι : Type*} {x : ι → S} (I : Ideal R)

lemma FormalChart.baseQuotient (h : f.FormalChart x) :
    (Ideal.quotientMap (I := I) (I.map f) f Ideal.le_comap_map).FormalChart
      (Ideal.Quotient.mk (I.map f) ∘ x) := by
  let p := Ideal.Quotient.mk I
  let q := Ideal.Quotient.mk (I.map f)
  let g := Ideal.quotientMap (I := I) (I.map f) f Ideal.le_comap_map
  have e : g.comp p = q.comp f := rfl
  refine formalChart_iff.mpr ⟨?_,?_⟩
  · refine FormalCoord.of_lift fun D _ u sur sq r hr v hv => ?_
    obtain ⟨b,hb,hf,hx⟩ := h.formalCoord.lift sur ⟨2,sq⟩ (a := q) (r := r.comp p)
      (by rw [← RingHom.comp_assoc, hr]; exact e) v hv
    have hk : I.map f ≤ ker b := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      show (b.comp f) a = 0
      rw [hf, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    refine ⟨Ideal.Quotient.lift _ b hk, ?_, ?_, hx⟩
    · exact (cancel_right Ideal.Quotient.mk_surjective).mp hb
    · exact (cancel_right Ideal.Quotient.mk_surjective).mp hf
  · refine UnramCoord.of_ext fun D _ u sq a b ha hb he hx => ?_
    refine (cancel_right Ideal.Quotient.mk_surjective).mp ?_
    apply h.unramCoord.ext (p := u) ⟨2,sq⟩ _ _ hx
    · rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, ha,hb]
    · exact congrArg (·.comp p) he

end QuotientBase

section Local

variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing S]

private lemma fiber [IsLocalRing R] {f : R →+* S} [IsLocalHom f]
    (h : f.FormallySmooth) (ft : f.EssFiniteType)
    [IsLocalRing (S ⧸ (maximalIdeal R).map f)] :
    let A := S ⧸ (maximalIdeal R).map f
    IsRegularLocalRing A ∧
      (f.rdim : ℕ∞) = (ResidueField.map f).trdegENat + (maximalIdeal A).height := by
  intro A
  let g : ResidueField R →+* A := Ideal.quotientMap _ f Ideal.le_comap_map
  let q : S →+* A := Ideal.Quotient.mk _
  have hs : Function.Surjective q := Ideal.Quotient.mk_surjective
  have e : g.comp (residue R) = q.comp f := rfl
  have ft' : g.EssFiniteType := EssFiniteType.of_comp (residue R) (by
    rw [e]
    exact ft.comp (FiniteType.of_surjective q hs).essFiniteType)
  have := IsLocalHom.of_surjective q hs
  have ed : (residue A).comp g = (ResidueField.map q).comp (ResidueField.map f) := by
    ext a
    obtain ⟨r,rfl⟩ := residue_surjective a
    rw [RingHom.comp_apply, RingHom.comp_apply, ResidueField.map_residue, ResidueField.map_residue]
    rfl
  obtain ⟨x,hx⟩ := h.exists_chart ft
  have hg : g.FormalChart (q ∘ x) := hx.baseQuotient _
  refine ⟨hg.formallySmooth.isRegularLocalRing ft', ?_⟩
  have er := hg.rdim_eq
  rw [Nat.card_fin] at er
  rw [← er, hg.formallySmooth.dimension_eq ft', ed, trdegENat_comp_field,
    trdegENat_of_surjective (surjective_residueField_map q hs), add_zero]

private lemma fiberLocal [IsLocalRing R] (f : R →+* S) [h : IsLocalHom f] :
    IsLocalRing (S ⧸ (maximalIdeal R).map f) :=
  quotient_of_ne_top _ (ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top
    (((local_hom_TFAE f).out (1-1) (3-1)).mp h))

lemma FormallySmooth.relative_dimension [IsLocalRing R] [IsNoetherianRing R]
    {f : R →+* S} [IsLocalHom f] (h : f.FormallySmooth) (ft : f.EssFiniteType) :
    (maximalIdeal R).height + f.rdim =
      (maximalIdeal S).height + (ResidueField.map f).trdegENat := by
  have := fiberLocal f
  let := f.toAlgebra
  have : Algebra.FormallySmooth R S := h
  have : Algebra.EssFiniteType R S := ft
  have : IsLocalHom (algebraMap R S) := ‹IsLocalHom f›
  have := Algebra.FormallySmooth.flat_of_local R S
  have := Algebra.EssFiniteType.isNoetherianRing R S
  have : IsLocalRing (S ⧸ (maximalIdeal R).map (algebraMap R S)) := fiberLocal f
  rw [(fiber h ft).2, height_map_eq_add (R := R) (S := S), add_assoc]
  exact congrArg _ (add_comm _ _)

end Local

end RingHom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Spectral_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectral spaces via ultrafilters

Helpers for spectral spaces and their inverse limits. In a spectral space each
ultrafilter has a unique limit in the patch (constructible) topology, characterized
by compact opens. Conversely one can show a space is spectral by exhibiting would-be
patch limits satisfying this characterization at least on a subbasis.

This elementwise presentation is also handy to show a patch-closed subset or an
inverse limit is spectral. We offer a basic API for patch-closed sets, always on the
same carrier to limit the amount of type-changing.

We work primarily over spectral spaces (can localize on the base first).
-/

section
noncomputable section

open Topology TopologicalSpace Set Filter

namespace OAI.NumberTheory.Transcendence.Spectral

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-! ## Patch-closed sets -/

theorem isPatchClosed_of_isClosed [PrespectralSpace X] {s : Set X} (hs : IsClosed s) :
    IsPatchClosed s :=
  isPatchClosed_iff.mpr fun x u hx => isClosed_iff_ultrafilter.mp hs x u hx.le_nhds

theorem IsPatchClosed.preimage {s : Set Y} (hs : IsPatchClosed s) {f : X → Y}
    (hf : IsSpectralMap f) : IsPatchClosed (f ⁻¹' s) :=
  isPatchClosed_iff.mpr fun _ _ hx hu => isPatchClosed_iff.mp hs _ _ (hx.map hf) hu

theorem t2Space_constructibleTopology [PrespectralSpace X] [T0Space X] :
    @T2Space X (constructibleTopology X) := by
  apply (@t2Space_iff_disjoint_nhds X (constructibleTopology X)).mpr
  intro x y h F hx hy
  by_cases hb : F = ⊥
  · exact le_of_eq hb
  · have : F.NeBot := ⟨hb⟩
    have hu := Ultrafilter.of_le F
    exact (h ((isLimit_iff.mpr (hu.trans hx)).unique
      (isLimit_iff.mpr (hu.trans hy)))).elim

theorem continuous_patch {f : X → Y} (hf : IsSpectralMap f) :
    Continuous[constructibleTopology X, constructibleTopology Y] f :=
  (@continuous_iff_isClosed _ _ (constructibleTopology X) (constructibleTopology Y) _).mpr
    fun _ h => IsPatchClosed.preimage h hf

theorem IsPatchClosed.isCompact_patch [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s) :
    @IsCompact X (constructibleTopology X) s :=
  @IsClosed.isCompact _ (constructibleTopology X) _ compactSpace_constructibleTopology hs

theorem IsPatchClosed.image [SpectralSpace X] [PrespectralSpace Y] [T0Space Y]
    {s : Set X} (hs : IsPatchClosed s) {f : X → Y} (hf : IsSpectralMap f) :
    IsPatchClosed (f '' s) :=
  @IsCompact.isClosed _ (constructibleTopology Y) t2Space_constructibleTopology _ <|
    @IsCompact.image _ _ (constructibleTopology X) (constructibleTopology Y) _ _
      hs.isCompact_patch (continuous_patch hf)

theorem IsPatchClosed.mem_closure_iff [SpectralSpace X] {s : Set X} (hs : IsPatchClosed s)
    {x : X} : x ∈ closure s ↔ ∃ y ∈ s, y ⤳ x := by
  constructor
  · intro hx
    obtain ⟨u, hu, hx⟩ := mem_closure_iff_ultrafilter.mp hx
    exact ⟨_, isPatchClosed_iff_lim.mp hs u hu, (isLimit_lim u).specializes hx⟩
  · rintro ⟨_, hy, h⟩
    exact h.mem_closed isClosed_closure (subset_closure hy)

end OAI.NumberTheory.Transcendence.Spectral
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_DimensionSmooth
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Regularity and relative dimension of smooth schemes

For points over fields: smooth implies regular; converse over perfect fields.
Relative dimension equals dimension plus codimension.

Also:
* coordinate-vs-cotangent-space criterion;
* relative dimension formula over more general noetherian bases;
* irreducible components of smooth schemes are open.
-/

section

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {x : X} {ι : Type*}
variable {R : Type u} [CommRing R] {k : Type u} [Field k]

namespace Scheme

lemma height_maximalIdeal_os (x : X) :
    (maximalIdeal (X.Os x)).height = Order.coheight x := by
  rw [← WithBot.coe_eq_coe, maximalIdeal_height_eq_ringKrullDim]
  exact ringKrullDim_stalk_eq_coheight x

lemma coheight_of_regular (x : X) [IsRegularLocalRing (X.Os x)] :
    Order.coheight x = embeddingDim (X.Os x) := by
  rw [← height_maximalIdeal_os, (regular_iff _).mp ‹_›]

namespace Hom

section Relative
variable {f : X ⟶ Y}

lemma SmoothAt.relative_dimension (h : f.SmoothAt x) [IsNoetherianRing (Y.Os (f x))] :
    Order.coheight (f x) + f.rdim x = Order.coheight x + (f.mapRes x).trdegENat := by
  rw [← height_maximalIdeal_os, ← height_maximalIdeal_os]
  exact h.formal.relative_dimension h.fpAt.essFiniteType

lemma Coord.linearIndependent_jet (z : ι → maximalIdeal (X.Os x))
    (h : f.Coord x (fun i => (z i).val)) :
    LinearIndependent (ResidueField (X.Os x)) (fun i => jet _ (z i)) :=
  h.formal.linearIndependent_jet z

lemma Coord.card_le_coheight_of_regular [IsRegularLocalRing (X.Os x)]
    {z : ι → X.Os x} (h : f.Coord x z)
    (hz : ∀ i, z i ∈ maximalIdeal (X.Os x)) :
    Nat.card ι ≤ Order.coheight x := by
  have := h.finite
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, coheight_of_regular, Nat.cast_le]
  exact (h.linearIndependent_jet (fun i => ⟨_,hz i⟩)).fintype_card_le_finrank

end Relative

section Affine

variable {f : X ⟶ Sp R}

lemma SmoothAt.rdim_affine (h : f.SmoothAt x) :
    (f.pt (X.ptOs x)).toRingHom.rdim = f.rdim x := by
  obtain ⟨z,hz⟩ := h.exists_chart
  rw [(Sp.chart_iff.mp hz).2.rdim_eq, Nat.card_fin]

lemma res_comp_affine (f : X ⟶ Sp R) (x : X) :
    (IsLocalRing.residue (X.Os x)).comp (f.pt (X.ptOs x)).toRingHom =
      (f.pt (X.ptRes x)).toRingHom := by
  rw [ptRes_def, pt.pt_map, Sp.toRingHom_map]
  rfl

lemma FPAt.essFiniteType_res (h : f.FPAt x) :
    (f.pt (X.ptRes x)).toRingHom.EssFiniteType := by
  rw [← res_comp_affine]
  exact h.essFiniteType_affine.comp
    (RingHom.FiniteType.of_surjective _ IsLocalRing.residue_surjective).essFiniteType

end Affine

section Field

variable {f : X ⟶ Sp k}

lemma SmoothAt.coord_iff_jet [PerfectField k] (h : f.SmoothAt x)
    (z : ι → maximalIdeal (X.Os x)) :
    f.Coord x (fun i => (z i).val) ↔
      LinearIndependent (ResidueField (X.Os x)) (fun i => jet _ (z i)) := by
  have := h.isRegularLocalRing
  rw [Sp.coord_iff, and_iff_right h.fpAt, RingHom.formalCoord_iff_jet h.formal_affine
      h.fpAt.essFiniteType_affine]
  rw [res_comp_affine]
  exact .of_perfectField h.fpAt.essFiniteType_res

lemma SmoothAt.rdim_eq_resTrdeg_add_coheight (h : f.SmoothAt x) :
    (f.rdim x : ℕ∞) = f.resTrdeg x + Order.coheight x := by
  have h' := h.formal_affine.dimension_eq h.fpAt.essFiniteType_affine
  rwa [h.rdim_affine, height_maximalIdeal_os, res_comp_affine] at h'

variable [LocallyOfFiniteType f]

lemma SmoothAt.rdim_eq (h : f.SmoothAt x) :
    (f.rdim x : ℕ∞) = Order.height x + Order.coheight x := by
  rw [f.height_eq_resTrdeg]
  exact h.rdim_eq_resTrdeg_add_coheight

lemma SmoothAt.height_le (h : f.SmoothAt x) :
    Order.height x ≤ f.rdim x := by
  rw [h.rdim_eq]
  exact le_self_add

lemma SmoothAt.rdim_le (h : f.SmoothAt x) :
    (f.rdim x : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  obtain ⟨y,_,_,e⟩ := f.exists_height_eq_height_add_coheight x
  rw [← WithBot.coe_natCast, h.rdim_eq, ← e]
  exact height_le_dim y

lemma SmoothAt.rdim_eq_of_irreducible [IrreducibleSpace X] (h : f.SmoothAt x) :
    (f.rdim x : WithBot ℕ∞) = topologicalKrullDim X := by
  rw [← WithBot.coe_natCast,h.rdim_eq]
  exact f.height_add_coheight_of_irreducible x

end Field

lemma dim_eq_iSup_rdim (f : X ⟶ Sp k) [Smooth f] :
    topologicalKrullDim X = ⨆ x, (f.rdim x : WithBot ℕ∞) := by
  refine le_antisymm ?_ (iSup_le fun x => (f.smoothAt x).rdim_le)
  rw [topologicalKrullDim_eq, Order.krullDim_eq_iSup_height]
  refine iSup_le fun x => le_iSup_of_le x ?_
  rw [← WithBot.coe_natCast, WithBot.coe_le_coe]
  exact (f.smoothAt x).height_le

end Hom

section Components

open TopologicalSpace Topology

/-- Domain stalk gives a unique largest generization. -/
lemma exists_top_ge (x : X) [IsDomain (X.Os x)] :
    ∃ η : X, x ≤ η ∧ ∀ y, x ≤ y → y ≤ η := by
  let i : Sp (X.Os x) ⟶ X := (X.ptOs x).hom
  have hr (y : X) : y ∈ Set.range i ↔ x ≤ y := Set.ext_iff.mp range_fromSpecStalk y
  refine ⟨i ⊤,(hr _).mp (Set.mem_range_self _),fun y hy => ?_⟩
  obtain ⟨z,rfl⟩ := (hr y).mpr hy
  exact (show (⊤ : Sp _) ⤳ z from (show z ≤ ⊤ from le_top)).map i.continuous

lemma le_max_of_ge [IsDomain (X.Os x)]
    {y η : X} (hy : x ≤ y) (hη : x ≤ η) (hm : IsMax η) : y ≤ η := by
  obtain ⟨_,_,htop⟩ := exists_top_ge x
  exact (htop y hy).trans (hm (htop η hη))

lemma isMax_iff_generic : IsMax x ↔ x ∈ genericPoints X := by
  refine ⟨fun hm => ⟨isIrreducible_singleton.closure, ?_⟩, fun h y hy =>
    specializes_iff_closure_subset.mpr (h.2 isIrreducible_singleton.closure
      (specializes_iff_closure_subset.mp hy))⟩
  intro s hs hx
  have he : closure {hs.genericPoint} = closure s := hs.isGenericPoint_genericPoint_closure
  have hle : x ≤ hs.genericPoint :=
    specializes_iff_closure_subset.mpr (hx.trans (subset_closure.trans he.ge))
  exact subset_closure.trans (he.ge.trans (specializes_iff_closure_subset.mp (hm hle)))

lemma component_iff {s : Set X} :
    s ∈ irreducibleComponents X ↔ ∃ η, IsMax η ∧ closure {η} = s := by
  constructor
  · intro h
    have e := h.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents _ h)
    exact ⟨_,isMax_iff_generic.mpr (show closure _ ∈ _ from e ▸ h),e⟩
  · rintro ⟨η,hη,rfl⟩; exact isMax_iff_generic.mp hη

open OAI.NumberTheory.Transcendence.Spectral in
lemma mem_closure_open_iff [IsLocallyNoetherian X] {s : Set X} (hs : IsOpen s) :
    x ∈ closure s ↔ ∃ y ∈ s, x ≤ y := by
  refine ⟨?_,fun ⟨y,hy,hxy⟩ => (show y ⤳ x from hxy).mem_closed isClosed_closure
    (subset_closure hy)⟩
  intro hx
  obtain ⟨i,a,rfl⟩ := X.affineCover.exists_eq x
  let f := X.affineCover.f i
  have : IsNoetherian (X.affineCover.X i) := {}
  have : SpectralSpace (X.affineCover.X i) := ⟨⟩
  have ha : a ∈ closure (f ⁻¹' s) := by
    rw [← f.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage f.continuous]
    exact hx
  obtain ⟨b,hb,h⟩ := (isPatchClosed_of_isOpen (hs.preimage f.continuous)
    (NoetherianSpace.isCompact _)).mem_closure_iff.mp ha
  exact ⟨_,hb,h.map f.continuous⟩

variable [IsLocallyNoetherian X]

lemma mem_interior_closed_iff {s : Set X} (hs : IsClosed s) :
    x ∈ interior s ↔ ∀ y, x ≤ y → y ∈ s := by
  rw [← Set.notMem_compl_iff, ← closure_compl, mem_closure_open_iff hs.isOpen_compl]
  simp only [Set.mem_compl_iff, not_exists]
  exact forall_congr' fun _ => by tauto

lemma mem_interior_component [IsDomain (X.Os x)] {s : Set X}
    (hs : s ∈ irreducibleComponents X) (hx : x ∈ s) :
    x ∈ interior s := by
  obtain ⟨η,hη,rfl⟩ := component_iff.mp hs
  exact (mem_interior_closed_iff isClosed_closure).mpr fun y hy =>
    specializes_iff_mem_closure.mp (le_max_of_ge hy (specializes_iff_mem_closure.mpr hx) hη)

lemma isClopen_component (h : ∀ x, IsDomain (X.Os x))
    {s : Set X} (hs : s ∈ irreducibleComponents X) : IsClopen s := by
  have ho : IsOpen s := isOpen_iff_mem_nhds.mpr fun _ hx =>
    mem_interior_iff_mem_nhds.mp (mem_interior_component hs hx)
  exact ⟨isClosed_of_mem_irreducibleComponents _ hs, ho⟩

lemma connectedComponent_eq (h : ∀ x, IsDomain (X.Os x))
    {s : Set X} (hs : s ∈ irreducibleComponents X) (hx : x ∈ s) :
    _root_.connectedComponent x = s :=
  ((isClopen_component h hs).connectedComponent_subset hx).antisymm
    (hs.1.2.isPreconnected.subset_connectedComponent hx)

lemma isIntegral_of_domain [ConnectedSpace X] (h : ∀ x, IsDomain (X.Os x)) :
    IsIntegral X := by
  have : IrreducibleSpace X := by
    let x : X := Classical.ofNonempty
    have he := (isClopen_component h (irreducibleComponent_mem_irreducibleComponents x)).eq_univ
      isIrreducible_irreducibleComponent.1
    apply (irreducibleSpace_def _).mpr
    show IsIrreducible Set.univ
    rw [← he]
    exact isIrreducible_irreducibleComponent
  have : IsReduced X := @isReduced_of_isReduced_stalk X fun x =>
    inferInstanceAs (_root_.IsReduced (X.Os x))
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end Components

namespace Hom
variable (f : X ⟶ Sp k) [Smooth f]
include f

lemma isRegularLocalRing (x : X) : IsRegularLocalRing (X.Os x) :=
  (f.smoothAt x).isRegularLocalRing

lemma isIntegral_of_smooth [ConnectedSpace X] : IsIntegral X :=
  have := LocallyOfFiniteType.isLocallyNoetherian f
  isIntegral_of_domain f.isDomain_os

lemma rdim_eq_dim [PreconnectedSpace X] (x : X) :
    (f.rdim x : WithBot ℕ∞) = topologicalKrullDim X :=
  have : ConnectedSpace X := ⟨⟨x⟩⟩
  have := f.isIntegral_of_smooth
  (f.smoothAt x).rdim_eq_of_irreducible

end Hom
end Scheme
end AlgebraicGeometry
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Proj_Bertini
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSky _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearTower _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instScalarFOppositeObjPre _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.scalarTot _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instIsLinearCosimp _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.scalarGod _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Transverse Bertini with first-jet separation

For an SNC pair over a field and a linear system separating tangent vectors,
a general section (plus any fixed section) is transverse.
The method is a dimension count on the bad incidence locus,
or more precisely a codimension count at points over a generic parameter.

* `SNC.bertini`: global
* `bertiniOn`: on any specified open
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence CategoryTheory Limits Filter

namespace AlgebraicGeometry.Scheme.Hom

open IdealSheafData

variable {K : Type} [Field K] {X U P : Scheme.{0}}
  {f : X ⟶ Sp K} {g : P ⟶ Sp K} {q : U ⟶ X} {r : U ⟶ P}

namespace Incidence

/-- The dimension contradiction: over a generic point the codimension upstairs
is bounded above by the relative dimension, so the bad incidence is impossible. -/
private theorem not_cuts (sq : IsPullback q r f g) {y : U} (hy : IsMax (r y))
    (hg : g.SmoothAt (r y)) (hf : f.SmoothAt (q y)) :
    ¬ Cuts (q ≫ f) y (f.rdim (q y) + 1) := by
  rintro ⟨_, _, e, hc, hz⟩
  have := hc.smoothAt.isRegularLocalRing
  have := hg.isRegularLocalRing
  have dim := (hf.baseChange sq).relative_dimension
  rw [Order.coheight_eq_zero.mpr hy, zero_add, hf.rdim_baseChange sq] at dim
  have h := (hc.card_le_coheight_of_regular hz).trans (le_self_add.trans_eq dim.symm)
  rw [e, Nat.cast_le] at h
  omega

open Spectral

/-- Spreading an open condition on a fiber at a generic point. -/
theorem eventually_generic (r : U ⟶ P) [QuasiCompact r] [LocallyOfFiniteType r]
    [AlgebraicGeometry.IsNoetherian P] {v w : Set U} (hv : IsOpen v) (hw : IsOpen w)
    {p : P} (hp : IsMax p) (h : ∀ y, r y = p → y ∈ v → y ∈ w) :
    ∀ᶠ p' in nhds p, ∀ y, r y = p' → y ∈ v → y ∈ w := by
  have := QuasiCompact.compactSpace_of_compactSpace r
  have := LocallyOfFiniteType.isLocallyNoetherian r
  have : AlgebraicGeometry.IsNoetherian U := ⟨⟩
  have : SpectralSpace (↥P) := ⟨⟩
  have : SpectralSpace (↥U) := ⟨⟩
  have hn : p ∉ closure (r '' (v ∩ wᶜ)) := by
    have patch := (isPatchClosed_of_isOpen hv (TopologicalSpace.NoetherianSpace.isCompact _)).inter
      (isPatchClosed_of_isClosed hw.isClosed_compl)
    intro hm
    obtain ⟨_, ⟨y, ⟨hy, hn⟩, rfl⟩, e⟩ := (patch.image r.isSpectralMap).mem_closure_iff.mp hm
    exact hn (h y (Specializes.antisymm e (hp (show p ≤ r y from e))).eq hy)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with p' hp' y he hy
  exact by_contra fun hn => hp' (subset_closure ⟨y, ⟨hy, hn⟩, he⟩)

variable {ι κ : Type} [Fintype ι] {D : κ → X.IdealSheafData}

private theorem fiber (sq : IsPullback q r f g)
    {t : Sp K ⟶ P} (ht : t ≫ g = 𝟙 _) {p : P} (hp : ∀ z, t z = p)
    {v : Set X} (a : ι → P.Raw) (b : X.Raw) (s : ι → X.Raw)
    {J : U.IdealSheafData}
    (hJ : ∀ y, J.stalk y = Ideal.span
      {(q.rawMap b + ∑ i, r.rawMap (a i) * q.rawMap (s i)) y})
    (h : ∀ y, r y = p → q y ∈ v → r.SNCAt y
      (Option.elim · J (fun i => (D i).comap q))) :
    ∃ I : X.IdealSheafData, (∀ x, I.stalk x = Ideal.span
        {(b + ∑ i, f.rawMap (t.rawMap (a i)) * s i) x}) ∧
      ∀ x ∈ v, f.SNCAt x (Option.elim · I D) := by
  let j := sq.lift (𝟙 X) (f ≫ t) (by simp [ht])
  have hj : j ≫ q = 𝟙 X := sq.lift_fst ..
  have cart : IsPullback j f r t := .of_right (by rw [hj, ht]; exact .id_horiz _)
    (sq.lift_snd ..) sq
  refine ⟨J.comap j, fun x => ?_, fun x hx => ?_⟩
  · rw [stalk_comap, hJ, Ideal.map_span, Set.image_singleton, ← rawMap_apply]
    simp only [map_add, map_sum, map_mul, ← RingHom.comp_apply, ← comp_rawMap,
      hj, cart.w, id_rawMap, RingHom.id_apply]
  · have e : r (j x) = p := by rw [← comp_apply, cart.w, comp_apply, hp]
    have e' : q (j x) ∈ v := by rw [← comp_apply, hj]; exact hx
    have := (h _ e e').baseChange cart
    convert this using 1
    all_goals try with_reducible_and_instances rfl
    funext i
    obtain _ | i := i
    · rfl
    · simp [← comap_comp, hj]

variable {L : X.Line} {b : X.Raw} {s : ι → X.Raw} {v : Set X}

private theorem family (sq : IsPullback q r f g) [QuasiCompact r] [LocallyOfFiniteType r]
    [AlgebraicGeometry.IsNoetherian P]
    {p : P} (hp : IsMax p)
    {a : ι → P.Raw} (ha : ∀ i z, P.RegAt z (a i))
    (hc : g.Coord p (fun i => a i p))
    (hv : IsOpen v) (h : ∀ x ∈ v, f.SNCAt x D)
    (hb : L.Reg b) (hs : ∀ i, L.Reg (s i))
    (hj : ∀ x ∈ v, f.JetSeparatesAt x s) :
    ∀ᶠ p' in nhds p, ∀ (t : Sp K ⟶ P), t ≫ g = 𝟙 _ → (∀ z, t z = p') →
      ∃ I : X.IdealSheafData, (∀ x, I.stalk x = Ideal.span
        {(b + ∑ i, f.rawMap (t.rawMap (a i)) * s i) x}) ∧
        ∀ x ∈ v, f.SNCAt x (Option.elim · I D) := by
  have reg : (q.lineMap L).Reg (q.rawMap b + ∑ i, r.rawMap (a i) * q.rawMap (s i)) := by
    refine (hb.pull q).add (LineBundle.reg_sum fun i _ y => ?_)
    exact ((hs i).pull q y).left_mul' ((ha i _).map r y)
  obtain ⟨J, hJ⟩ := exists_ideal_line reg
  refine (eventually_generic r (q.continuous.isOpen_preimage v hv) isOpen_sncAt hp ?_).mono
    (fun _ hf t ht e => fiber sq ht e a b s hJ hf)
  rintro y rfl hy
  have hk := h _ hy
  refine (hk.baseChange sq).option ((fg_line reg hJ).fgAt y) (hJ y) ?_
  by_contra hn
  exact not_cuts sq hp hc.smoothAt hk.smoothAt (bad_sliceAt sq hk hc b (hj _ hy) hn)

end Incidence

variable {ι κ : Type} [Fintype ι] {D : κ → X.IdealSheafData}
  {L : X.Line} {b : X.Raw} {s : ι → X.Raw}

open MvPolynomial in
theorem bertiniOn [QuasiCompact f] [LocallyOfFiniteType f]
    {v : Set X} (hv : IsOpen v) (h : ∀ x ∈ v, f.SNCAt x D)
    (hb : L.Reg b) (hs : ∀ i, L.Reg (s i))
    (hj : ∀ x ∈ v, f.JetSeparatesAt x s) :
    ∀ᶠ c in generalCoefficients ι K,
      ∃ I : X.IdealSheafData, (∀ x, I.stalk x = Ideal.span
        {(b + ∑ i, f.spCoord (c i) * s i) x}) ∧
        ∀ x ∈ v, f.SNCAt x (Option.elim · I D) := by
  let p : Sp (MvPolynomial ι K) := genericPoint _
  have hp : IsMax p := fun z _ => genericPoint_specializes z
  filter_upwards [(tendsto_eval_support p).eventually (Incidence.family
    (IsPullback.of_hasPullback f (Sp.map C)) hp (fun i => Sp.regAt_raw (MvPolynomial.X i))
    (Sp.chart_mvPolynomial p).coord hv h hb hs hj)] with c hc
  have ec : (_root_.MvPolynomial.eval c).comp C = RingHom.id _ := RingHom.ext fun _ => eval_C _
  have ht : Sp.map (_root_.MvPolynomial.eval c) ≫ Sp.map C = 𝟙 _ := by rw [← Sp.map_comp, ec, Sp.map_id]
  obtain ⟨I, hI, e⟩ := hc _ ht (fun z => congrArg (Sp.map (_root_.MvPolynomial.eval c)) (Subsingleton.elim z _))
  refine ⟨I, ?_, e⟩
  have e' (i) : f.rawMap ((Sp.map (_root_.MvPolynomial.eval c)).rawMap (Sp.raw (MvPolynomial.X i))) =
      f.spCoord (c i) := by
    rw [← RingHom.comp_apply, ← comp_rawMap, ← spCoord_def, spCoord_comp_map, eval_X]
  simpa only [e'] using hI

theorem SNC.bertini [QuasiCompact f] (h : f.SNC D)
    (hb : L.Reg b) (hs : ∀ i, L.Reg (s i))
    (hj : ∀ x, f.JetSeparatesAt x s) :
    ∀ᶠ c in generalCoefficients ι K,
      ∃ I : X.IdealSheafData, (∀ x, I.stalk x = Ideal.span
        {(b + ∑ i, f.spCoord (c i) * s i) x}) ∧
        f.SNC (Option.elim · I D) := by
  have := h.smooth
  have := h.finite
  simpa only [snc_iff, Set.mem_univ, forall_true_left] using
    bertiniOn isOpen_univ (fun x _ => h.sncAt x) hb hs (fun x _ => hj x)

theorem reg_sum_spCoord {R : Type} [CommRing R] (f : X ⟶ Sp R)
    (hs : ∀ i, L.Reg (s i)) (c : ι → R) :
    L.Reg (∑ i, f.spCoord (c i) * s i) :=
  LineBundle.reg_sum fun i _ x => (hs i x).left_mul' (f.regAt_spCoord _ x)

end AlgebraicGeometry.Scheme.Hom
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_QC_Push
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pushforward, pullback and coherence

* Preservation wrappers for pullbacks (`Map.IsBC.qc`, etc.).
* Scheme pushforward preserves quasi-coherence for qcqs morphisms;
  coherence for finite morphisms.
* Commuting pullback with pushforward along a closed embedding (a
  pointwise base-change criterion).

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open CategoryTheory AlgebraicGeometry

namespace ModSh
namespace Map

section pull
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : RingSh (TopSite X)} {S : RingSh (TopSite Y)}
variable {M : ModSh R} {N : ModSh S}
variable {f : C(X, Y)} {φ : RingSh.Map (TopSite.map f) S R}
variable {u : Map φ N M}

lemma isPullOn (u : Map φ N M) {W : Set X}
    (hu : ∀ x ∈ W, OAI.NumberTheory.Transcendence.IsBC (φ x) (u x)) :
    N.IsPullOn M W f (fun x => φ x) (fun x => u x) where
  continuousAt _ _ := f.continuous.continuousAt
  map_zero _ := map_zero _
  regAt_ring _ _ hs := φ.regAt hs
  regAt _ _ hs := u.regAt hs
  bc x hx := ⟨φ x, rfl, hu x hx⟩

namespace IsBC

lemma isPullOn (h : u.IsBC) :
    N.IsPullOn M Set.univ f (fun x => φ x) (fun x => u x) :=
  u.isPullOn fun _ _ => h _

end IsBC

end pull

end Map

end ModSh

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Scheme_Normalize
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normalizing in an extension field

Over a field of characteristic zero we show normalization of a scheme
locally of finite type in a finitely generated field is finite. It's
normal; hence, in dimension at most one, smooth.

Main results here:
* `Scheme.Hom.finite_fromNormalization`, `normal_normalization`,
  `smooth_fromNormalization_comp` and `essFiniteType_of_residue`.

Along the way:
* `IntermediateField.fg_of_essFiniteType` via effective descent
  (field recovered as a tensor equalizer) and Noetherianity.
* `RingHom.IsIntegral.finite_of_into_field` by Noether normalization.
* `strictMono_of_locallyQuasiFinite`, `dim_le_of_locallyQuasiFinite` and
  `smooth_of_dim_le_one` for normal schemes.
-/

section

open scoped TensorProduct

namespace IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

open Algebra.TensorProduct

/-- Intermediate fields of finitely generated extensions are finitely generated. -/
theorem fg_of_essFiniteType [Algebra.EssFiniteType k K] (E : IntermediateField k K) :
    E.FG := by
  let d := includeLeftSubRight k K
  have := Algebra.EssFiniteType.isNoetherianRing K (K ⊗[k] K)
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp
    (isNoetherian_def.mp inferInstance (Ideal.span (d '' E)))
  choose x hx dx using fun i : s => hs i.property
  let F := adjoin k (Set.range x)
  refine fg_def.mpr ⟨_, Set.finite_range x, le_antisymm
    (adjoin_le_iff.mpr (Set.range_subset_iff.mpr hx)) fun y hy => ?_⟩
  let g := mapOfCompatibleSMul F k K K K
  have hc (z) : d z ∈ RingHom.ker g ↔ z ∈ F := by
    simp only [RingHom.mem_ker, d, g, includeLeftSubRight_apply,
      map_sub, mapOfCompatibleSMul_tmul]
    rw [← includeLeftSubRight_apply, Algebra.IsEffective.of_faithfullyFlat F K z]
    change (∃ a : F, a.val = z) ↔ _
    simp
  have hk : Ideal.span (d '' E) ≤ RingHom.ker g := by
    rw [Ideal.span, he, Submodule.span_le]
    intro i hi
    change (⟨i, hi⟩ : s).val ∈ RingHom.ker g
    rw [← dx ⟨i, hi⟩, hc]
    exact subset_adjoin k _ (Set.mem_range_self _)
  exact (hc _).mp (hk (Ideal.subset_span ⟨_, hy, rfl⟩))

lemma finite_algebraicClosure (k K : Type*) [Field k] [Field K]
    [Algebra k K] [Algebra.EssFiniteType k K] :
    Module.Finite k (algebraicClosure k K) := by
  have := essFiniteType_iff.mpr (fg_of_essFiniteType (algebraicClosure k K))
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

end IntermediateField

open Function

namespace RingHom.IsIntegral
variable {A B K : Type*} [CommRing A] [CommRing B] [Field K]

private theorem finite_aux
    [IsDomain A] [CharZero A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    [Algebra A B] [Algebra A K] [Algebra.IsIntegral A B] [Algebra.EssFiniteType A K]
    (hi : Injective (algebraMap A K)) (g : B →ₐ[A] K) (hg : Injective g) :
    Module.Finite A B := by
  let F := FractionRing A
  let := (IsFractionRing.lift (K := F) hi).toAlgebra
  have : IsScalarTower A F K := .of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap hi x).symm
  have := Algebra.EssFiniteType.of_comp A F K
  have := IntermediateField.finite_algebraicClosure F K
  let E := algebraicClosure F K
  have := IsIntegralClosure.finite A F E (integralClosure A E)
  let g' : B →ₐ[A] E := g.codRestrict (E.toSubalgebra.restrictScalars A) fun b =>
    mem_algebraicClosure_iff.mpr
      (((Algebra.IsIntegral.isIntegral (R := A) b).map g).tower_top.isAlgebraic)
  let g'' := g'.codRestrict (integralClosure A E) fun b =>
    (Algebra.IsIntegral.isIntegral (R := A) b).map g'
  exact .of_injective g''.toLinearMap fun _ _ h => hg (congrArg (fun b => b.val.val) h)

private theorem finite_normal
    [IsDomain A] [CharZero A] [IsIntegrallyClosed A] [IsNoetherianRing A]
    {f : A →+* B} {g : B →+* K} (hf : f.IsIntegral) (hg : Injective g) (hi : Injective f)
    (he : (g.comp f).EssFiniteType) :
    f.Finite := by
  let := f.toAlgebra
  let := (g.comp f).toAlgebra
  have : Algebra.IsIntegral A B := ⟨hf⟩
  have : Algebra.EssFiniteType A K := he
  exact finite_aux (hg.comp hi) ⟨g, fun _ => rfl⟩ hg

variable {k : Type*} [Field k] [CharZero k]

theorem finite_of_into_field {f : A →+* B} (hf : f.IsIntegral) {g : B →+* K}
    {u : k →+* A} (hu : u.FiniteType) (hg : Injective g)
    (he : (g.comp (f.comp u)).EssFiniteType) :
    f.Finite := by
  let Y := f.range
  let i := Y.subtype
  have hi : i.IsIntegral := tower_top (f := f.rangeRestrict) i hf
  let := (f.rangeRestrict.comp u).toAlgebra
  have := (g.comp i).domain_nontrivial
  have hf' : f.rangeRestrict.Finite := .of_surjective _ f.rangeRestrict_surjective
  have : Algebra.FiniteType k Y := hf'.to_finiteType.comp hu
  obtain ⟨s, a, ha, ha'⟩ := exists_integral_inj_algHom_of_fg k Y
  suffices i.Finite from this.comp hf'
  apply Finite.of_comp_finite (f := a.toRingHom)
  apply finite_normal (RingHom.IsIntegral.trans _ _ ha' hi) hg (Subtype.val_injective.comp ha)
  apply EssFiniteType.of_comp (algebraMap k _)
  rw [RingHom.comp_assoc, RingHom.comp_assoc,
    show a.toRingHom.comp (algebraMap k _) = algebraMap k Y from RingHom.ext a.commutes]
  exact he

end RingHom.IsIntegral
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Smooth_Split
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.PSpace.prod_lift_rawMap_relX _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.isUnit_rawMap _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Scheme.unitOpen_coe_unit _root_.AlgebraicGeometry.Scheme.unitOpen_mul _root_.AlgebraicGeometry.Scheme.unitOpen_one _root_.AlgebraicGeometry.Scheme.unitOpen_zero _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Splitting SNC labels

A label can be split into disjoint pieces without changing the SNC
property. Over a field, we can split into irreducible labels (assuming
quasi-compact to ensure finiteness). We can also compute equations of
all Cartier divisors supported in the union as monomials in the labels.
-/

section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme
open IdealSheafData

universe u
variable {X Y : Scheme.{u}}
variable {ι κ μ : Type*}

namespace IdealSheafData

namespace Splitting

variable {D : ι → X.IdealSheafData} {E : κ → X.IdealSheafData} {p : κ → ι}

lemma prod (h : Splitting D E p) (i : ι) (s : Finset κ)
    (hs : ∀ j, j ∈ s ↔ p j = i) :
    D i = ∏ j ∈ s, E j := by
  refine ext_stalk fun x => ?_
  by_cases hx : x ∈ (D i).support
  · obtain ⟨j,rfl,hj⟩ := (h.mem_iff _ x).mp hx
    rw [stalk_prod,Finset.prod_eq_single_of_mem j ((hs _).mpr rfl),h.stalk hj]
    intro k hk ne
    rw [Ideal.one_eq_top]
    exact not_ne_iff.mp (fun e => ne (h.unique ((hs _).mp hk)
      ((mem_support_iff_stalk_ne_top _).mpr e) hj))
  · have hy : x ∉ (∏ j ∈ s, E j).support := by
      simpa [mem_support_prod,hs,h.mem_iff] using hx
    simp [mem_support_iff_stalk_ne_top] at hx hy
    rw [stalk_prod]
    exact hx.trans hy.symm

open Filter Topology

lemma eventually_stalk [Finite κ] (h : Splitting D E p) {j : κ} {x : X}
    (hx : x ∈ (E j).support) :
    ∀ᶠ y in 𝓝 x, (E j).stalk y = (D (p j)).stalk y := by
  have hev : ∀ᶠ y in 𝓝 x, ∀ k, y ∈ (E k).support → x ∈ (E k).support := by
    rw [eventually_all]
    intro k
    by_cases hk : x ∈ (E k).support
    · exact .of_forall (fun _ _ => hk)
    · filter_upwards [(E k).support.isClosed.isOpen_compl.mem_nhds hk] with y hy
      exact fun g => False.elim (hy g)
  filter_upwards [hev] with y hy
  by_cases he : y ∈ (E j).support
  · exact h.stalk he
  · have hd : y ∉ (D (p j)).support := by
      rw [h.mem_iff]
      rintro ⟨k,hk,g⟩
      exact he (h.unique hk (hy k g) hx ▸ g)
    simp [mem_support_iff_stalk_ne_top] at he hd
    exact he.trans hd.symm

lemma sncAt_iff [Finite ι] [Finite κ] (h : Splitting D E p) {f : X ⟶ Y} {x : X} :
    f.SNCAt x D ↔ f.SNCAt x E := by
  constructor
  · intro hd
    exact hd.of_eventually_eq (e := fun j => p j)
      (fun j j' he => Subtype.ext (h.unique he j.property j'.property))
      (fun j => h.eventually_stalk j.property)
  · intro he
    choose q hq hm using fun i : Hom.active x D => (h.mem_iff _ _).mp i.property
    exact he.of_eventually_eq (e := q)
      (fun i i' e => Subtype.ext (by rw [← hq i, ← hq i', e]))
      (fun i => (h.eventually_stalk (hm i)).mono (by rw [hq i]; exact fun _ => Eq.symm))

lemma snc_iff [Finite ι] [Finite κ] (h : Splitting D E p) {f : X ⟶ Y} :
    f.SNC D ↔ f.SNC E := by
  simp only [Hom.snc_iff,h.sncAt_iff]

lemma reindex (h : Splitting D E p) (e : μ ≃ κ) : Splitting D (E ∘ e) (p ∘ e) where
  mem_iff i x := (h.mem_iff i x).trans (e.exists_congr_right.symm)
  unique he hx hy := e.injective (h.unique he hx hy)
  stalk hx := h.stalk hx

end Splitting

lemma exists_open_piece (I : X.IdealSheafData) (U : I.subscheme.Opens)
    (hu : IsClosed (U : Set I.subscheme)) :
    ∃ J : X.IdealSheafData, (J.support : Set X) = I.subschemeι '' U ∧
      ∀ x ∈ J.support, J.stalk x = I.stalk x := by
  have : IsClosedImmersion U.ι := .of_isPreimmersion _ (by rwa [U.range_ι])
  let i := U.ι ≫ I.subschemeι
  refine ⟨i.ker, ?_, ?_⟩
  · rw [Hom.support_ker,i.isClosedEmbedding.isClosed_range.closure_eq]
    change Set.range (I.subschemeι ∘ U.ι) = _
    rw [Set.range_comp,U.range_ι]
  · intro x hx
    obtain ⟨y,rfl⟩ := (i.mem_support_ker _).mp hx
    have e : I.stalk (i y) = RingHom.ker (I.subschemeι.mapOs (U.ι y)) := by
      simpa using! I.subschemeι.stalk_ker (U.ι y)
    rw [Hom.stalk_ker,e]
    unfold i
    rw [Hom.comp_mapOs]
    exact RingHom.ker_comp_of_injective _ (U.ι.bijective_mapOs_flat y).injective

lemma exists_splitting [Finite ι] [IsNoetherian X] (D : ι → X.IdealSheafData)
    (hd : ∀ i z, IsDomain ((D i).subscheme.Os z)) :
    ∃ (n : ℕ) (E : Fin n → X.IdealSheafData) (p : Fin n → ι), Splitting D E p ∧
      ∀ j, IsIrreducible ((E j).support : Set X) := by
  have (i : ι) : IsNoetherian (D i).subscheme := by
    have := LocallyOfFiniteType.isLocallyNoetherian (D i).subschemeι
    have : CompactSpace (D i).subscheme :=
      (D i).subschemeι.isClosedEmbedding.compactSpace
    exact {}
  have (i : ι) : Finite (irreducibleComponents (D i).subscheme) :=
    NoetherianSpace.finite_irreducibleComponents
  choose J hJ hs using fun (i : ι) (z : irreducibleComponents (D i).subscheme) =>
    exists_open_piece (D i) ⟨z.val,(isClopen_component (hd i) z.property).isOpen⟩
      (isClopen_component (hd i) z.property).isClosed
  let A := Σ i : ι, irreducibleComponents (D i).subscheme
  let E : A → X.IdealSheafData := fun a => J a.1 a.2
  have hr (i z) : ((J i z).support : Set X) = (D i).subschemeι '' z.val := hJ i z
  have split : Splitting D E Sigma.fst := by
    refine ⟨?_,?_,fun hx => hs _ _ _ hx⟩
    · intro i x
      constructor
      · intro hx
        obtain ⟨y,rfl⟩ := (D i).range_subschemeι.ge hx
        exact ⟨⟨i,⟨_,irreducibleComponent_mem_irreducibleComponents y⟩⟩,rfl,
          (hr i _).ge ⟨y,mem_irreducibleComponent,rfl⟩⟩
      · rintro ⟨⟨_,z⟩,rfl,hx⟩
        obtain ⟨y,-,rfl⟩ := (hr _ z).le hx
        exact range_subschemeι _ |>.le (Set.mem_range_self _)
    · rintro ⟨i,z⟩ ⟨i',z'⟩ x (h : i = i') hx hx'
      subst i'
      obtain ⟨y,hy,rfl⟩ := (hr i z).le hx
      obtain ⟨y',hy',he⟩ := (hr i z').le hx'
      obtain rfl := (D i).subschemeι.isEmbedding.injective he
      have : z = z' := Subtype.ext
        ((connectedComponent_eq (hd i) z.property hy).symm.trans
          (connectedComponent_eq (hd i) z'.property hy'))
      subst z'
      rfl
  let e := (Finite.equivFin A).symm
  refine ⟨_,_,_,split.reindex e,fun j => ?_⟩
  change IsIrreducible ((J _ (e j).2).support : Set X)
  rw [hr]
  exact (e j).2.property.1.image _ (Hom.continuous _).continuousOn

end IdealSheafData

namespace Hom.SNC

lemma smooth_label {f : X ⟶ Y} {D : ι → X.IdealSheafData}
    (h : f.SNC D) (i : ι) : Smooth ((D i).subschemeι ≫ f) :=
  (smoothIdeal_iff.mp (h.smoothIdeal_mem i)).1

variable {k : Type u} [Field k] {f : X ⟶ Sp k} {D : ι → X.IdealSheafData}

lemma split [CompactSpace X] (h : f.SNC D) :
    ∃ (n : ℕ) (E : Fin n → X.IdealSheafData) (p : Fin n → ι),
      f.SNC E ∧ (∀ j, IsIrreducible ((E j).support : Set X)) ∧ Splitting D E p := by
  have := h.finite
  have := h.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := {}
  obtain ⟨n,E,p,g,r⟩ := exists_splitting D (fun i =>
    have := h.smooth_label i
    ((D i).subschemeι ≫ f).isDomain_os)
  exact ⟨n,E,p,g.snc_iff.mp h,r,g⟩

end Hom.SNC

end AlgebraicGeometry.Scheme
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_MumfordTate_A_Boundary
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.chartPoly_X _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.A.Boundary

open AlgebraicGeometry Scheme IdealSheafData Scheme.Hom

universe u

variable {X : Scheme.{u}}
    {k : Type u} [Field k]
    {f : X ⟶ Sp k}
    {ι : Type*} [Fintype ι] {D : ι → X.IdealSheafData}

variable [CompactSpace X]

lemma prod_unfold (h : f.SNC D) :
    ∃ (n : ℕ) (E : Fin n → X.IdealSheafData),
      f.SNC E ∧ (∀ j, IsIrreducible ((E j).support : Set X)) ∧
      (∏ i, D i) = ∏ j, E j := by
  classical
  obtain ⟨n, E, p, hs, hir, hspl⟩ := h.split
  refine ⟨n, E, hs, hir, ?_⟩
  rw [← Finset.prod_fiberwise_of_maps_to
    (g := p) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  exact Finset.prod_congr rfl (fun i _ => hspl.prod i _ (by simp))

open IsLocalRing

omit [CompactSpace X] in
lemma snc_iff_jets [PerfectField k] [Smooth f] :
    f.SNC D ↔
    ∀ x : X, ∃ z : active x D → maximalIdeal (X.Os x),
      LinearIndependent (ResidueField (X.Os x)) (fun i => jet _ (z i)) ∧
      ∀ i : active x D, (D i).stalk x = Ideal.span {(z i).val} := by
  constructor
  · intro h x
    obtain ⟨z,hz,he⟩ := h.coord x
    have hx (i) := ((mem_support_iff_stalk_le _).mp i.property)
      ((he i).ge (Ideal.subset_span rfl))
    exact ⟨fun i => ⟨_,hx i⟩, ((f.smoothAt x).coord_iff_jet _).mp hz, he⟩
  · intro h
    have := LocallyOfFiniteType.isLocallyNoetherian f
    refine ⟨inferInstance, inferInstance, fun i => fg (D i), fun x => ?_⟩
    obtain ⟨z,hz,he⟩ := h x
    exact ⟨_, ((f.smoothAt x).coord_iff_jet z).mpr hz, he⟩

end OAI.NumberTheory.Transcendence.MumfordTate.A.Boundary
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_SmoothCharts
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instModuleOsStalk _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.chartPoly_X _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.PSpace.prod_lift_rawMap_relX _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.germOs_fromSec _root_.AlgebraicGeometry.Scheme.germOs_secEquiv_symm _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.secEquiv_apply _root_.AlgebraicGeometry.Scheme.toSec_apply _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.reg_principalLine_mul _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open CategoryTheory AlgebraicGeometry IsLocalRing TopologicalSpace

namespace OAI.NumberTheory.Transcendence.Geo.SmoothID

open Scheme Scheme.Hom IdealSheafData

universe u
variable {X S : Scheme.{u}} {ι : Type u} {k : Type u} [Field k]

section

variable {f : X ⟶ Sp k}

open MumfordTate.A.Boundary

private lemma stalk_aux {κ : Type*} [Fintype κ]
    {D : κ → X.IdealSheafData} {x : X} {n : ℕ} {z : Fin n → maximalIdeal (X.Os x)}
    (e : Fin n ≃ active x D)
    (h : ∀ i, (D (e i)).stalk x = Ideal.span {(z i).val}) :
    (∏ i, D i).stalk x = Ideal.span {∏ i, (z i).val} := by
  classical
  rw [stalk_prod, ← Ideal.prod_span_singleton, ← Fintype.prod_subtype_mul_prod_subtype
    (fun i => x ∈ (D i).support) (fun i => (D i).stalk x)]
  have hp : (∏ i : {i // x ∉ (D i).support}, (D i).stalk x) = 1 :=
    Finset.prod_eq_one fun i _ => Eq.trans (not_ne_iff.mp
      (fun g => i.property ((mem_support_iff_stalk_ne_top _).mpr g)))
      Ideal.one_eq_top.symm
  rw [hp,mul_one]
  exact (Fintype.prod_equiv e _ _ (fun i => (h i).symm)).symm

lemma local_of_labels {κ : Type*} [Fintype κ] [PerfectField k]
    {D : κ → X.IdealSheafData} (h : f.SNC D) :
    localParameters (∏ i, D i) := by
  classical
  have := h.smooth
  intro x
  obtain ⟨z,hz,he⟩ := snc_iff_jets.mp h x
  let e := (Fintype.equivFin (active x D)).symm
  refine ⟨_, z ∘ e, hz.comp e e.injective, ?_⟩
  exact stalk_aux e (fun i => he (e i))

private lemma mem_from (I : X.IdealSheafData) (x : X) (P : Sp (X.Os x)) :
    X.fromSpecStalk x P ∈ I.support ↔ I.stalk x ≤ P.asIdeal := by
  rw [← eval_ptOs, ← Sp.mem_support_ideal, ideal_eval, support_comap]
  rfl

private lemma mem_cl (y z : X) : z ∈ (cl y).support ↔ z ≤ y := by
  change z ∈ ((vanishingIdeal (Closeds.closure {y})).support : Set X) ↔ _
  rw [coe_support_vanishingIdeal]
  exact specializes_iff_mem_closure.symm

private lemma stalk_cl (x : X) (P : Sp (X.Os x)) :
    (cl (X.fromSpecStalk x P)).stalk x = P.asIdeal := by
  refine le_antisymm ((mem_from _ _ _).mp ((mem_cl _ _).mpr le_rfl)) ?_
  rw [← vanishingIdeal_support_of_reduced (cl _), vanishingIdeal_support, stalk_radical,
      Ideal.radical_eq_sInf]
  refine le_sInf (fun Q h => ?_)
  have le := (mem_cl _ _).mp ((mem_from _ x ⟨Q,h.2⟩).mpr h.1)
  exact (specOrderIsoPrimeSpectrum _).le_iff_le.mpr
    ((X.fromSpecStalk x).le_iff_of_isPreimmersion.mp le)

-- Components through a given point correspond exactly to the
-- parameters there. In the local ring parameters give incomparable
-- primes by regularity and independence; support calculated on
-- Spec of the stalk. This also identifies the ideals of components,
-- yielding the labelled formulation via snc_iff_jets.
private lemma branches (I : X.IdealSheafData) (x : X)
    [IsRegularLocalRing (X.Os x)] {n : ℕ} {z : Fin n → maximalIdeal (X.Os x)}
    (h : LinearIndependent (ResidueField (X.Os x)) (fun i => jet _ (z i)))
    (he : I.stalk x = Ideal.span {∏ i, (z i).val}) :
    ∃ e : Fin n ≃ active x (pieces I), ∀ i,
      (pieces I (e i)).stalk x = Ideal.span {(z i).val} := by
  have hp (i) : (Ideal.span {(z i).val}).IsPrime := by
    have := IsRegularLocalRing.quotient_singleton (z i).property
      (fun ht => h.ne_zero i ((Ideal.toCotangent_eq_zero _ (z i)).mpr ht))
    exact (Ideal.Quotient.isDomain_iff_prime _).mp (IsRegularLocalRing.isDomain _)
  let P (i) : Sp (X.Os x) := ⟨_,hp i⟩
  let b i := X.fromSpecStalk x (P i)
  have inj (i j) (le : b i ≤ b j) : i = j := by
    have le : Ideal.span {(z j).val} ≤ Ideal.span {(z i).val} :=
      (specOrderIsoPrimeSpectrum _).le_iff_le.mpr
        ((X.fromSpecStalk x).le_iff_of_isPreimmersion.mp le)
    by_contra ne
    have g := Ideal.cotangentImage_span {z i}
    rw [Set.image_singleton, Set.image_singleton] at g
    have sg : {jet _ (z i)} ⊆ (fun i => jet _ (z i)) '' {j}ᶜ :=
      Set.singleton_subset_iff.mpr ⟨i,ne,rfl⟩
    exact h.notMem_span j (Submodule.span_mono sg
      (g.le (Ideal.mem_cotangentImage.mpr ⟨z j,le (Ideal.subset_span rfl),rfl⟩)))
  have xb (i) : x ≤ b i := X.range_fromSpecStalk.le (Set.mem_range_self (P i))
  have covers (y) (le : x ≤ y) : y ∈ I.support ↔ ∃ i, y ≤ b i := by
    obtain ⟨Q, rfl⟩ := X.range_fromSpecStalk.ge le
    change PrimeSpectrum (X.Os x) at Q
    erw [mem_from, he, Ideal.span_singleton_le_iff_mem, Ideal.IsPrime.prod_mem_iff]
    refine exists_congr (fun i => ?_)
    rw [and_iff_right (Finset.mem_univ i), ← Ideal.span_singleton_le_iff_mem]
    change specOrderIsoPrimeSpectrum _ Q ≤ specOrderIsoPrimeSpectrum _ (P i) ↔ _
    exact (specOrderIsoPrimeSpectrum _).le_iff_le.trans
      (X.fromSpecStalk x).le_iff_of_isPreimmersion.symm
  have peak (i) : Maximal (· ∈ I.support) (b i) := by
    refine ⟨(covers _ (xb i)).mpr ⟨i,le_rfl⟩,fun y hy le => ?_⟩
    obtain ⟨j,g⟩ := (covers _ ((xb i).trans le)).mp hy
    rwa [inj _ _ (le.trans g)]
  let B (i) : active x (pieces I) := ⟨⟨_,peak i⟩,(mem_cl _ _).mpr (xb i)⟩
  refine ⟨Equiv.ofBijective B ?_,fun i => stalk_cl _ (P i)⟩
  constructor
  · exact fun i j e => inj _ _
      (congrArg (fun y : active x (pieces I) => y.val.val) e).le
  · rintro ⟨⟨y,hy⟩,g⟩
    obtain ⟨i,hi⟩ := (covers y ((mem_cl y x).mp g)).mp hy.1
    exact ⟨i,Subtype.ext (Subtype.ext (Specializes.antisymm hi (hy.2 (peak i).1 hi)).eq)⟩

private lemma finite_peaks [IsNoetherian X] (Z : Closeds X) :
    Set.Finite {x | Maximal (· ∈ Z) x} := by
  obtain ⟨T, hf, hc, hi, h⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible Z.isClosed
  have := hf.fintype
  refine (Set.finite_range fun t : T => (hi _ t.property).genericPoint).subset ?_
  intro x hx
  have hz : x ∈ (Z : Set X) := hx.1
  rw [h] at hz
  obtain ⟨t, ht, hx'⟩ := hz
  have g := (hi _ ht).isGenericPoint_genericPoint (hc _ ht)
  have hz' : _ ∈ (Z : Set X) := h.symm ▸ Set.mem_sUnion.mpr ⟨t,ht,g.mem⟩
  exact ⟨⟨t,ht⟩, ((g.specializes hx').antisymm (hx.2 hz' (g.specializes hx'))).eq⟩

/-- The labelled presentations give exactly the ideals satisfying
the local criterion; Fin labels suffice. -/
theorem local_iff_labels [CompactSpace X] [PerfectField k]
    (f : X ⟶ Sp k) [Smooth f] (I : X.IdealSheafData) :
    localParameters I ↔
    ∃ (n : ℕ) (D : Fin n → X.IdealSheafData), f.SNC D ∧ I = ∏ i, D i := by
  refine ⟨fun h => ?_, ?_⟩
  · have := LocallyOfFiniteType.isLocallyNoetherian f
    have : IsNoetherian X := {}
    have : Fintype (Peaks I) := (finite_peaks I.support).fintype
    choose n z hz he using h
    choose e g using (fun x =>
      have := f.isRegularLocalRing x
      branches I x (hz x) (he x))
    have hs : f.SNC (pieces I) := by
      refine snc_iff_jets.mpr fun x => ⟨z x ∘ (e x).symm,
        (hz x).comp _ (e x).symm.injective, ?_⟩
      exact (e x).surjective.forall.mpr (fun i => by simpa using g x i)
    obtain ⟨m,D,hD,-,eq⟩ := prod_unfold hs
    refine ⟨m,D,hD,Eq.trans (ext_stalk ?_) eq⟩
    exact fun x => (he x).trans (stalk_aux _ (g x)).symm
  · rintro ⟨_,_,hs,rfl⟩
    exact local_of_labels hs

end

end OAI.NumberTheory.Transcendence.Geo.SmoothID
end

section
-- module Solutions.OAIQ843VT.Transcendence_Geo_Wedge_Basis
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bases for exterior powers

Transfer the Mathlib basis to `Wedge`. Also the volume isomorphism for
a finite free module with chosen basis.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Wedge

open Module Set

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {ι : Type*} {n a : ℕ}

lemma volume_smul (b : Basis (Fin n) R M) (x : Wedge R n M) :
    volume b x • wedge R n b = x :=
  (volume b).symm_apply_apply x

end OAI.NumberTheory.Transcendence.Wedge
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Groups_Tangent_Radical
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Derivations and radicals

In characteristic zero (algebras over ℚ), derivations preserving an ideal
preserve its minimal primes and radical.
-/

section

variable {A : Type*} [CommRing A] {I p : Ideal A}

theorem Ideal.exists_pow_mul_mem_of_mem_minimalPrimes (hp : p ∈ I.minimalPrimes)
    {x : A} (hx : x ∈ p) :
    ∃ (n : ℕ) (y : A), y ∉ p ∧ x ^ n * y ∈ I := by
  have hpr := hp.1.1
  by_contra h
  let S := Submonoid.powers x ⊔ p.primeCompl
  have hd : Disjoint (I : Set A) S := by
    refine Set.disjoint_left.mpr fun z hz hs => ?_
    obtain ⟨_, ⟨n, rfl⟩, y, hy, rfl⟩ := Submonoid.mem_sup.mp hs
    exact h ⟨n, y, hy, hz⟩
  obtain ⟨q, hq, hi, hdq⟩ := I.exists_le_prime_disjoint S hd
  have hqp : q ≤ p := fun _ hz => by
    by_contra hz'
    exact Set.disjoint_left.mp hdq hz ((show p.primeCompl ≤ S from le_sup_right) hz')
  have hpq : p ≤ q := hp.2 ⟨hq, hi⟩ hqp
  exact Set.disjoint_left.mp hdq (hpq hx) ((show Submonoid.powers x ≤ S from le_sup_left)
    (Submonoid.mem_powers x))

namespace Derivation

variable {R : Type*} [CommSemiring R] [Algebra R A]

theorem mapsTo_minimalPrime_of_charZero (D : Derivation R A A) (h : Set.MapsTo D I I)
    (hp : p ∈ I.minimalPrimes) (hc : ∀ n : ℕ, n ≠ 0 → (n : A) ∉ p) :
    Set.MapsTo D p p := by
  intro x hx
  obtain ⟨n, y, hy, he⟩ := Ideal.exists_pow_mul_mem_of_mem_minimalPrimes hp hx
  induction n generalizing y with
  | zero =>
    rw [pow_zero, one_mul] at he
    exact (hy (hp.1.2 he)).elim
  | succ n ih =>
    by_contra hn
    let z := (↑(n+1 : ℕ) : A) * D x * y + x * D y
    have hz : z ∉ p := by
      intro hz
      have hm := p.sub_mem hz (p.mul_mem_right (D y) hx)
      unfold z at hm
      rw [add_sub_cancel_right] at hm
      have hm' := (hp.1.1.mem_or_mem hm).resolve_right hy
      exact hn ((hp.1.1.mem_or_mem hm').resolve_left (hc _ (Nat.succ_ne_zero n)))
    refine hn (ih z hz ?_)
    have hD : _ ∈ I := h he
    rw [D.leibniz, D.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
      smul_eq_mul, Nat.add_sub_cancel] at hD
    unfold z
    convert hD using 1
    all_goals try with_reducible_and_instances rfl
    ring

variable [Algebra ℚ A]

theorem mapsTo_minimalPrime (D : Derivation R A A) (h : Set.MapsTo D I I)
    (hp : p ∈ I.minimalPrimes) : Set.MapsTo D p p := by
  apply D.mapsTo_minimalPrime_of_charZero h hp
  intro n hn hm
  have hu := (isUnit_iff_ne_zero.mpr ((Nat.cast_ne_zero (R := ℚ)).mpr hn)).map (algebraMap ℚ A)
  rw [_root_.map_natCast] at hu
  exact hp.1.1.ne_top (p.eq_top_of_isUnit_mem hm hu)

theorem mapsTo_of_minimalPrime (D : Derivation R A A)
    (hp : p ∈ minimalPrimes A) : Set.MapsTo D p p :=
  D.mapsTo_minimalPrime (I := ⊥) (by rintro x (hx : x = 0); rw [hx, map_zero]; exact rfl) hp

end Derivation
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Groups_Affine_Incidence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Irreducibility of incidence varieties

If a dominant map of irreducible complex affine varieties, out of a
normal source, induces no integral extension in the coordinate ring,
its self-incidence (fiber square) is irreducible after shrinking to a
suitable open set of the domain (`Regular.exists_irreducible_fiberSquare`).
The function field extension is regular, so two independent copies of
the generic point can be amalgamated over the base with no relations.
The locus of this pair contains every component of the incidence
dominant under both projections.

There's also some related algebra for relative integral closures. We
will want to apply this criterion to products in algebraic groups. If
the criterion does not work, a rank-minimizing argument will generate
a nontrivial isogeny. See in particular `bij_envelope`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set TensorProduct Function

section Tensor

variable {K F E : Type*} [Field K] [Field F] [Algebra K F] [Field E] [Algebra K E]

private lemma prime_sum [CharZero F]
    (halg : ∀ x : F, IsAlgebraic K x → ∃ c, algebraMap K F c = x)
    {p} (hp : p ∈ minimalPrimes (F ⊗[K] E))
    {ι : Type*} {b : ι → E} (hb : LinearIndependent K b)
    (s : Finset ι) (a : ι → F) (h : ∑ i ∈ s, a i ⊗ₜ[K] b i ∈ p) :
    ∀ i ∈ s, a i = 0 := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert j s hj ih =>
    by_cases hz : a j = 0
    · rw [Finset.sum_insert hj, hz, zero_tmul, zero_add] at h
      rw [Finset.forall_mem_insert]
      exact ⟨hz,ih a h⟩
    exfalso
    let d i := (a j)⁻¹ * a i
    have dj : d j = 1 := inv_mul_cancel₀ hz
    have hd : ∑ i ∈ insert j s, d i ⊗ₜ[K] b i ∈ p := by
      simpa [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, d]
        using p.mul_mem_left ((a j)⁻¹ ⊗ₜ[K] 1) h
    have he (D : Derivation K F F) : ∀ i ∈ insert j s, D (d i) = 0 := by
      have hw := (rDeriv D).mapsTo_of_minimalPrime hp hd
      rw [map_sum] at hw
      rw [Finset.forall_mem_insert]
      refine ⟨by simp [dj], ih (fun i => D (d i)) ?_⟩
      simpa [Finset.sum_insert hj, rDeriv, dj] using hw
    choose! c hc using fun i (hi : i ∈ insert j s) =>
      halg (d i) (FieldDerivation.isAlgebraic_iff_deriv_zero.mpr fun D => he D i hi)
    let r := ∑ i ∈ insert j s, c i • b i
    have hr : (1 : F) ⊗ₜ[K] r ∈ p := by
      convert hd using 1
      all_goals try with_reducible_and_instances rfl
      rw [tmul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← hc i hi, ← smul_tmul, Algebra.smul_def, mul_one]
    have rz : r = 0 := by
      by_contra hr'
      apply hp.1.1.ne_top
      exact p.eq_top_of_isUnit_mem hr ((isUnit_iff_ne_zero.mpr hr').map
        Algebra.TensorProduct.includeRight)
    have hj' := Finset.mem_insert_self j s
    have hz := linearIndependent_iff'.mp hb _ _ rz j hj'
    rw [← hc j hj', hz, map_zero] at dj
    exact zero_ne_one dj

lemma tensor_domain_of_regular [CharZero F]
    (halg : ∀ x : F, IsAlgebraic K x → ∃ c, algebraMap K F c = x) :
    IsDomain (F ⊗[K] E) := by
  obtain ⟨⟨p,hp⟩⟩ : Nonempty (minimalPrimes (F ⊗[K] E)) := Ideal.nonempty_minimalPrimes bot_ne_top
  suffices p = ⊥ by
    subst p
    exact @IsDomain.of_bot_isPrime _ _ hp.1.1
  refine le_bot_iff.mp fun x hx => ?_
  let b := Module.Free.chooseBasis K E
  let B := b.baseChange F
  let a := B.repr x
  have e : ∑ i ∈ a.support, a i ⊗ₜ[K] b i = x := by
    calc
      _ = ∑ i ∈ a.support, a i • B i := Finset.sum_congr rfl (fun i _ => by
        simp [B, smul_tmul'])
      _ = x := B.linearCombination_repr x
  have hz := prime_sum halg hp b.linearIndependent a.support a (e.symm ▸ hx)
  rw [← e, Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_tmul]]
  exact zero_mem _

end Tensor

end OAI.NumberTheory.Transcendence.Groups
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_LogFam_DifferentialSheaf
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.SFT.instMonoClosedImm _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.instTrans _root_.OAI.NumberTheory.Transcendence.LineBundle.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instCommGroup _root_.OAI.NumberTheory.Transcendence.LineBundle.instHasSMulStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.LineBundle.instInv _root_.OAI.NumberTheory.Transcendence.LineBundle.instMul _root_.OAI.NumberTheory.Transcendence.LineBundle.instOne _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Identification of our Kähler differential sheaf

After the established equivalence `Scheme.modEquivalence`, a Mathlib
presheaf derivation universal for maps to sheaves. (Not asserting
universality for presheaves.) Thus actual relative Kähler differentials.
-/

section
noncomputable section

namespace AlgebraicGeometry.Scheme

open OAI.NumberTheory.Transcendence CategoryTheory
open scoped RingSh.Realization

variable {X S : Scheme.{0}} (f : X ⟶ S)

namespace RelDerivation

variable {f} {M N P : X.Modules}

lemma post_id (d : RelDerivation f M) : d.post (𝟙 _) = d := by ext; rfl

lemma post_comp (d : RelDerivation f M) (u : M ⟶ N) (v : N ⟶ P) :
    d.post (u ≫ v) = (d.post u).post v := by ext; rfl

lemma universal_of_realized (d : RelDerivation f M)
    (h : ∀ N, Function.Bijective (d.post (N := X.modFunctor.obj N))) :
    d.Universal := by
  intro N
  let i : X.modFunctor.obj (X.modEquivalence.inverse.obj N) ≅ N := X.modEquivalence.counitIso.app N
  constructor
  · intro u v e
    rw [← cancel_mono i.inv]
    exact (h _).injective (by rw [post_comp, post_comp, e])
  · intro e
    obtain ⟨u, hu⟩ := (h _).surjective (e.post i.inv)
    exact ⟨u ≫ i.hom, by rw [post_comp, hu, ← post_comp, i.inv_hom_id, post_id]⟩

end RelDerivation

variable {f} {M N : ModSh.{0,0,0} X.𝒪} {P : PrelogSh X.𝒪} {Q : PrelogSh S.𝒪}
  {φ : Q.Map P f.map𝒪}

open Opposite

private lemma onApp_map (d : RelDerivation f (X.modFunctor.obj N)) {U V : X.Opens}
    (i : V ⟶ U) (a) :
    onApp d V (X.presheaf.map i.op a) = Sheets.Hom.res (onApp d U a) i :=
  d.d_map i.op a

private lemma toRel_bijective (φ : Q.Map P f.map𝒪) :
    Function.Bijective (fun δ : ODer φ N => toRel δ) := by
  constructor
  · intro δ ε e
    ext p a
    obtain ⟨U,x,s,rfl⟩ := X.𝒪.sheets.exists_sec a
    obtain ⟨a,rfl⟩ := (X.secEquiv U).surjective s
    exact congrArg (fun d => (onApp d U a).app p x) e
  · intro d
    let g : X.𝒪.sheets.Hom N.sheets :=
      Sheets.ofCharts (fun U s => onApp d U ((X.secEquiv U).symm s)) (by
        intro U V i s
        exact (congrArg (onApp d V) ((X.secEquiv V).symm_apply_eq.mpr (by
          rw [X.secEquiv_res, RingEquiv.apply_symm_apply]))).trans (onApp_map d i _))
    have h (U : X.Opens) (a) :
        g.comp (X.secEquiv U a) = onApp d U a :=
      (Sheets.ofCharts_comp _ _ _).trans (congrArg (onApp d U) ((X.secEquiv U).symm_apply_apply a))
    refine ⟨⟨g, ?_⟩, ?_⟩
    · intro p
      constructor
      · intro x y
        obtain ⟨U,v,s,t,rfl,rfl⟩ := Sheets.exists_sec₂ X.𝒪.sheets X.𝒪.sheets x y
        obtain ⟨a,rfl⟩ := (X.secEquiv U).surjective s
        obtain ⟨b,rfl⟩ := (X.secEquiv U).surjective t
        have e := h U (a + b)
        rw [map_add, map_add, ← h, ← h] at e
        exact congrArg (fun s => s.app p v) e
      · intro x y
        obtain ⟨U,v,s,t,rfl,rfl⟩ := Sheets.exists_sec₂ X.𝒪.sheets X.𝒪.sheets x y
        obtain ⟨a,rfl⟩ := (X.secEquiv U).surjective s
        obtain ⟨b,rfl⟩ := (X.secEquiv U).surjective t
        have e : g.comp (X.secEquiv U (a*b)) = (X.secEquiv U a) • onApp d U b +
            (X.secEquiv U b) • onApp d U a :=
          (h U (a*b)).trans (d.d_mul (X := op U) a b)
        rw [map_mul, ← h, ← h] at e
        exact congrArg (fun s => s.app p v) e
      · rintro _ ⟨x,rfl⟩
        obtain ⟨V,v,s,rfl⟩ := S.𝒪.sheets.exists_sec x
        obtain ⟨a,rfl⟩ := (S.secEquiv V).surjective s
        have e : g.comp (X.secEquiv (f ⁻¹ᵁ V) (f.app V a)) = 0 :=
          (h _ _).trans (d.d_app (X := op V) a)
        rw [f.secEquiv_app] at e
        exact congrArg (fun s => s.app p v) e
      · exact False.elim
    · ext U a; exact h _ _

theorem relativeDx_universal (h : φ.IsStrict) : (relativeDx φ).Universal := by
  refine (relativeDx φ).universal_of_realized (fun N => ?_)
  have hb : Function.Bijective
      (fun u : (DiffSh.rel φ).omega.Hom N => (relativeDx φ).post (X.modFunctor.map u)) :=
    (toRel_bijective φ).comp (DiffSh.ordinary_universal h _)
  exact (Function.Bijective.of_comp_iff _
    ⟨X.modFunctor.map_injective, X.modFunctor.map_surjective⟩).mp hb

end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ843VT.Transcendence_Schanuel_ThermalPrice_Operator
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Euclidean and operator norm basics.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
variable {I X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

@[simp] lemma eu_zero : eu (0 : X → ℂ) = 0 := norm_zero

@[simp] lemma eu_neg (x : X → ℂ) : eu (-x) = eu x := norm_neg (WithLp.toLp 2 x)

@[fun_prop] lemma continuous_eu : Continuous (eu (X := X)) := by unfold eu; fun_prop

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_AlgebraicPoint_FieldOfDefinition
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Algebraic points in the headline statements

We use actual scheme-theoretic points with values in an algebraic
closure (or other extension), and the actual intermediate field of
definition, the image of the residue field.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

namespace AlgPoint

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {X : Scheme.{0}} {π : X ⟶ Sp K}
variable (x : AlgPoint π Ω)

lemma support_desc : x.desc.support = x.support := by
  rw [← x.desc.support_map x.field.val.toRingHom, x.map_desc]

end AlgPoint
end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Scheme_Image
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scheme-theoretic images
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

open CategoryTheory.Limits in
theorem geomIntegral_of_schemeDominant {Z : Scheme.{u}} (g : Y ⟶ Z)
    [IsSchemeTheoreticallyDominant f] [QuasiCompact f] [IsIntegral Z] [Subsingleton Z]
    (h : GeometricallyIntegral (f ≫ g)) : GeometricallyIntegral g := by
  constructor
  intro K _ z P fst snd hp
  have : Flat fst := MorphismProperty.of_isPullback hp.flip inferInstance
  have := h.geometrically_isIntegral _ _ _ ((IsPullback.of_hasPullback f _).paste_vert hp)
  exact isIntegral_of_schemeDominant (pullback.snd f fst)

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Height_Metric
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSky _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearTower _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instScalarFOppositeObjPre _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.scalarTot _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instIsLinearCosimp _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.scalarGod _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
attribute [-simp] _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.comp_an _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.id_an _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.pt_conj _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.powMap_apply _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Formal properties of Weil heights

Including finite support of local formulas, group operations and pullback;
local estimates for any regular section along ultrafilters with center.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence Arith

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {L M : X.Line}

namespace HeightMetric

variable {F : Type} [Field F] [NumberField F]

lemma height_principal (s : X.Rawˣ) (x : X.pt F) :
    (principal s).height x = 0 :=
  Place.product_formula (x.eval s)

end HeightMetric

namespace IsWeil

variable {h k : X → ℝ}

lemma principal (s : X.Rawˣ) : IsWeil (X.principalLine s) (fun _ => 0) :=
  ⟨HeightMetric.principal s, 0, fun _ => by simp [HeightMetric.height_principal]⟩

lemma one : IsWeil (1 : X.Line) (fun _ => 0) := by
  simpa only [map_one] using principal (1 : X.Rawˣ)

lemma iso (hh : IsWeil L h) (e : L.Isomorphic M) : IsWeil M h := by
  obtain ⟨s, rfl⟩ := e
  simpa only [zero_add] using (principal s).mul hh

lemma pow (hh : IsWeil L h) (n : ℕ) : IsWeil (L ^ n) (fun x => n * h x) := by
  induction n with
  | zero => simpa using (one (X := X))
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using ih.mul hh

end IsWeil

variable (S : CenterSpec) {K : Type} [Field K] [NumberField K]

namespace IsWeil

include S

lemma lower_big {h : X → ℝ} (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π] (hL : Big L) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ C : ℝ,
      ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F), x.support ∉ Z → C ≤ h x.support := by
  obtain ⟨n, hn, s, hs, ⟨x, hx⟩, _⟩ := hL
  obtain ⟨C, hC⟩ := (hh.pow n).lower S π hs
  refine ⟨_, (X.unitOpen s).isOpen.isClosed_compl, ?_, C / n, fun y hy => ?_⟩
  · intro he
    exact he.ge (Set.mem_univ x) (hs.mem_unitOpen.mpr hx)
  · exact (div_le_iff₀' (by positivity)).mpr (hC y (hs.mem_unitOpen.mp (not_not.mp hy)))

end IsWeil

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Height_Formula
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The model formula computes Weil heights

* Finite-place valuations in a line model, independent of frame;
  the corresponding prices commute with field extension and
  satisfy the local height estimate.
* Thus model and Hermitian data give a height metric. Rewrite to
  the classical formula, show descent to closed points, and the
  characterization up to bounded error.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Filter Topology
open OAI.NumberTheory.Transcendence.Arith

section

namespace OAI.NumberTheory.Vojta.Geometry.LineModel

variable {K : Type} [Field K] [NumberField K]
  {X : Scheme.{0}} {π : X ⟶ Sp K} {L : X.Line}
  (m : LineModel π L)
  {F : Type} [Field F] [NumberField F]

/-- Compute the order with any local frame at the reduction. -/
lemma ord_any_frame (x : X.pt F) (w : FinPlace F) {a : F} (ha : a ≠ 0)
    {s : m.Y.Raw} (hs : m.line.RegAt (m.extPt x w).support s)
    (hs' : IsUnit (s (m.extPt x w).support)) :
    w.valuation F (a / (x.eval m.iso * (m.j.pt x).eval s)) =
      WithZero.exp (-m.ord x w a) :=
  (m.frame_price x w ha _ hs hs').mpr (m.ord_price x w ha)


/-! ### Combined metric and formula -/

end OAI.NumberTheory.Vojta.Geometry.LineModel
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LineBundle_Big
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSky _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearTower _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instScalarFOppositeObjPre _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.scalarTot _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instIsLinearCosimp _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.scalarGod _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.powMap_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.powMul_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.sectionOfReg_apply _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Big line bundles: basic API

High powers twisted by any fixed bundle have a section with nonempty affine unit locus
contained in any prescribed nonempty open (on an irreducible qcqs scheme).
-/

section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle Filter

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {L M : X.Line}

lemma Eff.qEff (h : Eff L) : QEff L := ⟨1, Nat.one_pos, by simpa⟩

lemma Big.qEff (h : Big L) : QEff L :=
  let ⟨d, hd, s, hs, hx, _⟩ := h
  ⟨d, hd, s, hs, hx⟩

lemma Big.of_isomorphic (h : Big L) (e : L.Isomorphic M) : Big M := by
  obtain ⟨d, hd, s, hs, ⟨x, hx⟩, ha⟩ := h
  obtain ⟨u, hu⟩ := isomorphic_iff.mp (e.pow d)
  refine ⟨d, hd, ?_⟩
  rw [← hu]
  exact ⟨u.val * s, reg_principalLine_mul.mpr hs,
    ⟨x, (Pi.isUnit_iff.mp u.isUnit x).mul hx⟩, by simpa⟩

lemma _root_.OAI.NumberTheory.Transcendence.LineBundle.Isomorphic.big_iff (e : L.Isomorphic M) :
    Big L ↔ Big M :=
  ⟨(·.of_isomorphic e), (·.of_isomorphic e.symm)⟩


lemma Big.pow (h : Big L) {n : ℕ} (hn : 0 < n) : Big (L ^ n) := by
  obtain ⟨d, hd, s, hs, ⟨x, hx⟩, ha⟩ := h
  refine ⟨d, hd, ?_⟩
  rw [pow_right_comm]
  exact ⟨s^n, hs.pow n, ⟨x, hx.pow n⟩, by rwa [X.unitOpen_pow _ hn.ne']⟩

lemma Big.of_pow {n : ℕ} (h : Big (L ^ n)) (hn : 0 < n) : Big L :=
  let ⟨d, hd, h⟩ := h
  ⟨n*d, Nat.mul_pos hn hd, by rwa [pow_mul]⟩

lemma big_pow_iff {n : ℕ} (hn : 0 < n) : Big (L ^ n) ↔ Big L :=
  ⟨(·.of_pow hn), (·.pow hn)⟩

lemma big_of_section {s : X.Raw} (hs : L.Reg s) (hx : ∃ x, IsUnit (s x))
    (ha : IsAffineOpen (X.unitOpen s)) : Big L :=
  ⟨1, Nat.one_pos, s, by rw [pow_one]; exact hs, hx, ha⟩

section

variable [Nonempty X]

lemma eff_one : Eff (1 : X.Line) := globallyGenerated_one.eff

lemma qEff_one : QEff (1 : X.Line) := eff_one.qEff

lemma _root_.OAI.NumberTheory.Transcendence.LineBundle.IsAmple.big (h : L.IsAmple) : Big L :=
  let x := Classical.ofNonempty
  let ⟨d, hd, s, hs, hx, ha⟩ := h.exists_affine x
  ⟨d, hd, s, hs, ⟨x, hx⟩, ha⟩

end

variable [IrreducibleSpace X]

lemma _root_.OAI.NumberTheory.Transcendence.LineBundle.Reg.isUnit_gen {s : X.Raw}
    (hs : L.Reg s) (hx : ∃ x, IsUnit (s x)) : IsUnit (s (genericPoint X)) := by
  obtain ⟨x, hx⟩ := hx
  exact hs.mem_unitOpen.mp (((genericPoint_spec X).mem_open_set_iff (X.unitOpen s).isOpen).mpr
    ⟨x, trivial, hs.mem_unitOpen.mpr hx⟩)

lemma Eff.exists_section (h : Eff L) : ∃ s : X.Raw, L.Reg s ∧ IsUnit (s (genericPoint X)) :=
  let ⟨s, hs, hx⟩ := h
  ⟨s, hs, hs.isUnit_gen hx⟩

lemma Eff.mul (h : Eff L) (h' : Eff M) : Eff (L*M) :=
  let ⟨_, hs, hx⟩ := h.exists_section
  let ⟨_, ht, hy⟩ := h'.exists_section
  ⟨_, hs.mul ht, genericPoint X, hx.mul hy⟩

lemma QEff.mul (h : QEff L) (h' : QEff M) : QEff (L*M) := by
  obtain ⟨m, hm, h⟩ := h
  obtain ⟨n, hn, h'⟩ := h'
  refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
  rw [mul_pow, pow_mul, Nat.mul_comm, pow_mul]
  exact (h.pow _).mul (h'.pow _)


lemma Big.mul_eff (h : Big L) (h' : Eff M) : Big (L*M) := by
  obtain ⟨d, hd, s, hs, hx, ha⟩ := h
  obtain ⟨t, ht, hy⟩ := (h'.pow d).exists_section
  exact ⟨d, hd, s*t, by rw [mul_pow]; exact hs.mul ht, ⟨_, (hs.isUnit_gen hx).mul hy⟩,
    by rw [Scheme.unitOpen_mul]; exact ht.isAffineOpen_inf ha⟩

lemma Big.mul_qEff (h : Big L) (h' : QEff M) : Big (L*M) := by
  obtain ⟨d, hd, h'⟩ := h'
  apply (big_pow_iff hd).mp
  rw [mul_pow]
  exact (h.pow hd).mul_eff h'

variable [CompactSpace X] [QuasiSeparatedSpace X]

-- Next two proofs adapted from Transcendence.Geo.Proj.AmplePowers.
-- As for IsAmple.exists_unitOpen_le, at the generic point.
lemma Big.exists_unitOpen_le (h : Big L) {U : X.Opens} (hU : genericPoint X ∈ U) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : X.Raw, (L^n).Reg s ∧ genericPoint X ∈ X.unitOpen s ∧
      IsAffineOpen (X.unitOpen s) ∧ X.unitOpen s ≤ U := by
  obtain ⟨d, hd, t, ht, hu, ha⟩ := h
  obtain ⟨b, hi, hb⟩ := ha.exists_basicOpen_le (⟨_, hU⟩ : U)
    (ht.mem_unitOpen.mpr (ht.isUnit_gen hu))
  obtain ⟨n, hn, s, hs, -, e⟩ :=
    ((eventually_gt_atTop 0).and (ht.eventually_extend_func (X.regOn_rawOf _ b))).exists
  rw [Scheme.unitOpen_rawOf, inf_eq_right.mpr (X.basicOpen_le b)] at e
  refine ⟨d*n, Nat.mul_pos hd hn, s, by rwa [pow_mul], ?_⟩
  rw [e]
  exact ⟨hb, ha.basicOpen b, hi⟩

lemma Big.exists_eventually_unitOpen (h : Big L) (M : X.Line)
    {U : X.Opens} (hx : genericPoint X ∈ U) :
    ∃ V : X.Opens, genericPoint X ∈ V ∧ IsAffineOpen V ∧ V ≤ U ∧
      ∀ᶠ n : ℕ in atTop, ∃ s : X.Raw, (L^n * M).Reg s ∧ X.unitOpen s = V := by
  let x := genericPoint X
  obtain ⟨u, hu⟩ := L.exists_frame' x
  obtain ⟨v, hv⟩ := M.exists_frame' x
  obtain ⟨W, hxW, hu⟩ := hu.exists_regOn
  obtain ⟨Z, hxZ, hv⟩ := hv.exists_regOn
  obtain ⟨d, hd, t, ht, hxt, ha, hi⟩ :=
    h.exists_unitOpen_le (show x ∈ U ⊓ W ⊓ Z from ⟨⟨hx, hxW⟩, hxZ⟩)
  refine ⟨_, hxt, ha, fun _ hy => (hi hy).1.1, eventually_of_progressions hd fun r => ?_⟩
  have hr : (L^r * M).RegOn (X.unitOpen t) (u ^ r * v).val := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val]
    exact fun _ hy => ((hu (hi hy).1.2).pow r).mul (hv (hi hy).2)
  filter_upwards [ht.eventually_extend hr] with n hn
  obtain ⟨s, hs, -, e⟩ := hn
  exact ⟨s, by rwa [pow_add, pow_mul, mul_assoc], by rw [e, Scheme.unitOpen_coe_unit, inf_top_eq]⟩

lemma Big.eventually_eff_big (h : Big L) (M : X.Line) :
    ∀ᶠ n : ℕ in atTop, Eff (L^n * M) ∧ Big (L^n * M) := by
  obtain ⟨V, hx, ha, -, h⟩ := h.exists_eventually_unitOpen M (U := ⊤) trivial
  filter_upwards [h] with n hn
  obtain ⟨s, hs, rfl⟩ := hn
  exact ⟨⟨s, hs, _, hs.mem_unitOpen.mp hx⟩, big_of_section hs ⟨_, hs.mem_unitOpen.mp hx⟩ ha⟩


lemma Big.pull_small (h : Big L) (f : Y ⟶ X) [IsDominant f] {U : X.Opens} {V : Y.Opens}
    (hU : genericPoint X ∈ U) (ha : IsAffineOpen V) (hle : f ⁻¹ᵁ U ≤ V) :
    Big (f.lineMap L) := by
  obtain ⟨d, hd, s, hs, hx, -, hi⟩ := h.exists_unitOpen_le hU
  obtain ⟨y, hy⟩ := f.denseRange.exists_mem_open (X.unitOpen s).isOpen ⟨_, hx⟩
  refine ⟨d, hd, ?_⟩
  rw [← map_pow]
  refine ⟨_, hs.pull f, ⟨y, (hs.mem_unitOpen.mp hy).map (f.mapOs y)⟩, ?_⟩
  have le : Y.unitOpen (f.rawMap s) ≤ V := by
    rw [← hs.preimage_unitOpen]
    exact fun _ hm => hle (hi hm)
  simpa only [inf_eq_right.mpr le] using (hs.pull f).isAffineOpen_inf ha

lemma Big.pull_isAffineHom (h : Big L) (f : Y ⟶ X) [IsDominant f] {U : X.Opens}
    (hU : genericPoint X ∈ U) [IsAffineHom (f ∣_ U)] :
    Big (f.lineMap L) := by
  obtain ⟨W, ha, hx, hi⟩ := exists_isAffineOpen_mem_and_subset hU
  change W ≤ U at hi
  refine h.pull_small f hx ?_ (le_refl _)
  have a : IsAffineOpen (U.ι ⁻¹ᵁ W) := by
    rw [← U.ι.isAffineOpen_iff_of_isOpenImmersion, U.ι.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_eq_right.mpr hi]
    exact ha
  have a' := a.preimage (f ∣_ U)
  have i : f ⁻¹ᵁ W ≤ f ⁻¹ᵁ U := fun _ hm => hi hm
  rwa [← Scheme.Hom.comp_preimage, morphismRestrict_ι, Scheme.Hom.comp_preimage,
    ← (f ⁻¹ᵁ U).ι.isAffineOpen_iff_of_isOpenImmersion,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.mpr i] at a'

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Height_LinearSystems
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.ptCoord_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_map _root_.AlgebraicGeometry.AffineSpace.ptCoord_pt_reindex _root_.AlgebraicGeometry.AffineSpace.pt_over _root_.AlgebraicGeometry.AffineSpace.pt_ptCoord _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.chartPoly_X _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.ProjectiveLine.mkPt_inj _root_.AlgebraicGeometry.ProjectiveLine.mkPt_map _root_.AlgebraicGeometry.ProjectiveLine.π_pt_mkPt _root_.AlgebraicGeometry.SFT.Hom.pt_map _root_.AlgebraicGeometry.SFT.Hom.pt_over _root_.AlgebraicGeometry.SFT.anConj_symm_val _root_.AlgebraicGeometry.SFT.anConj_val _root_.AlgebraicGeometry.SFT.comp_an _root_.AlgebraicGeometry.SFT.hom_inv_pt _root_.AlgebraicGeometry.SFT.id_an _root_.AlgebraicGeometry.SFT.inv_hom_pt _root_.AlgebraicGeometry.SFT.pt.cast_val _root_.AlgebraicGeometry.SFT.pt.map_val _root_.AlgebraicGeometry.SFT.pt_comp _root_.AlgebraicGeometry.SFT.pt_id _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.map_red_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.support_dualPt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.anConj_symm_val _root_.AlgebraicGeometry.Scheme.Hom.anConj_val _root_.AlgebraicGeometry.Scheme.Hom.anOf_val _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.anOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.anSq_val _root_.AlgebraicGeometry.Scheme.Hom.an_val _root_.AlgebraicGeometry.Scheme.Hom.coe_anOpenChart _root_.AlgebraicGeometry.Scheme.Hom.coe_ptOpenChart _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_source _root_.AlgebraicGeometry.Scheme.Hom.ptOpenChart_target _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.conj_conj _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalUnit_map _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.evalΓ_map _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes _root_.AlgebraicGeometry.Scheme.pt.ptRes_map_evalRes' _root_.AlgebraicGeometry.Scheme.pt.pt_conj _root_.AlgebraicGeometry.Scheme.pt.support_conj _root_.AlgebraicGeometry.Scheme.pt.support_ptRes _root_.AlgebraicGeometry.Scheme.pt.val_evalUnit _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LineBundle.powMap_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.sectionOfReg_apply _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Height comparisons for linear systems, and finiteness

Compare a Weil height with the ordinary absolute logarithmic projective
height of the values of a finite family of sections (upper bound for the
latter off base locus; equality up to bounded error in the basepoint-free
case). Use to control values of regular functions on a principal open,
by clearing denominators. Deduce our bigness bound and Northcott.
-/

open CategoryTheory AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence Arith

section

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}} {L : X.Line} {h : X → ℝ}
variable (S : CenterSpec) {ι : Type} [Finite ι] {s : ι → X.Raw}

namespace IsWeil

include S

lemma projective_le (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    (hs : ∀ j, L.Reg (s j)) :
    ∃ B : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
      (fun j => x.eval (s j)) ≠ 0 →
        projectiveHeight (fun j => x.eval (s j)) ≤ h x.support + B := by
  obtain ⟨m, C, hm⟩ := hh
  choose D hD using fun j => m.uniform_upper S π (hs j)
  obtain ⟨E, hE⟩ := (Set.finite_range D).bddAbove
  refine ⟨C + ∑ᶠ b, E b, ?_⟩
  intro F _ _ x hn
  let t := fun j => x.eval (s j)
  have ht := Set.finite_range t
  have : Nonempty ι := (Function.ne_iff.mp hn).nonempty
  have loc (v : Place F) :
      Real.log (v.abvMax t) - m.price x v ≤ E v.base := by
    obtain ⟨j, hj⟩ := v.exists_eq_abvMax ht
    rw [← hj]
    refine (hD j x v ?_).trans (hE (Set.mem_range_self j) v.base)
    exact v.abv.pos_iff.mp (hj.symm ▸ v.abvMax_pos ht hn)
  have glob := E.weighted_sub_le (Place.hasFiniteSupport_log_abvMax ht) (m.finite_price x) loc
  unfold Place.abvMax at glob
  rw [← Place.logHeight_eq t ht, ← projectiveHeight_eq ht, ← HeightMetric.height] at glob
  change projectiveHeight t ≤ _
  linarith only [glob, (abs_le.mp (hm x)).1]

/-- Agreement with projective height up to a bounded error. -/
lemma projective (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    (hs : L.Generates s) :
    ∃ B : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
      |h x.support - projectiveHeight (fun j => x.eval (s j))| ≤ B := by
  obtain ⟨A, hA⟩ := hh.projective_le S π hs.reg
  obtain ⟨m, C, hm⟩ := hh
  obtain ⟨D, hD⟩ := S.uniform π
    (fun x v b => m.price x v - Real.log (v.abvMax (fun j => x.eval (s j))) ≤ b)
    (fun _ _ _ _ le h => le_trans h le) (by
      intro I u F _ _ x v c hc
      obtain ⟨j, hj⟩ := hs.exists_isUnit c
      obtain ⟨E, hE⟩ := m.frame hc (hs.reg j c) hj
      refine ⟨E, ?_⟩
      filter_upwards [hE, hc.eventually_ne (hs.reg j c) hj] with i hi hn
      exact (sub_le_sub_left (Real.log_le_log ((v i).abv.pos hn)
        ((v i).le_abvMax (Set.finite_range fun k => (x i).eval (s k)) j)) _).trans (abs_le.mp hi).2)
  refine ⟨max A (C + ∑ᶠ b, D b), fun x => ?_⟩
  let t := fun j => x.eval (s j)
  have ht := Set.finite_range t
  have glob := D.weighted_sub_le (m.finite_price x) (Place.hasFiniteSupport_log_abvMax ht) (hD x)
  unfold Place.abvMax at glob
  rw [← Place.logHeight_eq t ht, ← projectiveHeight_eq ht, ← HeightMetric.height] at glob
  refine abs_le.mpr ⟨neg_le.mp (le_max_of_le_left ?_), le_max_of_le_right ?_⟩
  · rw [neg_sub, sub_le_iff_le_add']
    obtain ⟨j, hj⟩ := hs.exists_isUnit x.support
    exact hA x (Function.ne_iff.mpr ⟨j, (hj.map x.evalOs).ne_zero⟩)
  · change _ - projectiveHeight t ≤ _
    simpa only [sub_add_sub_cancel] using add_le_add (abs_le.mp (hm x)).2 glob

lemma eval_unitOpen (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    {p r : X.Raw} (hp : L.Reg p) (hr : X.RegOn (X.unitOpen p) r) :
    ∃ (n : ℕ) (_ : 0 < n) (C : ℝ),
      ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
        x.support ∈ X.unitOpen p → height (x.eval r) ≤ n * h x.support + C := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨n, hn, w, hw, he, _⟩ :=
    ((eventually_gt_atTop 0).and (hp.eventually_extend_func hr)).exists
  let g (i : Option Unit) := Option.elim i (p^n) (fun _ => w)
  have hg : ∀ i, (L^n).Reg (g i) := by
    rintro (_ | _)
    · exact hp.pow n
    · exact hw
  obtain ⟨C, hC⟩ := (hh.pow n).projective_le S π hg
  refine ⟨n, hn, C, ?_⟩
  intro F _ _ x hx
  let a := x.eval (p^n)
  have ha : a ≠ 0 := by
    unfold a
    rw [map_pow]
    exact pow_ne_zero _ ((hp.mem_unitOpen.mp hx).map x.evalOs).ne_zero
  let y (i : Option Unit) := Option.elim i (1 : F) (fun _ => x.eval r)
  have e : (fun i => x.eval (g i)) = fun i => a * y i := by
    funext i
    cases i with
    | none => exact (mul_one _).symm
    | some =>
      change x.eval w = x.eval (p^n) * x.eval r
      rw [← map_mul]
      exact x.eval_congr (he _ hx)
  change projectiveHeight y ≤ _
  rw [← projectiveHeight_mul (Set.finite_range _) ha, ← e]
  exact hC x (Function.ne_iff.mpr ⟨none, ha⟩)

lemma eval_big [IsIntegral X] (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    (hL : Big L) {r : X.Raw} (hr : X.RegAt (genericPoint X) r) :
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ∃ (n : ℕ) (_ : 0 < n) (C : ℝ),
      ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
        x.support ∉ Z → height (x.eval r) ≤ n * h x.support + C := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨U, hU, hr⟩ := hr.exists_regOn
  obtain ⟨m, hm, p, hp, hne, _, hle⟩ := hL.exists_unitOpen_le hU
  obtain ⟨n, hn, C, hC⟩ := (hh.pow m).eval_unitOpen S π hp (hr.mono hle)
  refine ⟨_, (X.unitOpen p).isOpen.isClosed_compl, ?_, n*m, Nat.mul_pos hn hm, C, fun x hx => ?_⟩
  · intro he
    exact he.ge (Set.mem_univ _) hne
  · rw [Nat.cast_mul, mul_assoc]
    exact hC x (not_not.mp hx)

variable {F : Type} [Field F] [NumberField F]

omit S in
private lemma finite_height (C : ℝ) : {a : F | height a ≤ C}.Finite := by
  refine (NumberField.finite_setOfPred_logHeight₁_le F (C * Module.finrank ℚ F)).subset ?_
  intro a (ha : height a ≤ C)
  rw [height_eq] at ha
  exact (div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos)).mp ha

lemma northcott_on (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    {p : X.Raw} (hp : L.Reg p) (ha : IsAffineOpen (X.unitOpen p)) (C : ℝ) :
    {x : X.pt F | x.support ∈ X.unitOpen p ∧ h x.support ≤ C}.Finite := by
  obtain ⟨c, he⟩ := AChart.exists_chart π ha
  have hr (i : c.I) : X.RegOn (X.unitOpen p) (c.z i) := he ▸ c.reg i
  choose n hn B hB using fun i => hh.eval_unitOpen S π hp (hr i)
  let read (x : X.pt F) := ((π.pt x).toRingHom, c.ev x)
  refine Set.Finite.of_finite_image (f := read) ?_ ?_
  · refine (Set.finite_univ.prod
      (Set.Finite.pi' (fun i => finite_height (n i * C + B i)))).subset ?_
    rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨Set.mem_univ _, fun i => (hB i x hx).trans (by gcongr)⟩
  · rintro x ⟨hx, _⟩ y ⟨hy, _⟩ e
    refine c.pt_ext (by rwa [he]) (by rwa [he]) ?_ (congrArg Prod.snd e)
    simpa [read] using congrArg (fun a => Sp.pt a.1) e

lemma northcott (hh : IsWeil L h) (π : X ⟶ Sp K) [IsProper π]
    (ha : L.IsAmple) (C : ℝ) :
    {x : X.pt F | h x.support ≤ C}.Finite := by
  obtain ⟨n, _, J, _, p, hp, ha⟩ := ha.exists_generates
  refine (Set.finite_iUnion fun i : J =>
    (hh.pow n).northcott_on S π (hp.reg i) (ha i) (n*C)).subset ?_
  intro x (hx : h _ ≤ C)
  obtain ⟨i, hi⟩ := hp.exists_isUnit x.support
  exact Set.mem_iUnion.mpr ⟨i, (hp.reg i).mem_unitOpen.mpr hi,
    mul_le_mul_of_nonneg_left hx (by positivity)⟩

end IsWeil

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Boundary
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSky _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearTower _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instScalarFOppositeObjPre _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.scalarTot _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instIsLinearCosimp _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.scalarGod _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAddCommGroupCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instAdditiveCarrierStalkToAbShSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instHasSMulStalkCarrierStalkToAbShSheetsSheets _root_.OAI.NumberTheory.Transcendence.ModSh.ProjectionFallback.instModuleStalkCarrierStalkToAbSh _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCoeFunForallSubmoduleStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instCompleteLattice _root_.OAI.NumberTheory.Transcendence.ModSh.Sub.instPartialOrder _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instAdditiveStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instCommRingStalkSelf _root_.OAI.NumberTheory.Transcendence.RingSh.ProjectionFallback.instHasMulStalkSelfSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddGroupWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommRing _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDistribMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instModule _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulAction _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instRing _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.PSpace.prod_lift_rawMap_relX _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.spCoord_ofSpCoord _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptOs_map _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs _root_.AlgebraicGeometry.Scheme.pt.ptOs_map_evalOs' _root_.AlgebraicGeometry.Scheme.pt.support_ptOs _root_.AlgebraicGeometry.Sp.eval_raw _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.twRegAt_one _root_.OAI.NumberTheory.Transcendence.ModSh.twRegOn_one _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Line of a boundary

`Cuts I L s` means the regular section `s` of `L` cuts out `I`.
For effective Cartier `I`, this characterizes the pair up to isomorphism.
We realize our chosen section and line, and compare under basic operations.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

open Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence LineBundle
open scoped nonZeroDivisors

variable {I J : X.IdealSheafData} {L M : X.Line} {s t : X.Raw}

namespace Cuts

lemma top : Cuts (X := X) ⊤ 1 1 where
  reg := by intro x; exact LineBundle.regAt_one _ x
  stalk := by simp

lemma isomorphic (hs : Cuts I L s) (ht : Cuts I M t) (h : I.IsCartier) :
    L.Isomorphic M :=
  have ⟨u, hr, _⟩ := hs.exists_iso ht h
  ⟨u, by rw [← hr.eq_principal, div_mul_cancel]⟩

end Cuts

lemma cartierLine_top : (cartierLine (X := X) ⊤).Isomorphic 1 :=
  (cuts_cartier isCartier_top).isomorphic Cuts.top isCartier_top

variable {D : Set X} {E : Set Y}

lemma cuts_boundary (h : (boundaryIdeal D).IsCartier) :
    Cuts (boundaryIdeal D) (boundaryLine D) (boundarySection D) :=
  cuts_cartier h

lemma boundaryIdeal_of_isClosed (hD : IsClosed D) :
    boundaryIdeal D = vanishingIdeal ⟨D, hD⟩ := by
  unfold boundaryIdeal
  congr 1
  ext x
  change x ∈ closure D ↔ x ∈ D
  rw [hD.closure_eq]

lemma boundaryIdeal_empty : boundaryIdeal (X := X) ∅ = ⊤ := by
  rw [boundaryIdeal_of_isClosed isClosed_empty]
  exact vanishingIdeal_bot

lemma boundaryLine_empty : (boundaryLine (X := X) ∅).Isomorphic 1 := by
  rw [boundaryLine, boundaryIdeal_empty]
  exact cartierLine_top

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Height_HeightAndCounting
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Model heights and truncated counting -/

open AlgebraicGeometry CategoryTheory NumberField
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry

theorem heightSpec : HeightSpec where
  toCenterSpec := centerSpec
  finite_price m := m.finite_price
  one := IsWeil.one
  iso := IsWeil.iso
  mul := IsWeil.mul
  div := IsWeil.div
  pow := IsWeil.pow
  pull := IsWeil.pull
  exists_height π _ L := by
    have cv := cvHeights π
    obtain ⟨h, hh, _⟩ := cv.exactHeight (cv.model L).some (cv.metric L).some
    exact ⟨h, hh⟩
  lower π _ _ _ hh := hh.lower centerSpec π
  lower_big π _ _ _ hh := hh.lower_big centerSpec π
  eval_big π _ _ _ hh := hh.eval_big centerSpec π
  northcott π _ _ _ hh ha := hh.northcott centerSpec π ha

end OAI.NumberTheory.Vojta.Geometry
end

section
-- module Solutions.OAIQ843VT.Vojta_Comparison_Counting
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passage for points and counting -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (heightCertificate AlgPoint ReductionModel)
open OAI.NumberTheory.Transcendence.Arith (FinPlace)

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ sp k}
variable {F : Type} [Field F] [Algebra k F]

variable [NumberField k]

omit [NumberField k] in
lemma fieldOfDefinition_subsingleton (x : AlgPt π) : Subsingleton (FieldOfDefinition x) := by
  constructor
  rintro ⟨a, n, _, y, h, m⟩ ⟨b, n', _, y', h', m'⟩
  obtain rfl : a = b := le_antisymm (m _ _ h') (m' _ _ h)
  obtain rfl : y = y' := Subtype.ext (congrArg Scheme.pt.hom
    (Scheme.pt.map_field_injective a.val.toRingHom
      (Scheme.pt.ext (h.trans h'.symm)) : schemePoint y = schemePoint y'))
  rfl

variable [NumberField F]

lemma good_iff (M : CountingModel π) (x : Pt π F) (w : FinPlace F) :
    Good M w ↔ w.comap (π.pt (schemePoint x)).toRingHom ∉ (model M).S := by
  rw [(points x).liesOver, Sp.toRingHom_pt]
  exact ⟨fun hg h => hg _ h rfl, fun h v hv e =>
    h ((IsDedekindDomain.HeightOneSpectrum.ext e :
      w.comap (algebraMap k F) = v).symm ▸ hv)⟩

lemma hit_iff (M : CountingModel π) (D : Set X) (x : Pt π F) (w : FinPlace F) :
    Hit M D x w ↔ (model M).contact D (schemePoint x) w :=
  and_congr (good_iff M x w)
    ⟨fun ⟨y, e, h⟩ => ⟨⟨y⟩, Scheme.pt.ext e, h⟩,
      fun ⟨y, e, h⟩ => ⟨y.hom, congrArg Scheme.pt.hom e, h⟩⟩

lemma count_eq (M : CountingModel π) (D : Set X) (x : Pt π F) :
    count M D x = (model M).count D (schemePoint x) := by
  classical
  unfold count Geometry.ReductionModel.count
  congr 1
  exact finsum_congr fun w => if_congr (hit_iff M D x w) rfl rfl

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Comparison_LineBundle
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsRingHomEvalOs' _root_.AlgebraicGeometry.Scheme.pt.instIsLocalHomOsSupportRingHomEvalOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passage to the Mathlib-only formulation: representation of lines -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped OAI.NumberTheory.Transcendence.RingSh.Realization

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (lineMeaning)
open Geometry.Bridge (sheaf trivialization eval)

variable {X Y : Scheme.{0}}
variable {L L' : X.Line} {M N : X.Modules}

lemma isLine_iff_exists_representation : IsLine M ↔ ∃ L, Represents L M :=
  (lineMeaning.cover M).symm.trans
    (exists_congr fun _ => ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩)

lemma represents_sheaf (L : X.Line) : Represents L (sheaf L) := ⟨Iso.refl _⟩

lemma Represents.line (h : Represents L M) : IsLine M := isLine_iff_exists_representation.mpr ⟨L, h⟩

lemma Represents.trans (h : Represents L M) (e : M ≅ N) : Represents L N :=
  let ⟨i⟩ := h; ⟨e.symm ≪≫ i⟩

lemma Represents.congr (h : Represents L M) (e : L.Isomorphic L') : Represents L' M := by
  obtain ⟨i⟩ := (lineMeaning.iso _ _).mp e
  obtain ⟨j⟩ := h
  exact ⟨j ≪≫ i⟩

lemma Represents.isomorphic (h : Represents L M) (h' : Represents L' M) : L.Isomorphic L' := by
  obtain ⟨i⟩ := h
  obtain ⟨j⟩ := h'
  exact (lineMeaning.iso _ _).mpr ⟨i.symm ≪≫ j⟩

lemma Represents.pull (h : Represents L M) (f : Y ⟶ X) : Represents (f.lineMap L) (pb f M) := by
  obtain ⟨i⟩ := h
  obtain ⟨j, _⟩ := lineMeaning.pullback f L
  exact ⟨(Scheme.Modules.pullback f).mapIso i ≪≫ j⟩

open MonoidalCategory in
lemma Represents.mul (h : Represents L M) (h' : Represents L' N) :
    Represents (L * L') (tensor M N) := by
  obtain ⟨i⟩ := h
  obtain ⟨j⟩ := h'
  obtain ⟨k⟩ := lineMeaning.tensor L L'
  let F := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let i' : presheaf M ≅ presheaf (sheaf L) :=
    (Scheme.Modules.toPresheafOfModules X).mapIso i
  let j' : presheaf N ≅ presheaf (sheaf L') :=
    (Scheme.Modules.toPresheafOfModules X).mapIso j
  exact ⟨F.mapIso (i' ⊗ᵢ j') ≪≫ k.symm⟩

lemma Represents.pow (h : Represents L M) (n : ℕ) : Represents (L ^ n) (tensorPow M n) := by
  unfold tensorPow
  induction n with
  | zero =>
    obtain ⟨i⟩ := lineMeaning.one X
    rw [pow_zero]
    exact ⟨i.symm⟩
  | succ n ih =>
    erw [pow_succ, Function.iterate_succ_apply']
    exact ih.mul h

/-! ### Stalk coordinates -/

open scoped Classical

theorem lift_global (e : M ≅ sheaf L) {r : X.Raw} (hr : L.Reg r) :
    ∃ s : Γ(M, ⊤), raw e s = r := by
  obtain ⟨s, h⟩ := lift_section (U := ⊤) e (hr.regOn _)
  exact ⟨s, funext fun x => h x trivial⟩

theorem raw_reg (e : M ≅ sheaf L) (s : Γ(M, ⊤)) : L.Reg (raw e s) :=
  fun _ => raw_regOn e s trivial

lemma change_basis {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A]
    (e f : A ≃ₗ[R] R) :
    ∃ u : R, IsUnit u ∧ ∀ a, f a = u * e a := by
  let g := e.symm.trans f
  have h (r : R) : g r = g 1 * r :=
    (by simpa using g.map_smul r 1 : g r = r * g 1).trans (mul_comm ..)
  refine ⟨g 1, isUnit_iff_exists_inv.mpr ⟨g.symm 1, ?_⟩, fun a => ?_⟩
  · rw [← h, g.apply_symm_apply]
  · rw [← h]
    simp [g]

lemma eval_mul (t : sheaf L ≅ sheaf L') (u : X.Rawˣ)
    (h : Geometry.Bridge.MulBy t u)
    {U : X.Opens} (s : Γ(sheaf L, U)) (x : X) (hx : x ∈ U) :
    eval L' (t.hom.app U s) x hx = u.val x * eval L s x hx := by
  change trivialization L' x (germ (sheaf L') _ _ _) = _
  rw [← stalkEquiv_germ]
  exact h ..

/-! ### Line of a divisor -/

lemma effectiveCartier_iff (D : X.IdealSheafData) : IsEffectiveCartier D ↔ D.IsCartier :=
  Scheme.IdealSheafData.isCartier_iff.symm

lemma lineOf_iff {D : X.IdealSheafData} (h : IsEffectiveCartier D) :
    LineOf D M ↔ Represents (Geometry.cartierLine D) M := by
  have hc := (effectiveCartier_iff D).mp h
  have cut := Geometry.cuts_cartier hc
  constructor
  · rintro ⟨hm, s, hs⟩
    obtain ⟨L, hL⟩ := isLine_iff_exists_representation.mp hm
    obtain ⟨e⟩ := hL
    have hL : Represents L M := ⟨e⟩
    refine hL.congr (cut.isomorphic ⟨raw_reg e s, fun x => ?_⟩ hc).symm
    obtain ⟨f, eq, _⟩ := hs x
    obtain ⟨u, hu, h⟩ := change_basis (coord e x) f
    erw [h, Ideal.span_singleton_mul_left_unit hu, raw_coord] at eq
    exact eq
  · intro h
    refine ⟨h.line, ?_⟩
    obtain ⟨e⟩ := h
    obtain ⟨s, hs⟩ := lift_global e cut.reg
    refine ⟨s, fun x => ⟨coord e x, ?_⟩⟩
    dsimp only
    erw [raw_coord, hs]
    exact ⟨cut.stalk x, (hc.principal x).of_le_span (cut.stalk x).le⟩

theorem lineFacts (X : Scheme.{0}) : LineFacts X where
  coords _ h := by
    obtain ⟨_, ⟨e⟩⟩ := isLine_iff_exists_representation.mp h
    exact ⟨coord e⟩
  frame M h x := by
    obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp h
    obtain ⟨u, hu⟩ := L.exists_frame' x
    obtain ⟨U, hx, hu⟩ := (lineMeaning.at_iff ..).mp hu
    obtain ⟨s, hs⟩ := lift_section e hu
    refine ⟨U, hx, s, fun y hy => ?_⟩
    rw [raw_generates e, hs y hy]
    exact Pi.isUnit_iff.mp u.isUnit y
  iso _ _ e h := by
    obtain ⟨_, h⟩ := isLine_iff_exists_representation.mp h
    exact (h.trans e).line
  pull f _ h := by
    obtain ⟨_, h⟩ := isLine_iff_exists_representation.mp h
    exact (h.pull f).line
  tensor_line _ _ h h' := by
    obtain ⟨_, h⟩ := isLine_iff_exists_representation.mp h
    obtain ⟨_, h'⟩ := isLine_iff_exists_representation.mp h'
    exact (h.mul h').line
  powers _ h n := by
    obtain ⟨_, h⟩ := isLine_iff_exists_representation.mp h
    exact (h.pow n).line
  divisor D h := ⟨_, fun _ => (lineOf_iff h).trans
    ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩⟩
  ideal I := ⟨fun _ => I.mem_support_iff_stalk_ne_top.not.trans not_not,
    fun y => (I.ker_mapOs_subschemeι y).symm⟩

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Comparison_Fibre
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stalk coordinates and their base change to a local ring -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped OAI.NumberTheory.Transcendence.RingSh.Realization

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry.Bridge (sheaf)

variable {X : Scheme.{0}} {M : X.Modules}

open OAI.NumberTheory.Transcendence.LineBundle in
/-- Changing a presentation by a unit realizes any prescribed family of stalk coordinates. -/
theorem present_coords (h : IsLine M) (b : StalkCoordinates M) :
    ∃ (L : X.Line) (e : M ≅ sheaf L), coord e = b := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp h
  choose v hv h using fun x => change_basis (coord e x) (b x)
  have hv' : IsUnit (v : X.Raw) := Pi.isUnit_iff.mpr hv
  let u := hv'.unit
  let L' := principal X.𝒪 u * L
  obtain ⟨t, ht⟩ := Geometry.lineMeaning.from_unit L L' u (principal_mul_eq_iff.mp rfl)
  refine ⟨_, e ≪≫ t, ?_⟩
  funext x
  ext a
  obtain ⟨U, hx, s, rfl⟩ := M.presheaf.exists_germ_eq a
  change coord (e ≪≫ t) x (germ M s x hx) = b x (germ M s x hx)
  rw [h, coord_eq, coord_eq]
  exact eval_mul t u ht _ _ _

open TensorProduct.AlgebraTensorModule in
theorem fibreFacts (b : StalkCoordinates M)
    {R : Type} [CommRing R] [IsLocalRing R] (x : sp R ⟶ X) :
    FibreFacts b x where
  coordinates := by
    let := (Scheme.stalkClosedPointTo x).hom.toAlgebra
    refine ⟨(TensorProduct.AlgebraTensorModule.congr (.refl R R) (b _)).trans
      (TensorProduct.AlgebraTensorModule.rid _ _ _), fun r a => ?_⟩
    rw [LinearEquiv.trans_apply, congr_tmul, rid_tmul, Algebra.smul_def, mul_comm]
    rfl
  unit s h g := ((generates_iff b _ _ _).mp g).map (Scheme.stalkClosedPointTo x).hom
  natural i _ _ s h := by
    let p : X.pt R := ⟨x⟩
    change ∃ h', value b s (p.map i).hom h' = i (value b s p.hom h)
    refine ⟨?_, ?_⟩
    · change (p.map i).support ∈ _
      rw [p.support_map]
      exact h
    erw [value_coord, value_coord, p.eval_map]

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Scheme_FunctionField
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Function field notation/API

`X.Fn` is mathlib's function field as a type. It is definitionally also the generic
stalk but given a distinct name for typeclass inference.

* `π.spFn` for a scheme over `Sp A` gives the hom `A →+* X.Fn`; induced algebra
  via `letI := π.spFn.toAlgebra`.
* `X.toFn x : X.Os x →+* X.Fn` generization.
* `X.ptFn : X.pt X.Fn` generic point.
-/

section
noncomputable section
open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]

variable (X) [IsIntegral X]

lemma support_ptFn : X.ptFn.support = genericPoint X :=
  pt.support_ptOs _

instance instIsDominantHomFnPtFn : IsDominant X.ptFn.hom := by
  rw [isDominant_iff]
  intro y
  exact ((genericPoint_spec X).specializes trivial).mem_closed isClosed_closure
    (subset_closure ⟨_, X.support_ptFn⟩)

variable {X}

namespace Hom

lemma pt_ptFn_sp (π : X ⟶ Sp A) : π.pt X.ptFn = Sp.pt π.spFn := π.pt_ptOs_sp _

@[reassoc]
lemma ptFn_comp_sp (π : X ⟶ Sp A) : X.ptFn.hom ≫ π = Sp.map π.spFn :=
  congrArg Scheme.pt.hom π.pt_ptFn_sp

open Scheme.pt

end Hom
end AlgebraicGeometry.Scheme
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LineBundle_SectionOperations
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rational sections API

Key identities:
* `RegAt.toFn`: the stalk value of a section equals the generic value times `coeff`.
* `regular_iff`: a rational section is regular iff represented on a neighborhood.
* `regular_everywhere_iff`: rational sections regular everywhere are sections.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

namespace AlgebraicGeometry.Scheme

lemma toFn_inv_mem (X : Scheme.{0}) [IsIntegral X] {x : X} {a : X.Os x} (ha : IsUnit a) :
    (X.toFn x a)⁻¹ ∈ X.fnLocal x := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  exact ⟨b, (inv_eq_of_mul_eq_one_right <| by rw [← map_mul, hb, map_one]).symm⟩

end AlgebraicGeometry.Scheme

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {L M : X.Line} {x : X} {s t : X.Raw} {f g : X.Fn}

lemma coeff_inv (L : X.Line) (x : X) :
    L⁻¹.coeff x = (L.coeff x)⁻¹ := map_inv (coeffHom x) L

lemma Regular.mul (hf : L.Regular x f) (hg : M.Regular x g) :
    (L * M).Regular x (f * g) := by
  rw [Regular, coeff_mul, mul_mul_mul_comm]
  exact mul_mem hf hg

lemma RegAt.regular_inv (hs : L.RegAt x s) (hu : IsUnit (s x)) :
    L⁻¹.Regular x (X.atGen s)⁻¹ := by
  rw [Regular, coeff_inv, ← mul_inv, ← hs.toFn]
  exact X.toFn_inv_mem hu

end OAI.NumberTheory.Transcendence.LineBundle

open OAI.NumberTheory.Transcendence.LineBundle
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LineBundle_RationalFunctions
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instHasScalarCarrierStalkSheets _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarConstOfModule _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarPullAb _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSky _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearTower _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instScalarFOppositeObjPre _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.scalarTot _root_.OAI.NumberTheory.Transcendence.CxSh.instHasScalarCarrierEStalkSheets _root_.OAI.NumberTheory.Transcendence.CxSh.instIsLinearCosimp _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarConstOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPresheaf _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarFOppositeObjPushPre _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarPullCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarSectionCx _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarTermOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.scalarGod _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instAddCommGroupPush _root_.OAI.NumberTheory.Transcendence.Geom.instAdditivePushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instHasScalarPushPushSheets _root_.OAI.NumberTheory.Transcendence.Geom.instModulePush _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.Geom.scalarPushAb _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.instCoeFunForallAlternatingMapStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.instCoeFunForallMultilinearMapStalkStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarConst _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarInt _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarNat _root_.OAI.NumberTheory.Transcendence.Sheets.instHasScalarPtPullSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instScalarSMulHom _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.assocCxScalar _root_.OAI.NumberTheory.Transcendence.Site.instAddAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instAddCommGroupAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiber _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instNSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instNegAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZSMulAbStalk _root_.OAI.NumberTheory.Transcendence.Site.instZeroAbStalk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.AffineSpace.eval_pt_raw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfRaw _root_.AlgebraicGeometry.AffineSpace.rawMap_homOfVector _root_.AlgebraicGeometry.AffineSpace.rawMap_map _root_.AlgebraicGeometry.AffineSpace.rawMap_reindex _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.Scheme.Hom.Tangent.add_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.neg_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_add _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_base _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_one _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sub _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_zero _root_.AlgebraicGeometry.Scheme.Hom.Tangent.smul_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.sub_raw _root_.AlgebraicGeometry.Scheme.Hom.Tangent.zero_raw _root_.AlgebraicGeometry.Scheme.Hom.dPt_raw _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.Hom.relD_raw _root_.AlgebraicGeometry.Scheme.Hom.vertIncl_raw _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.IdealSheafData.map_germOs_ideal _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_bot _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_comap _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_iSup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_inf _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_ofStalk _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_prod _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_radical _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_sup _root_.AlgebraicGeometry.Scheme.IdealSheafData.stalk_top _root_.AlgebraicGeometry.Scheme.pt.evalOs'_ptRes _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Scheme.pt.eval_ptRes _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Linear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.Semilinear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_cell _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.id_onSection _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.linear_id _root_.OAI.NumberTheory.Transcendence.AbSh.Arrow.single_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Linear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Linear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Semilinear.HLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.Semilinear.HOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.add_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.arrow_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_H _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_cell _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.id_onSection _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.linear_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.single_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.single_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.single_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_add _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_comp _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_id _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sky_zero _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_H _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_cell _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d0 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_d1 _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zero_onSection _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.AbSh.ShortExact.connLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.ShortExact.connOnLinear_apply _root_.OAI.NumberTheory.Transcendence.AbSh.hZeroOn_smul _root_.OAI.NumberTheory.Transcendence.AbSh.hZero_smul _root_.OAI.NumberTheory.Transcendence.AbSh.mkQ_eq_zero _root_.OAI.NumberTheory.Transcendence.AbSh.resH_id _root_.OAI.NumberTheory.Transcendence.AbSh.resH_smul _root_.OAI.NumberTheory.Transcendence.AbSh.res_id _root_.OAI.NumberTheory.Transcendence.AbSh.res_smul _root_.OAI.NumberTheory.Transcendence.AbSh.sectionEquivOn_smul _root_.OAI.NumberTheory.Transcendence.AbSh.sectionEquiv_smul _root_.OAI.NumberTheory.Transcendence.AbSh.single.fromConst_toConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.fromPull_toPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_fromConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_fromPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_mk _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_toConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_toPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.linear_val _root_.OAI.NumberTheory.Transcendence.AbSh.single.mk_val _root_.OAI.NumberTheory.Transcendence.AbSh.single.toConst_fromConst _root_.OAI.NumberTheory.Transcendence.AbSh.single.toPull_fromPull _root_.OAI.NumberTheory.Transcendence.AbSh.single.val_mk _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_H _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_HOn _root_.OAI.NumberTheory.Transcendence.AbSh.smulMap_app _root_.OAI.NumberTheory.Transcendence.AbSh.δ_aug _root_.OAI.NumberTheory.Transcendence.AbSh.δ_smul _root_.OAI.NumberTheory.Transcendence.AbSh.δ_δ _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.Arrow.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.const_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.ofSections_sections _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.post_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_app _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.pre_id _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.sections_ofSections _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.app'_rfl _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.cxHom_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.deg0_rawMap_val _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_constants _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_cx _root_.OAI.NumberTheory.Transcendence.CDGASh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.CDGASh.constMap_id _root_.OAI.NumberTheory.Transcendence.CDGASh.cxOfConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.cxToConst_comp _root_.OAI.NumberTheory.Transcendence.CDGASh.ofOnly_onlyLift _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyLift_ofOnly _root_.OAI.NumberTheory.Transcendence.CDGASh.onlyMap_id _root_.OAI.NumberTheory.Transcendence.Coeffs.linear_atPt _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_base _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.IsPull.factor_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.arrow_vertical _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.dataHead_map _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.dataTail_map _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.global_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.god_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.isPull_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Arrow.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.binv_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_binv _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_ker _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.dataHead_map _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.dataTail_map _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.god_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.god_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ker_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.linear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapQuot_π _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.mapsTo_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.onCochains_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.onCochains_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.push_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.range_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.restrict_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.rg_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.rg_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.semilinear_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_add _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.step_zero _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.ι_restrict _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.pack_unpack _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.unpack_pack _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.comap_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.descArrow_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.desc_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.inclusion_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_ι _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.linear_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.map_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.projection_π _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.pull_stalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_inclusion _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_lift _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.ι_liftArrow _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.pack_unpack _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.unpack_pack _root_.OAI.NumberTheory.Transcendence.CxSh.cochainPack_unpack _root_.OAI.NumberTheory.Transcendence.CxSh.cochainUnpack_pack _root_.OAI.NumberTheory.Transcendence.CxSh.dataHead_mkData _root_.OAI.NumberTheory.Transcendence.CxSh.dataHead_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.dataTail_mkData _root_.OAI.NumberTheory.Transcendence.CxSh.dataTail_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.eval_scalar _root_.OAI.NumberTheory.Transcendence.CxSh.extract_coact _root_.OAI.NumberTheory.Transcendence.CxSh.projCol_inclCol _root_.OAI.NumberTheory.Transcendence.CxSh.projCol_reindex _root_.OAI.NumberTheory.Transcendence.CxSh.resOpen_refl _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.homMk_scal _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.map_app _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.omegaMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Allows.pieceMap_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.Over.constMap_app_val _root_.OAI.NumberTheory.Transcendence.DiffSh.base_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.exteriorPiece_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.gen_stalk _root_.OAI.NumberTheory.Transcendence.DiffSh.lift_app _root_.OAI.NumberTheory.Transcendence.DiffSh.wedge_stalk _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.comp_inv _root_.OAI.NumberTheory.Transcendence.Geom.Trans.id_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.inv_comp _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_app _root_.OAI.NumberTheory.Transcendence.Geom.Trans.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.Geom.counitAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.counit_add _root_.OAI.NumberTheory.Transcendence.Geom.counit_scalar _root_.OAI.NumberTheory.Transcendence.Geom.counit_zero _root_.OAI.NumberTheory.Transcendence.Geom.fromPushSec_pushSec _root_.OAI.NumberTheory.Transcendence.Geom.isPull_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.linear_pullCxArrow _root_.OAI.NumberTheory.Transcendence.Geom.pullCxArrow_base _root_.OAI.NumberTheory.Transcendence.Geom.pushGermAdd_apply _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_add _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_neg _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_scalar _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_sub _root_.OAI.NumberTheory.Transcendence.Geom.pushGerm_zero _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_app _root_.OAI.NumberTheory.Transcendence.Geom.pushSec_fromPushSec _root_.OAI.NumberTheory.Transcendence.Geom.pushSection_sectionsPush _root_.OAI.NumberTheory.Transcendence.Geom.sectionsPush_pushSection _root_.OAI.NumberTheory.Transcendence.Geom.transpose_add _root_.OAI.NumberTheory.Transcendence.Geom.transpose_zero _root_.OAI.NumberTheory.Transcendence.LineBundle.powMap_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.powMul_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.sectionOfReg_apply _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.pull_affineMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_postcomp _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Alt.toMulti_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.piCongrRight_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.prodCongr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inl _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_inr _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.coprod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.curry_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_H _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_HOn _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lift_curry _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.lsum_single _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.piMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.pi_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prodMap_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.prod_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sum_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_H _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_HOn _root_.OAI.NumberTheory.Transcendence.ModSh.Map.exterior_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.piMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.pi_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prodMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.prod_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.tensor_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Multi.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.applySections_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.curry_lift _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.flip_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.lift_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Pairing.smul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorOne_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.exteriorZero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.fst_prod _root_.OAI.NumberTheory.Transcendence.ModSh.fst_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.inr_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.piSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodOver_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSec_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_fst _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_snd _root_.OAI.NumberTheory.Transcendence.ModSh.prodSections_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.proj_pi _root_.OAI.NumberTheory.Transcendence.ModSh.proj_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.single_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.snd_prod _root_.OAI.NumberTheory.Transcendence.ModSh.snd_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorAssoc_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorComm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorLid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorRid_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tensorTwist_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.tmul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeMul_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.wedgeSh_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.comp_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Arrow.id_comp _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.lift_rawMap _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.comm _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.post_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_id _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pre_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.comp_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_arrow _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.id_raw _root_.OAI.NumberTheory.Transcendence.PLRingSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.descOf_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.IsStrict.desc_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.castBase_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comm_raw _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.id_stalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.ofInj_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.over_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.post_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.pre_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.sections_map_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.stalk'_rfl _root_.OAI.NumberTheory.Transcendence.PrelogSh.eval_map _root_.OAI.NumberTheory.Transcendence.PrelogSh.over_α_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.pow_app _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.restrictStalk_restrictModHom _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.comp_inv _root_.OAI.NumberTheory.Transcendence.Site.Gen.IsIso.inv_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_chart _root_.OAI.NumberTheory.Transcendence.Site.Gen.act_const _root_.OAI.NumberTheory.Transcendence.Site.Gen.cast_rfl _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_id _root_.OAI.NumberTheory.Transcendence.Site.Gen.comp_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_act _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_comp _root_.OAI.NumberTheory.Transcendence.Site.Gen.id_on _root_.OAI.NumberTheory.Transcendence.Site.Gen.ofEq_rfl _root_.OAI.NumberTheory.Transcendence.TraySh.Map.app'_rfl
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bigness and rational functions

We include the bridge to full Iitaka dimension:
`big_iff`: some positive power has a nonzero section, and
the function field is algebraic over the ratio field of sections
(ratios taken among sections of the same power).

Key to the algebraic ⇒ big direction: each non-generic point has
a nonzero section of some power vanishing there. Else the ratio field
would be contained in the local ring and then the latter would be
a field. Now use constructible-compactness to cover the complement
of a nonempty affine by finitely many such vanishing loci.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.LineBundle Filter

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} [IsIntegral X] {L : X.Line}

lemma eff_iff_atGen :
    Eff L ↔ ∃ s : X.Raw, L.Reg s ∧ X.atGen s ≠ 0 := by
  constructor
  · intro h
    obtain ⟨s, hs, hx⟩ := h.exists_section
    exact ⟨s, hs, (show IsUnit (X.atGen s) from hx).ne_zero⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨s, hs, genericPoint X, (isUnit_iff_ne_zero (a := X.atGen s)).mpr hx⟩

section

variable [CompactSpace X] [QuasiSeparatedSpace X]

lemma Big.ratio (h : Big L) (f : X.Fn) :
    ∃ (n : ℕ) (s t : X.Raw), (L^n).Reg s ∧ (L^n).Reg t ∧
      X.atGen s ≠ 0 ∧ X.atGen t = f * X.atGen s := by
  obtain ⟨r, hr, he⟩ := X.exists_regAt (x := genericPoint X) f
  obtain ⟨U, hx, hr⟩ := hr.exists_regOn
  obtain ⟨d, _, s, hs, hx, _, hi⟩ := h.exists_unitOpen_le hx
  obtain ⟨n, t, ht, heq, _⟩ := (hs.eventually_extend_func (t := r) (fun x h => hr x (hi h))).exists
  refine ⟨d*n, s^n, t, ?_⟩
  rw [pow_mul, map_pow]
  have nz : IsUnit (X.atGen s) := hs.mem_unitOpen.mp hx
  refine ⟨hs.pow _, ht, pow_ne_zero _ nz.ne_zero, ?_⟩
  rw [mul_comm, ← show X.atGen r = f from he]
  exact heq _ hx

lemma Big.eventually_ratios (h : Big L) (M : X.Line) {S : Set X.Fn} (hS : S.Finite) :
    ∀ᶠ n : ℕ in atTop, ∃ s : X.Raw, (L^n * M).Reg s ∧ X.atGen s ≠ 0 ∧
      ∀ f ∈ S, ∃ t : X.Raw, (L^n * M).Reg t ∧ X.atGen t = f * X.atGen s := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    filter_upwards [h.eventually_eff_big M] with n hn
    obtain ⟨s, hs, hx⟩ := eff_iff_atGen.mp hn.1
    exact ⟨s, hs, hx, by simp⟩
  | @insert f S _ _ ih =>
    obtain ⟨d, s₀, t₀, hs₀, ht₀, hx₀, he₀⟩ := h.ratio f
    refine eventually_of_add d ?_
    filter_upwards [ih] with n hn
    obtain ⟨s, hs, hx, h⟩ := hn
    rw [pow_add, mul_assoc]
    refine ⟨_, hs₀.mul hs, by rw [map_mul]; exact mul_ne_zero hx₀ hx, ?_⟩
    rintro g (rfl|hg)
    · exact ⟨_, ht₀.mul hs, by rw [map_mul, he₀, mul_assoc, map_mul]⟩
    · obtain ⟨t, ht, he⟩ := h g hg
      exact ⟨_, hs₀.mul ht, by rw [map_mul, he, map_mul, mul_left_comm]⟩

end

lemma Big.ratioField_eq_top [CompactSpace X] [QuasiSeparatedSpace X]
    (h : Big L) : ratioField L = ⊤ :=
  top_unique fun f _ => h.ratio f

private lemma field_of_ratios {R F : Type} [CommRing R] [Field F] [Algebra R F]
    (hinj : Function.Injective (algebraMap R F))
    (E : Subfield F) (h : Algebra.IsAlgebraic E F)
    (hsub : ∀ x ∈ E, ∃ r, algebraMap R F r = x) : IsField R := by
  let e : R ≃+* (algebraMap R F).range :=
    RingEquiv.ofBijective (algebraMap R F).rangeRestrict
      ⟨fun _ _ hr => hinj (congrArg Subtype.val hr), RingHom.rangeRestrict_surjective _⟩
  let i : E →+* (algebraMap R F).range :=
    (algebraMap E F).codRestrict _ (fun x => hsub x x.property)
  let := (e.symm.toRingHom.comp i).toAlgebra
  have : IsScalarTower E R F :=
    .of_algebraMap_eq fun x =>
      congrArg Subtype.val (e.apply_symm_apply (i x)).symm
  have : Algebra.IsIntegral R F := Algebra.IsIntegral.tower_top E
  exact isField_of_isIntegral_of_isField hinj (Field.toIsField F)

private lemma exists_nonunit (halg : Algebra.IsAlgebraic (ratioField L) X.Fn)
    (x : X) (hx : x ≠ genericPoint X) :
    ∃ (n : ℕ) (s : X.Raw), (L^n).Reg s ∧ X.atGen s ≠ 0 ∧ ¬ IsUnit (s x) := by
  by_contra! bad
  have hfield : IsField (X.Os x) := by
    apply @field_of_ratios (X.Os x) X.Fn _ _ (X.instAlgebraOsFn x)
      (X.toFn_injective x) (ratioField L) halg
    rintro f ⟨n, s, t, hs, ht, nz, he⟩
    have r := (ht x).regular.mul ((hs x).regular_inv (bad n s hs nz))
    rw [mul_inv_cancel, regular_one, he, mul_assoc, mul_inv_cancel₀ nz, mul_one] at r
    exact r
  let := hfield.toField
  have eq := Scheme.pt.support_map (X.ptOs x) (X.toFn x)
  rw [Scheme.map_toFn, Scheme.support_ptFn, Scheme.pt.support_ptOs] at eq
  exact hx eq.symm

variable [CompactSpace X] [QuasiSeparatedSpace X]

theorem big_of_isAlgebraic (hq : QEff L)
    (halg : Algebra.IsAlgebraic (ratioField L) X.Fn) : Big L := by
  obtain ⟨U, ha, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  let I := {s : X.Raw // ∃ n : ℕ, (L^n).Reg s ∧ X.atGen s ≠ 0}
  obtain ⟨d, hd, h⟩ := hq
  obtain ⟨u, hu, hux⟩ := eff_iff_atGen.mp h
  have : Nonempty I := ⟨u, d, hu, hux⟩
  let Z := WithConstructibleTopology X
  let w : Z → X := fun z => z.ofTopology
  have bad : IsCompact ((w ⁻¹' U)ᶜ) := by
    apply IsClosed.isCompact
    apply IsOpen.isClosed_compl
    apply WithConstructibleTopology.isOpen_iff.mpr
    exact ha.isCompact.isOpen_constructibleTopology_of_isOpen U.isOpen
  let V (i : I) : Set Z := (w ⁻¹' (X.unitOpen i.val))ᶜ
  have ho : ∀ i, IsOpen (V i) := by
    rintro ⟨s, n, hs, _⟩
    apply WithConstructibleTopology.isOpen_iff.mpr
    change @IsOpen X (constructibleTopology X) (↑(X.unitOpen s) : Set X)ᶜ
    apply IsCompact.isOpen_constructibleTopology_of_isClosed _
      (X.unitOpen s).isOpen.isClosed_compl
    simpa only [compl_compl] using hs.isCompact
  have cover : (w ⁻¹' U)ᶜ ⊆ ⋃ i, V i := by
    intro z hz
    have ne : w z ≠ genericPoint X := fun e => hz (show w z ∈ U from e.symm ▸ hx)
    obtain ⟨n, s, hs, hsx, hs'⟩ := exists_nonunit halg (w z) ne
    apply Set.mem_iUnion.mpr
    exact ⟨⟨s, n, hs, hsx⟩, mt hs.mem_unitOpen.mp hs'⟩
  have dir : Directed (· ⊆ ·) V := by
    rintro ⟨s, n, hs, hsx⟩ ⟨t, m, ht, htx⟩
    refine ⟨⟨s*t, n+m, by rw [pow_add]; exact hs.mul ht, by
      rw [map_mul]; exact mul_ne_zero hsx htx⟩, ?_⟩
    suffices X.unitOpen (s*t) ≤ X.unitOpen s ⊓ X.unitOpen t from
      ⟨fun _ h hh => h (this hh).1, fun _ h hh => h (this hh).2⟩
    exact (X.unitOpen_mul ..).le
  obtain ⟨⟨s, n, hs, hsx⟩, hsU⟩ := bad.elim_directed_cover V ho cover dir
  have le : X.unitOpen s ≤ U := by
    intro x hx
    exact by_contra fun hn => hsU (a := .toTopology _ x) hn hx
  have as : IsAffineOpen (X.unitOpen s) := by
    simpa only [inf_eq_right.mpr le] using hs.isAffineOpen_inf ha
  refine ⟨n+d, by omega, s*u, by rw [pow_add]; exact hs.mul hu,
    ⟨genericPoint X, ?_⟩, by rw [Scheme.unitOpen_mul]; exact hu.isAffineOpen_inf as⟩
  exact (isUnit_iff_ne_zero (a := X.atGen (s*u))).mpr
    (by rw [map_mul]; exact mul_ne_zero hsx hux)

theorem big_iff :
    Big L ↔ QEff L ∧ Algebra.IsAlgebraic (ratioField L) X.Fn := by
  refine ⟨fun h => ⟨h.qEff, ?_⟩, fun h => big_of_isAlgebraic h.1 h.2⟩
  rw [h.ratioField_eq_top]
  exact ⟨fun x => isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : Subfield X.Fn))⟩

omit [CompactSpace X] [QuasiSeparatedSpace X] in
lemma not_big_one [Nontrivial X] {K : Type} [Field K]
    (π : X ⟶ Sp K) [IsProper π] : ¬ Big (1 : X.Line) := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  intro h
  obtain ⟨x, hx⟩ := exists_ne (genericPoint X)
  obtain ⟨n, s, hs, hsη, hsx⟩ := exists_nonunit (big_iff.mp h).2 x hx
  rw [one_pow] at hs
  obtain ⟨a, ha⟩ := Scheme.RegOn.exists_section (X := X) (U := ⊤)
    (hs.regOn _).scheme
  have hne : a ≠ 0 := fun e => hsη (show s (genericPoint X) = 0 by
    rw [← ha _ trivial, e, map_zero])
  let := (isField_of_universallyClosed K π).toField
  apply hsx
  rw [← ha _ trivial]
  exact (isUnit_iff_ne_zero.mpr hne).map _

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Scheme_FunctionFieldExtension
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Function field lemmas (finite generation, proper case extension)
-/

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

variable {A : Type} [CommRing A] {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Sp A)

lemma essFiniteType_spFn [LocallyOfFinitePresentation π] :
    letI := π.spFn.toAlgebra
    Algebra.EssFiniteType A X.Fn := by
  change π.spFn.EssFiniteType
  rw [← Sp.toRingHom_pt π.spFn, ← π.pt_ptFn_sp]
  exact (π.fpAt (genericPoint X)).essFiniteType_affine

lemma extends_ptFn [IsProper π] (V : ValuationSubring X.Fn)
    (h : ∀ a, π.spFn a ∈ V) :
    ∃ x : X.pt V, x.map (algebraMap V X.Fn) = X.ptFn := by
  obtain ⟨x, -, hx⟩ := (π.existsUnique_val (Sp.pt (π.spFn.codRestrict V h)) X.ptFn
    (by rw [π.pt_ptFn_sp, Sp.pt_map]; rfl)).exists
  exact ⟨x, hx⟩

end AlgebraicGeometry.Scheme.Hom
end

section
-- module Solutions.OAIQ843VT.Vojta_ValuativeCriterion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The valuative criterion for integrality
-/

namespace OAI.NumberTheory.Vojta

lemma isIntegral_of_mem_valuationSubrings (R : Type*) [CommRing R]
    {F : Type*} [Field F] [Algebra R F] (x : F)
    (h : ∀ V : ValuationSubring F, (∀ r, algebraMap R F r ∈ V) → x ∈ V) :
    IsIntegral R x := by
  let S := integralClosure R F
  have : IsIntegrallyClosedIn S.toSubring F := inferInstanceAs (IsIntegrallyClosedIn S F)
  change x ∈ S.toSubring
  rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := S.toSubring), Subring.mem_iInf]
  rintro ⟨V, hV⟩
  exact h V fun r => hV (S.algebraMap_mem r)

end OAI.NumberTheory.Vojta
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Scheme_IntegralSaturation
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Volume

variable {K F : Type} [Field K] [Field F] [Algebra K F]

open scoped Pointwise
open Module

lemma growth {V : Submodule K F} (h : V.FG)
    {d : ℕ} (hd : Algebra.trdeg K F ≤ d) :
    ∃ C : ℕ, ∀ n : ℕ, finrank K ↥(V^n) ≤ C * (n+1)^d := by
  obtain ⟨s, rfl⟩ := h
  let A := Algebra.adjoin K (s : Set F)
  have : Algebra.FiniteType K A := A.fg_iff_finiteType.mp ⟨s, rfl⟩
  have hdim : ringKrullDim A ≤ d := by
    rw [← trdeg_add_eq K A] at hd
    rw [Algebra.FiniteType.ringKrullDim_eq_trdeg K]
    have := OrderHomClass.mono Cardinal.toENat (le_self_add.trans hd)
    rw [map_natCast] at this
    exact_mod_cast this
  let x (i : s) : A := ⟨i, Algebra.subset_adjoin i.property⟩
  obtain ⟨C, h⟩ := OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Form.growth (k := K) x hdim
  refine ⟨C, fun n => ?_⟩
  obtain ⟨U, _, hr, hm⟩ := h n
  refine (Submodule.finrank_mono ?_).trans
    ((Submodule.finrank_map_le A.val.toLinearMap U).trans hr)
  rw [Submodule.span_pow, Submodule.span_le]
  intro y hy
  obtain ⟨w, rfl⟩ := Set.mem_pow.mp hy
  refine ⟨_, hm n le_rfl w, ?_⟩
  rw [AlgHom.toLinearMap_apply, map_prod, List.prod_ofFn]
  rfl

open Polynomial

private lemma finite_normalization [CharZero K] [Algebra.EssFiniteType K F]
    (R : Subalgebra K F[X]) (h : R.FG) :
    Module.Finite R (integralClosure R F[X]) := by
  let E := FractionRing F[X]
  have : Algebra.EssFiniteType K F[X] := .comp _ F _
  have : Algebra.EssFiniteType F[X] E :=
    .of_isLocalization _ (nonZeroDivisors F[X])
  let S := integralClosure R F[X]
  refine (RingHom.finite_algebraMap (A := R) (B := S)).mp ?_
  let g := (algebraMap F[X] E).comp S.val.toRingHom
  exact RingHom.IsIntegral.finite_of_into_field (g := g) (u := algebraMap K R)
    (fun _ => Algebra.IsIntegral.isIntegral (R := R) _)
    (RingHom.finiteType_algebraMap.mpr (R.fg_iff_finiteType.mp h))
    ((IsFractionRing.injective F[X] E).comp Subtype.val_injective)
    ((RingHom.essFiniteType_algebraMap.mpr ‹Algebra.EssFiniteType K F[X]›).comp
      (RingHom.essFiniteType_algebraMap.mpr ‹Algebra.EssFiniteType F[X] E›))

private lemma cone_mem (s : Set F) (n : ℕ) (x : F)
    (h : ∀ V : ValuationSubring F, (∀ a, algebraMap K F a ∈ V) →
      ∃ y ∈ s, ∃ z ∈ V, x = y^n*z) :
    C x * X^n ∈ integralClosure (Algebra.adjoin K ((fun y => C y * X) '' s)) F[X] := by
  let R := Algebra.adjoin K ((fun y => C y * X) '' s)
  let E := FractionRing F[X]
  let i := algebraMap F[X] E
  change IsIntegral R _
  rw [← isIntegral_algebraMap_iff (B := E) (IsFractionRing.injective F[X] E)]
  apply isIntegral_of_mem_valuationSubrings
  intro V hV
  have mem (p : F[X]) (hp : p ∈ R) : i p ∈ V := hV ⟨p, hp⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := h (V.comap (i.comp C)) fun a => mem _ (R.algebraMap_mem a)
  rw [map_mul C, map_pow, mul_right_comm _ (C z), ← mul_pow, map_mul, map_pow]
  exact mul_mem (pow_mem (mem _ (Algebra.subset_adjoin ⟨_, hy, rfl⟩)) _) hz

private lemma coeff_mem {s : Set F} {W : Submodule K F} (hs : s ⊆ W)
    (p : F[X]) (hp : p ∈ Algebra.adjoin K ((fun y => C y * X) '' s)) :
    ∀ n : ℕ, p.coeff n ∈ W^n := by
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨y, hy, rfl⟩ := hp
    intro n
    rw [coeff_C_mul, coeff_X]
    split
    · subst n; simpa using hs hy
    · rw [mul_zero]
      exact zero_mem _
  | algebraMap a =>
    intro n
    rw [show algebraMap K F[X] a = C (algebraMap K F a) from rfl, coeff_C]
    split
    · subst n
      rw [pow_zero]
      exact ⟨a, by simp [Algebra.smul_def]⟩
    · exact zero_mem _
  | add _ _ _ _ h g => intro n; rw [coeff_add]; exact add_mem (h n) (g n)
  | mul _ _ _ _ h g =>
    intro n
    rw [coeff_mul]
    refine sum_mem fun i hi => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hi, pow_add]
    exact Submodule.mul_mem_mul (h _) (g _)

theorem saturation [CharZero K] [Algebra.EssFiniteType K F] {s : Set F}
    (hs : s.Finite) :
    ∃ W : Submodule K F, W.FG ∧ ∀ (n : ℕ) (x : F),
      (∀ V : ValuationSubring F, (∀ a, algebraMap K F a ∈ V) →
        ∃ y ∈ s, ∃ z ∈ V, x = y^n*z) →
      x ∈ W^(n+1) := by
  let R := Algebra.adjoin K ((fun y => C y * X) '' s)
  let S := integralClosure R F[X]
  have : Module.Finite R S := finite_normalization R
    (Subalgebra.fg_def.mpr ⟨_, hs.image _, rfl⟩)
  obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin (R := R) (M := S)
  let W := Submodule.span K (insert 1 (s ∪ ⋃ i, Set.range (p i).val.coeff))
  have one : 1 ≤ W := Submodule.one_le.mpr (Submodule.subset_span (Or.inl rfl))
  refine ⟨W, Submodule.fg_span ((hs.union (Set.finite_iUnion fun i =>
    finite_range_coeff _)).insert 1), ?_⟩
  intro n x h
  let q : S := ⟨_, cone_mem s n x h⟩
  obtain ⟨a, he⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
    (show q ∈ Submodule.span R (Set.range p) by rw [hp]; trivial)
  have eq : C x * X^n = ∑ i, (a i).val * (p i).val :=
    (congrArg S.val he.symm).trans (map_sum ..)
  have sub : s ⊆ W := fun _ hy => Submodule.subset_span (Or.inr (Or.inl hy))
  rw [show x = (C x * X^n).coeff n by simp, eq, finsetSum_coeff]
  refine sum_mem fun i _ => ?_
  rw [coeff_mul, pow_succ]
  refine sum_mem fun j hj => Submodule.mul_mem_mul ?_ ?_
  · have le : j.1 ≤ n := Nat.le.intro (Finset.HasAntidiagonal.mem_antidiagonal.mp hj)
    exact (pow_le_pow_right₀ one le) (coeff_mem sub _ (a i).property _)
  · exact Submodule.subset_span (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨i, _, rfl⟩)))

end OAI.NumberTheory.Vojta.Geometry.Volume
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_LineBundle_Volume
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.chartPoly_X _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LineBundle.powMap_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.sectionOfReg_apply _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Volume criterion for bigness

To further pin down the hypothesis "big" in Theorem A (even on
non-projective proper varieties), here is the bridge with maximal
growth of the dimension of global sections. We work on any proper
integral variety in characteristic zero.

We formulate the numerical condition without real limits: `h⁰(mL)` is
frequently bounded below by a positive constant times `m^dim`. We
also prove that then this lower bound holds eventually (changing
constant). See `big_iff_volume`, `volume_of_big`.

Proof sketch. For big L, lower-bound using a transcendence basis and
expressing it by ratios of sections. For non-big L (say L effective),
there is a rational function f transcendental over all ratios.
Spanning global sections of mL times `1,f,...,f^m` inside the function
field thus gives a space of dimension `(m+1) h⁰(mL)`. But this space
still grows at most like `m^dim`, by a box estimate using properness to
control denominators.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.Volume

open AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence LineBundle
open Module

variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
variable (π : X ⟶ Sp K) (L : X.Line)

variable [IsProper π]

include π in
lemma coe_dim : (dim X : WithBot ℕ∞) = topologicalKrullDim X := by
  let x := genericPoint X
  unfold dim
  rw [Scheme.dim_eq_height (x := x) (fun _ => (genericPoint_spec X).specializes trivial)]
  exact_mod_cast ENat.natCast_toNat (π.height_lt_top x).ne

private lemma trdeg :
    letI := π.spFn.toAlgebra; Algebra.trdeg K X.Fn = dim X := by
  let x := genericPoint X
  let r : X.Fn →+* X.residueField x := IsLocalRing.residue (X.Os x)
  have h : (dim X : ℕ∞) = Order.height x := by
    exact_mod_cast (coe_dim π).trans (Scheme.dim_eq_height (x := x)
      (fun _ => (genericPoint_spec X).specializes trivial))
  have eq : X.ptRes x = X.ptFn.map r := rfl
  rw [π.height_eq_trdeg, eq, Scheme.pt.pt_map, π.pt_ptFn_sp,
    Sp.pt_map, Sp.toRingHom_pt, RingHom.trdegENat_comp_field,
    RingHom.trdegENat_of_surjective (f := r) (IsLocalRing.residue_surjective (R := X.Os x)),
    add_zero] at h
  exact Cardinal.toENat_eq_natCast.mp h.symm

private lemma frame_bound (V : ValuationSubring X.Fn)
    (x : X.pt V) (hx : x.map (algebraMap V X.Fn) = X.ptFn)
    {u : X.Rawˣ} (hu : L.RegAt x.support u.val)
    {n : ℕ} {s : X.Raw} (hs : (L^n).Reg s) :
    ∃ z ∈ V, X.atGen s = X.atGen u.val ^ n * z := by
  let r : X.Raw := ((u^n)⁻¹).val * s
  have h : (L^n).RegAt x.support (u^n).val := hu.pow n
  have hr : X.RegAt x.support r := h.frame_iff'.mp (hs _)
  refine ⟨X.atGen r, ?_, ?_⟩
  · rw [← X.eval_ptFn, ← hx, Scheme.pt.eval_map_of_reg _ _ _ hr]
    exact (x.eval r).property
  · rw [← map_pow, ← map_mul]
    exact congrArg X.atGen (Units.mul_inv_cancel_left (u^n) s).symm

variable [CharZero K]

private lemma box (f : X.Fn) :
    letI := π.spFn.toAlgebra
    ∃ W : Submodule K X.Fn, W.FG ∧
      ∀ n, ∀ a ∈ sections π (L^n), ∀ i ≤ n, a*f^i ∈ W^(n+1) := by
  let := π.spFn.toAlgebra
  have := π.essFiniteType_spFn
  have := QuasiCompact.compactSpace_of_compactSpace π
  choose u hu using L.exists_frame'
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover
    (fun x => {y | L.RegAt y (u x).val}) (fun x _ => (hu x).eventually)
  let g (x : X) := X.atGen (u x).val
  obtain ⟨W, hW, hb⟩ := saturation (K := K)
    ((s.finite_toSet.image g).union (s.finite_toSet.image (fun x => g x*f)))
  refine ⟨W, hW, ?_⟩
  rintro n _ ⟨t, ht, rfl⟩ i hi
  apply hb
  intro V hV
  obtain ⟨p, hp⟩ := π.extends_ptFn V hV
  obtain ⟨x, hx, hv⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ p.support))
  obtain ⟨z, hz, he⟩ := frame_bound L V p hp hv ht
  change X.atGen t = g x ^ n * z at he
  rw [he]
  by_cases h : f ∈ V
  · exact ⟨_, Or.inl ⟨x, hx, rfl⟩, _, mul_mem hz (pow_mem h i), mul_assoc ..⟩
  · have nz : f ≠ 0 := fun e => h (by rw [e]; exact V.zero_mem)
    have hm := (V.mem_or_inv_mem f).resolve_left h
    refine ⟨_, Or.inr ⟨x, hx, rfl⟩, _, mul_mem hz (pow_mem hm (n-i)), ?_⟩
    rw [mul_pow, mul_mul_mul_comm _ (f ^ n), inv_pow,
      ← pow_sub₀ f nz (Nat.sub_le ..), Nat.sub_sub_self hi]

lemma finite_sections :
    letI := π.spFn.toAlgebra; Module.Finite K (sections π L) := by
  let := π.spFn.toAlgebra
  obtain ⟨W, hW, hw⟩ := box π L 0
  have := Module.Finite.iff_fg.mpr (hW.pow 2)
  have incl : sections π L ≤ W^2 := by
    intro x hx
    simpa using hw 1 x (by simpa) 0 (by decide)
  exact Submodule.finiteDimensional_of_le incl

lemma eff_iff : Eff L ↔ 0 < h0 π L := by
  let := π.spFn.toAlgebra
  have := finite_sections π L
  rw [h0, eff_iff_atGen, finrank_pos_iff, Submodule.nontrivial_iff_ne_bot,
    Submodule.ne_bot_iff]
  exact ⟨fun ⟨_, hs, h⟩ => ⟨_, ⟨_, hs, rfl⟩, h⟩, fun ⟨_, ⟨_, hs, rfl⟩, h⟩ => ⟨_, hs, h⟩⟩

private lemma mon_ind {R F ι : Type} [Field R] [Field F] [Algebra R F] [Fintype ι]
    {x : ι → F} (h : AlgebraicIndependent R x) :
    LinearIndependent R (fun a : ι → ℕ => ∏ i, x i ^ a i) := by
  have := ((MvPolynomial.basisMonomials ι R).linearIndependent.map'
    (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr h)).comp
    Finsupp.equivFunOnFinite.symm Finsupp.equivFunOnFinite.symm.injective
  simpa [Function.comp_def, MvPolynomial.aeval_monomial, Finsupp.prod_fintype] using this

private lemma nonmax {f : X.Fn} (hf : Transcendental (ratioField L) f) :
    ∃ C : ℕ, ∀ n : ℕ, (n+1) * h0 π (L^n) ≤ C * (n+2)^dim X := by
  let := π.spFn.toAlgebra
  obtain ⟨W, hW, hw⟩ := box π L f
  obtain ⟨C, hC⟩ := growth hW (trdeg π).le
  refine ⟨C, fun n => le_trans ?_ (hC (n+1))⟩
  let U := sections π (L^n)
  have : Module.Finite K U := finite_sections ..
  have := Module.Finite.iff_fg.mpr (hW.pow (n+1))
  let g : (Fin (n+1) → U) →ₗ[K] ↥(W^(n+1)) :=
    { toFun := fun a => ⟨∑ i, (a i).val * f^i.val,
        sum_mem fun i _ => hw _ _ (a i).property _ (Nat.le_of_lt_succ i.isLt)⟩
      map_add' := fun _ _ => Subtype.ext (by simp [add_mul, Finset.sum_add_distrib])
      map_smul' := fun _ _ => Subtype.ext (by simp [Finset.smul_sum]) }
  rw [show (n+1) * _ = finrank K (Fin (n+1) → U) by
    rw [finrank_pi_fintype]; simp [h0, U]]
  apply LinearMap.finrank_le_finrank_of_injective (f := g)
  rw [injective_iff_map_eq_zero]
  intro a ha
  have eq : ∑ i, (a i).val * f^i.val = 0 := congrArg Subtype.val ha
  funext j
  apply Subtype.ext
  change (a j).val = 0
  by_contra nz
  let R := ratioField L
  have hi : LinearIndependent R (fun i : Fin (n+1) => f^i.val) := by
    have hind : AlgebraicIndependent R (fun _ : Unit => f) :=
      algebraicIndependent_unique_type_iff.mpr hf
    simpa [Function.comp_def] using (mon_ind hind).comp
      (fun i : Fin (n+1) => fun _ => i.val)
      (fun _ _ e => Fin.ext (congrFun e ()))
  let b (i : Fin (n+1)) : R := ⟨(a j).val⁻¹ * (a i).val, by
    obtain ⟨s, hs, es⟩ := (a j).property
    obtain ⟨t, ht, et⟩ := (a i).property
    exact ⟨n, s, t, hs, ht, by rwa [es],
      by rw [es, et, mul_right_comm, inv_mul_cancel₀ nz, one_mul]⟩⟩
  have h : ∑ i, b i • f^i.val = 0 := by
    change ∑ i, (a j).val⁻¹ * (a i).val * f^i.val = 0
    simp only [mul_assoc, ← Finset.mul_sum, eq, mul_zero]
  have hj : (a j).val⁻¹ * (a j).val = 0 :=
    congrArg Subtype.val (Fintype.linearIndependent_iff.mp hi b h j)
  exact mul_ne_zero (inv_ne_zero nz) nz hj

omit [CharZero K] in
private lemma lower (h : Big L) :
    letI := π.spFn.toAlgebra
    ∀ (x : Fin (dim X) → X.Fn),
      ∃ m > 0, ∀ n ≥ m, ∃ z : X.Fn, z ≠ 0 ∧
        ∀ a : Fin (dim X) → ℕ, (∀ i, a i ≤ n/m) →
          z * ∏ i, x i ^ a i ∈ sections π (L^n) := by
  let := π.spFn.toAlgebra
  intro x
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  let s (a : Fin (dim X) → Fin 2) := ∏ i, x i ^ (a i).val
  obtain ⟨m, hm⟩ := eventually_atTop.1
    ((eventually_gt_atTop (0 : ℕ)).and (h.eventually_ratios 1 (Set.finite_range s)))
  simp only [mul_one] at hm
  have mp := (hm m le_rfl).1
  refine ⟨m, mp, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hlt : n < 2 * m
    · obtain ⟨t, -, hnz, ht⟩ := (hm n hn).2
      refine ⟨_, hnz, fun a ha => ?_⟩
      have bd : n/m < 2 := (Nat.div_lt_iff_lt_mul mp).mpr hlt
      rw [mul_comm]
      exact ht _ ⟨fun i => ⟨a i, lt_of_le_of_lt (ha i) bd⟩, rfl⟩
    · obtain ⟨z, nz, hz⟩ := ih (n-m) (by omega) (by omega)
      obtain ⟨w, nw, hw⟩ := ih m (by omega) le_rfl
      refine ⟨z*w, mul_ne_zero nz nw, fun a ha => ?_⟩
      have div : n/m = (n-m)/m+1 := by
        rw [← Nat.add_div_right _ mp, Nat.sub_add_cancel hn]
      obtain ⟨u, hu, eu⟩ :=
        hz (fun i => a i - 1) (fun i => Nat.sub_le_iff_le_add.mpr ((ha i).trans_eq div))
      obtain ⟨v, hv, ev⟩ := hw (fun i => min (a i) 1)
        (fun i => by rw [Nat.div_self mp]; omega)
      rw [← Nat.sub_add_cancel hn, pow_add]
      refine ⟨u*v, hu.mul hv, ?_⟩
      rw [map_mul, eu, ev, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by
        rw [← pow_add, show a i - 1 + min (a i) 1 = a i by omega]

theorem volume_of_big (h : Big L) :
    ∃ C : ℕ, ∀ᶠ n in atTop, n ^ dim X ≤ C * h0 π (L^n) := by
  let := π.spFn.toAlgebra
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K X.Fn
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.mp (hs.cardinalMk_eq_trdeg.trans (trdeg π))
  let x := Subtype.val ∘ e.symm
  have hx : AlgebraicIndependent K x := hs.1.comp _ e.symm.injective
  obtain ⟨m, mp, hm⟩ := lower π L h x
  refine ⟨m^dim X, ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨z, nz, hz⟩ := hm n hn
  have := finite_sections π (L^n)
  let v (a : Fin (dim X) → Fin (n/m+1)) : sections π (L^n) :=
    ⟨_, hz (fun i => (a i).val) (fun i => Nat.le_of_lt_succ (a i).isLt)⟩
  have hv : LinearIndependent K v := by
    apply LinearIndependent.of_comp
      ((LinearMap.mulLeft K z⁻¹).comp (sections π (L^n)).subtype)
    change LinearIndependent K (fun a : Fin _ → Fin (n/m+1) =>
      z⁻¹ * (z * ∏ i, x i ^ (a i).val))
    simp only [inv_mul_cancel_left₀ nz]
    exact (mon_ind hx).comp (fun (a : Fin (dim X) → Fin (n/m+1)) i => (a i).val)
      (fun _ _ he => funext fun i => Fin.ext (congrFun he i))
  have hle := hv.fintype_card_le_finrank
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
  refine le_trans ?_ (Nat.mul_le_mul_left _ hle)
  rw [← mul_pow]
  exact Nat.pow_le_pow_left
    (by rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul mp).mp (by simp) |>.le) _

/-- Big iff h⁰ grows like `m^dim` (lower bound infinitely often). -/
theorem big_iff_volume :
    Big L ↔ ∃ C : ℕ, ∃ᶠ n in atTop, n ^ dim X ≤ C * h0 π (L^n) := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := volume_of_big π L h
    exact ⟨C, hC.frequently⟩
  · rintro ⟨C, h⟩
    have := QuasiCompact.compactSpace_of_compactSpace π
    have := quasiSeparatedSpace_of_quasiSeparated π
    rw [big_iff]
    constructor
    · obtain ⟨n, hn, hp⟩ := (h.and_eventually (eventually_gt_atTop 0)).exists
      exact ⟨n, hp, (eff_iff π _).mpr (Nat.pos_of_mul_pos_left
        (lt_of_lt_of_le (pow_pos hp _) hn))⟩
    · constructor
      intro f
      by_contra hf
      obtain ⟨B, hB⟩ := nonmax π L hf
      obtain ⟨n, hn, hp⟩ := (h.and_eventually
        (eventually_gt_atTop (C*(B*3^dim X)))).exists
      have hle : (n+2)^(dim X) ≤ 3^(dim X) * n^(dim X) := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
      have bad := Nat.mul_le_mul_left (n+1) hn
      rw [mul_left_comm (n+1) C] at bad
      have h' := bad.trans (Nat.mul_le_mul_left _ ((hB n).trans (Nat.mul_le_mul_left _ hle)))
      rw [← mul_assoc B, ← mul_assoc C] at h'
      have := Nat.le_of_mul_le_mul_right h' (pow_pos (by omega) _)
      omega

end OAI.NumberTheory.Vojta.Geometry.Volume
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Comparison_VolumeGrowth
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bridge on bigness: proof -/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
variable (π : X ⟶ Sp k) (L : X.Line)

open Bridge

private lemma eqv :
    letI := globalModule π L; letI := π.spFn.toAlgebra
    Nonempty (Γ(sheaf L, ⊤) ≃ₗ[k] Volume.sections π L) := by
  let := globalModule π L
  let := π.spFn.toAlgebra
  let f := Line.sections L
  let g : Γ(sheaf L, ⊤) →ₗ[k] Volume.sections π L :=
    { toFun := fun s => ⟨_, (f s).val, (f s).property, rfl⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun a s => Subtype.ext (by
        change X.germOs ⊤ (genericPoint X) trivial (π.appTop (Sp.global a)) *
          (f s).val (genericPoint X) = π.spCoord a (genericPoint X) * (f s).val (genericPoint X)
        erw [Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply, Sp.raw_eq_germ,
          Scheme.Hom.mapOs_germOs]; rfl) }
  refine ⟨LinearEquiv.ofBijective g ⟨fun {s t} eq =>
    f.injective (Subtype.ext ((f s).property.eq_of_atGen_eq (f t).property
      (congrArg Subtype.val eq))), ?_⟩⟩
  rintro ⟨_, u, hu, rfl⟩
  obtain ⟨s, e⟩ := f.surjective ⟨u, hu⟩
  exact ⟨s, Subtype.ext (congrArg (fun x => X.atGen x.val) e)⟩

private lemma compare : h0 π L = Volume.h0 π L :=
  letI := globalModule π L
  letI := π.spFn.toAlgebra
  (eqv π L).some.finrank_eq

theorem volumeSpec : VolumeSpec := by
  intro k _ _ X _ π _ L
  constructor
  · let := globalModule π L
    let := π.spFn.toAlgebra
    have := Volume.finite_sections π L
    exact Module.Finite.equiv (eqv π L).some.symm
  · rw [compare, Volume.eff_iff π L]
  · refine ⟨_, Volume.coe_dim π, ?_, ?_⟩
    · simp only [compare]
      exact Volume.big_iff_volume π L
    · simp only [compare]
      exact Volume.volume_of_big π L

end OAI.NumberTheory.Vojta.Geometry
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_SimpleCrossings
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic operations with SNC boundaries -/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

open Scheme.IdealSheafData

variable {f : X ⟶ S} {D : Set X}

lemma SNC.smooth (h : SNC f D) : Smooth f :=
  have ⟨_, _, hs, _⟩ := h
  hs.smooth

lemma snc_empty (f : X ⟶ S) [Smooth f] : SNC f ∅ := by
  refine ⟨Empty, Empty.elim, Scheme.Hom.snc_empty.mpr inferInstance, ?_⟩
  simp

lemma supports_comap {ι : Type} {I : ι → X.IdealSheafData}
    (h : ∀ x, x ∈ D ↔ ∃ i, x ∈ (I i).support) (p : Y ⟶ X) :
    ∀ y, y ∈ p ⁻¹' D ↔ ∃ i, y ∈ ((I i).comap p).support := by
  simpa only [mem_support_comap, Set.mem_preimage] using fun y => h (p y)

lemma SNC.baseChange {p : Y ⟶ X} {q : T ⟶ S} {g : Y ⟶ T}
    (sq : IsPullback p g f q) (h : SNC f D) : SNC g (p ⁻¹' D) := by
  obtain ⟨_, _, hs, hD⟩ := h
  exact ⟨_, _, hs.baseChange sq, supports_comap hD p⟩

lemma SNC.precomp (h : SNC f D) (p : Y ⟶ X) [Smooth p] :
    SNC (p ≫ f) (p ⁻¹' D) := by
  obtain ⟨_, _, hs, hD⟩ := h
  exact ⟨_, _, hs.precomp p, supports_comap hD p⟩

open CategoryTheory.Limits

private lemma preimage_eq {U : Scheme.{0}} (i : U ⟶ X) (p : Y ⟶ X) (D : Set X) :
    pullback.snd i p ⁻¹' (p ⁻¹' D) = pullback.fst i p ⁻¹' (i ⁻¹' D) := by
  change (pullback.snd i p ≫ p) ⁻¹' D = _
  rw [← pullback.condition]
  rfl

lemma NC.baseChange {p : Y ⟶ X} {q : T ⟶ S} {g : Y ⟶ T}
    (sq : IsPullback p g f q) (h : NC f D) : NC g (p ⁻¹' D) := by
  intro y
  obtain ⟨U, i, _, ⟨u, e⟩, hs⟩ := h (p y)
  obtain ⟨z, _, hz⟩ := Scheme.Pullback.exists_preimage_pullback u y e
  refine ⟨_, pullback.snd i p, inferInstance, ⟨z, hz⟩, ?_⟩
  rw [preimage_eq]
  exact hs.baseChange ((IsPullback.of_hasPullback i p).paste_vert sq)

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Reduced
attribute [-instance] _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reduced structure on SNC boundaries

Over a reduced base, the reduced structure on a relative SNC boundary
has ideal the product of the label ideals. In particular it's Cartier,
and the formula persists on pullback as long as the pullback is SNC with
the same labels, again over a reduced base.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors

namespace OAI.NumberTheory.Vojta.Geometry

open Scheme.IdealSheafData

variable {X Y S T : Scheme.{0}}

variable {f : X ⟶ S} {D : Set X} {ι : Type} {I : ι → X.IdealSheafData}

variable {p : Y ⟶ X} {q : T ⟶ S} {g : Y ⟶ T}

lemma boundaryIdeal_preimage [IsReduced S] [IsReduced T] (hs : f.SNC I)
    (hD : ∀ x, x ∈ D ↔ ∃ i, x ∈ (I i).support)
    (ht : g.SNC fun i => (I i).comap p) :
    boundaryIdeal (p ⁻¹' D) = (boundaryIdeal D).comap p := by
  have := hs.finite
  let := Fintype.ofFinite ι
  rw [boundaryIdeal_eq_prod ht (supports_comap hD p), boundaryIdeal_eq_prod hs hD, comap_prod]

namespace SNC

variable [IsReduced S]

lemma boundaryIdeal_baseChange [IsReduced T] (sq : IsPullback p g f q) (h : SNC f D) :
    boundaryIdeal (p ⁻¹' D) = (boundaryIdeal D).comap p := by
  obtain ⟨_, _, hs, hD⟩ := h
  exact boundaryIdeal_preimage hs hD (hs.baseChange sq)

end SNC

open CategoryTheory.Limits TopologicalSpace

lemma isCartier_boundaryIdeal_comap (p : Y ⟶ X) [Smooth p]
    (h : (boundaryIdeal D).IsCartier) : (boundaryIdeal (p ⁻¹' D)).IsCartier := by
  rw [boundaryIdeal_comap]
  exact h.comap p

open IsLocalRing

open Filter Topology

namespace NC

variable [IsReduced S]

lemma boundaryIdeal_baseChange [IsReduced T] (sq : IsPullback p g f q) (h : NC f D) :
    boundaryIdeal (p ⁻¹' D) = (boundaryIdeal D).comap p := by
  apply ext_stalk
  intro y
  obtain ⟨U, i, _, ⟨u, e⟩, hs⟩ := h (p y)
  obtain ⟨z, _, rfl⟩ := Scheme.Pullback.exists_preimage_pullback u y e
  have sq' := (IsPullback.of_hasPullback i p).paste_vert sq
  apply ideal_map_injective (pullback.snd i p) z
  rw [← stalk_comap, ← stalk_comap, ← boundaryIdeal_comap,
    ← comap_comp, ← pullback.condition, comap_comp, ← boundaryIdeal_comap,
    ← hs.boundaryIdeal_baseChange sq']
  have e' : pullback.snd i p ⁻¹' (p ⁻¹' D) = pullback.fst i p ⁻¹' (i ⁻¹' D) := by
    change (pullback.snd i p ≫ p) ⁻¹' D = _
    rw [← pullback.condition]
    rfl
  rw [e']

end NC

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Chart
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local boundary coordinate systems

We find log charts on relative SNC pairs over reduced bases.
Differential independence in all characteristics is built into the definitions.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

variable {f : X ⟶ S} {D : Set X} {x : X} {ι : Type} [Fintype ι]

open Scheme.IdealSheafData
open scoped nonZeroDivisors

namespace IsLogChart

variable {z : ι → X.Os x}

lemma associated (h : IsLogChart f D x z) (hc : (boundaryIdeal D).IsCartier) :
    Associated (boundarySection D x) (∏ i, z i) := by
  obtain ⟨u, hu, e⟩ := exists_unit_of_span_eq ((cuts_boundary hc).regular hc x)
    (((cuts_boundary hc).stalk x).symm.trans h.eqn)
  exact ⟨hu.unit, (mul_comm _ _).trans e⟩

open Filter Topology

end IsLogChart

open KaehlerDifferential

open Scheme.Hom

open Filter Topology OAI.NumberTheory.Transcendence LineBundle

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_AffineChart
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Normal crossings in terms of maps to affine space

* Crossing charts (in terms of coordinates) give SNC.
* SNC gives crossing charts Zariski locally.
* NC iff crossing charts étale locally.
* Product equation for the boundary in crossing charts.

Here we mostly work over any reduced base.
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}} {f : X ⟶ S} {D : Set X} {ι : Type}

open Scheme.IdealSheafData AffineSpace

namespace CrossingChart

variable {a : X ⟶ 𝔸(ι; S)} {J : Set ι}

lemma snc (h : CrossingChart f D a J) : SNC f D :=
  ⟨_, _, h.labels, h.supports⟩

lemma precomp (h : CrossingChart f D a J) (p : Y ⟶ X) [Etale p] :
    CrossingChart (p ≫ f) (p ⁻¹' D) (p ≫ a) J :=
  have := h.etale
  ⟨h.finite, inferInstance, by rw [Category.assoc, h.over], fun y => h.mem_iff (p y)⟩

end CrossingChart

open Filter Topology

lemma SNC.zariskiLocallyCrossing [IsReduced S] (h : SNC f D) :
    ZariskiLocallyCrossing f D := by
  intro x
  obtain ⟨z, hz⟩ := h.exists_logChart x rfl
  obtain ⟨U, hx, a, ha, _⟩ := hz.exists_crossingChart h.isClosed h.isCartier
  exact ⟨U, hx, _, a, _, ha⟩

lemma EtaleLocallyCrossing.nc (h : EtaleLocallyCrossing f D) : NC f D := by
  intro x
  obtain ⟨_, _, hp, hx, _, _, _, ha⟩ := h x
  exact ⟨_, _, hp, hx, ha.snc⟩

lemma ZariskiLocallyCrossing.etale (h : ZariskiLocallyCrossing f D) :
    EtaleLocallyCrossing f D := by
  intro x
  obtain ⟨U, hx, ha⟩ := h x
  exact ⟨_, U.ι, inferInstance, ⟨⟨x, hx⟩, rfl⟩, ha⟩

theorem nc_iff_etaleLocallyCrossing [IsReduced S] :
    NC f D ↔ EtaleLocallyCrossing f D := by
  refine ⟨?_, EtaleLocallyCrossing.nc⟩
  intro h x
  obtain ⟨_, p, _, ⟨y, rfl⟩, hs⟩ := h x
  obtain ⟨U, hy, ha⟩ := hs.zariskiLocallyCrossing y
  refine ⟨_, U.ι ≫ p, inferInstance, ⟨⟨y, hy⟩, rfl⟩, ?_⟩
  rw [Category.assoc]
  exact ha

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_CrossingsDescent
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
attribute [-simp] _root_.AlgebraicGeometry.PSpace.chartPoly_X _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Sp.pt_conj _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.affineMap_hom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descent of geometric normal crossings

X of finite type. Given NC over an algebraic field extension K in characteristic zero,
obtain crossing charts simultaneously étale over X_K and over affine space. Encode each
(small) chart as a single finitely presented scheme over the product. Descend to a finite
subextension via approximation. Composing with the projections gives a chart
over the original field: étaleness descends along the field extension then
composes with étaleness of finite subextensions, and the boundary identification
can be checked upstairs by surjectivity.
-/

noncomputable section


namespace OAI.NumberTheory.Vojta.Geometry

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence.Spread

namespace NCDescent

variable {S T : Scheme.{0}}
variable {B Y : Scheme.{0}}

scoped instance instIsStableUnderBaseChangeSchemeFpqc : fpqc.IsStableUnderBaseChange := by
  let : MorphismProperty.IsStableUnderBaseChange (@Surjective ⊓ @Flat : MorphismProperty Scheme.{0}) :=
    MorphismProperty.IsStableUnderBaseChange.inf (P := @Surjective) (Q := @Flat)
  exact MorphismProperty.IsStableUnderBaseChange.inf (P := @Surjective ⊓ @Flat) (Q := @QuasiCompact)

lemma descent_tower {I : Type} [Preorder I] [OrderTop I] [Stages I]
    (U : Tower I) [U.Good] (s : ∀ j, U.obj j ⟶ S)
    (sn : U.Natural (Tower.const I S) s)
    (se : ∀ j, j ≠ ⊤ → Etale (s j))
    (sf : ∀ j, j ≠ ⊤ → fpqc (U.map (le_top (a := j))))
    (b : B ⟶ S) [IsFP b] (y : Y ⟶ U.obj ⊤) [IsFP y]
    (g : Y ⟶ B) (e : g ≫ b = y ≫ s ⊤) :
    Nonempty (Data b (s ⊤) y g) := by
  have c := Tower.cartesian_const (I := I) b
  let P := Tower.pb c.natural sn
  let p : ∀ j, P.obj j ⟶ U.obj j := fun _ => pullback.snd _ _
  let q : ∀ j, P.obj j ⟶ B := fun _ => pullback.fst _ _
  have cp : P.Cartesian U p := c.pb_snd sn
  have fp (j) : IsFP (p j) := inferInstanceAs (IsFP (pullback.snd b (s j)))
  have := cp.good fp
  let l : Y ⟶ P.obj ⊤ := pullback.lift g y e
  have ls : l ≫ p ⊤ = y := pullback.lift_snd ..
  have : IsFP (l ≫ p ⊤) := ls.symm ▸ ‹IsFP y›
  have := IsFP.of_comp l (p ⊤)
  have := Approximation.assemblyStep.{0}
  obtain ⟨j, hj, Z, v, a, -, sq⟩ := (Approximation.descends P l).exists_stage
  have et := se j hj
  have pq : P.map le_top ≫ q j = q ⊤ :=
    (Tower.natural_pb_fst c.natural sn le_top).trans (Category.comp_id _)
  refine ⟨{
    S' := U.obj j
    i := s j
    r := U.map le_top
    flat := sf j hj
    eq := (sn le_top).trans (Category.comp_id _)
    Z := Z
    a := a
    z := v ≫ p j
    sq := ls ▸ sq.paste_vert (cp le_top)
    f := v ≫ q j
    comm := ?_
    model := ?_
  }⟩
  · rw [Category.assoc, Category.assoc]
    exact congrArg (v ≫ ·) pullback.condition
  · rw [sq.w_assoc, pq]
    exact pullback.lift_fst ..

variable {k K : Type} [Field k] [Field K]

lemma field_fpqc (f : Sp K ⟶ Sp k) : fpqc f :=
  ⟨⟨⟨fun _ => ⟨Classical.ofNonempty, Subsingleton.elim _ _⟩⟩, inferInstance⟩,
    inferInstance⟩

variable [Algebra k K] [CharZero k] [Algebra.IsAlgebraic k K]

lemma descent (b : B ⟶ Sp k) [IsFP b] (y : Y ⟶ Sp K) [IsFP y]
    (g : Y ⟶ B) (e : g ≫ b = y ≫ Sp.map (algebraMap k K)) :
    Nonempty (Data b (Sp.map (algebraMap k K)) y g) := by
  classical
  let U := (RingTower.alg k K).spec
  let F (i : Finset K) := IntermediateField.adjoin k (i : Set K)
  let s : ∀ i, U.obj i ⟶ Sp k :=
    WithTop.recTopCoe (Sp.map (algebraMap k K)) (fun i => Sp.map (algebraMap k (F i)))
  have : @IsFP _ (U.obj ⊤) y := ‹IsFP y›
  refine descent_tower U s ?_ ?_ ?_ b y g e
  · intro i j h
    change U.map h ≫ s i = s j ≫ 𝟙 _
    rw [Category.comp_id]
    cases i with
    | top =>
      obtain rfl := top_unique h
      rw [U.map_refl, Category.id_comp]
    | coe i =>
      cases j with
      | top => exact (Sp.map_comp (F i).val.toRingHom _).symm
      | coe j =>
        have hij : F i ≤ F j := IntermediateField.adjoin.mono k _ _
          (show i ≤ j from WithTop.coe_le_coe.mp h)
        exact (Sp.map_comp (IntermediateField.inclusion hij).toRingHom (algebraMap k (F i))).symm
  · intro i hi
    obtain ⟨i, rfl⟩ := WithTop.ne_top_iff_exists.mp hi
    change Etale (Sp.map (algebraMap k (F i)))
    have := RingTower.finite_alg k K i
    have h : Algebra.Etale k (F i) := .mk (Algebra.FormallyEtale.of_isSeparable k (F i))
      (Algebra.FinitePresentation.of_finiteType.mp inferInstance)
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr h)
  · intro i hi
    obtain ⟨i, rfl⟩ := WithTop.ne_top_iff_exists.mp hi
    exact field_fpqc (k := F i) (K := K) _

variable {X XK : Scheme.{0}}

lemma Data.etale_map {b : B ⟶ S} {s : T ⟶ S} {y : Y ⟶ T} {g : Y ⟶ B}
    (d : Data b s y g)
    {q : XK ⟶ X} {x : X ⟶ S} {xK : XK ⟶ T}
    (sq : IsPullback q xK x s) (h : Y ⟶ XK) [Etale h] (hy : h ≫ xK = y)
    (u : d.Z ⟶ X) (hu : d.a ≫ u = h ≫ q) (ux : u ≫ x = d.z ≫ d.i) :
    Etale u := by
  let t := pullback.lift u d.z ux
  let v := pullback.lift q (xK ≫ d.r) (show q ≫ x = _ by rw [sq.w, Category.assoc, d.eq])
  have vsq : IsPullback v xK (pullback.snd x d.i) d.r := by
    refine IsPullback.of_right ?_ (pullback.lift_snd ..) (.of_hasPullback x d.i)
    rw [show v ≫ pullback.fst x d.i = q from pullback.lift_fst .., d.eq]
    exact sq
  have ts : t ≫ pullback.snd _ _ = d.z := pullback.lift_snd ..
  have tf : t ≫ pullback.fst _ _ = u := pullback.lift_fst ..
  have tq : IsPullback d.a h t v := by
    refine IsPullback.of_bot ?_ ?_ vsq
    · rw [hy, ts]; exact d.sq
    · apply pullback.hom_ext
      · have vf : v ≫ pullback.fst _ _ = q := pullback.lift_fst ..
        rw [Category.assoc, tf, hu, Category.assoc, vf]
      · rw [Category.assoc, ts, Category.assoc, vsq.w, ← Category.assoc, hy, d.sq.w]
  have hv : fpqc v := MorphismProperty.of_isPullback vsq.flip d.flat
  have : Etale t := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Etale) tq.flip hv ‹Etale h›
  have := d.etale
  rw [← tf]; infer_instance

lemma local_descent
    {π : X ⟶ Sp k} [IsFP π] {q : XK ⟶ X} {πK : XK ⟶ Sp K}
    (sq : IsPullback q πK π (Sp.map (algebraMap k K)))
    (D : Set X) (h : Y ⟶ XK) [Etale h] [IsAffine Y]
    {ι : Type} (a : Y ⟶ 𝔸(ι; Sp K)) (J : Set ι)
    (c : CrossingChart (h ≫ πK) (h ⁻¹' (q ⁻¹' D)) a J) (y : Y) :
    ∃ (Z : Scheme.{0}) (p : Z ⟶ X), Etale p ∧ q (h y) ∈ Set.range p ∧
      SNC (p ≫ π) (p ⁻¹' D) := by
  have := c.finite
  have := c.etale
  let P := 𝔸(ι; Sp k) ↘ Sp k
  let s := Sp.map (algebraMap k K)
  let A := AffineSpace.map ι s
  have comm : (h ≫ q) ≫ π = (a ≫ A) ≫ P := by
    have e : A ≫ P = _ := AffineSpace.map_over s
    rw [Category.assoc, sq.w, Category.assoc, e, ← Category.assoc a, c.over, Category.assoc]
  have : IsFP P := ⟨⟩
  have : IsFP (h ≫ πK) := by rw [← c.over]; exact ⟨⟩
  obtain ⟨d⟩ := descent (pullback.fst π P ≫ π) (h ≫ πK) (pullback.lift _ _ comm)
    (by rw [pullback.lift_fst_assoc, Category.assoc, sq.w, Category.assoc])
  let p := d.f ≫ pullback.fst _ _
  let v := d.f ≫ pullback.snd _ _
  have hp : p ≫ π = d.z ≫ d.i := (Category.assoc ..).trans d.comm
  have hv : v ≫ P = d.z ≫ d.i := by
    unfold v; rw [Category.assoc, ← pullback.condition, d.comm]
  have pp : d.a ≫ p = h ≫ q := by
    dsimp [p]; rw [← Category.assoc, d.model, pullback.lift_fst]
  have vv : d.a ≫ v = a ≫ A := by
    dsimp [v]; rw [← Category.assoc, d.model, pullback.lift_snd]
  refine ⟨_, p, d.etale_map sq h rfl p pp hp,
    ⟨d.a y, congrArg (fun f => f y) pp⟩, ?_⟩
  apply CrossingChart.snc (a := v) (J := J)
  refine ⟨c.finite,
    d.etale_map (AffineSpace.isPullback_map _) a c.over v vv hv, hv.trans hp.symm, ?_⟩
  have fa : fpqc d.a := MorphismProperty.of_isPullback d.sq.flip d.flat
  intro z
  obtain ⟨t, rfl⟩ := fa.1.1.1 z
  have vvt : v (d.a t) = A (a t) := congrArg (fun f => f t) vv
  change (d.a ≫ p) t ∈ D ↔ _
  rw [pp, vvt]
  refine (c.mem_iff t).trans (exists_congr fun i => and_congr_right fun _ => not_congr ?_)
  rw [← AffineSpace.map_appTop_coord s i, ← Scheme.Hom.preimage_basicOpen_top]
  rfl

end NCDescent

open NCDescent

theorem nc_iff_baseChange
    {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero k]
    [Algebra.IsAlgebraic k K] {X XK : Scheme.{0}} {π : X ⟶ Sp k}
    [QuasiCompact π] [LocallyOfFiniteType π] {q : XK ⟶ X} {πK : XK ⟶ Sp K}
    (sq : IsPullback q πK π (Sp.map (algebraMap k K))) (D : Set X) :
    NC π D ↔ NC πK (q ⁻¹' D) := by
  refine ⟨NC.baseChange sq, fun h x => ?_⟩
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsFP π := ⟨⟩
  have fq : fpqc q := MorphismProperty.of_isPullback sq.flip (field_fpqc _)
  obtain ⟨t, rfl⟩ := fq.1.1.1 x
  obtain ⟨Y, p, _, ⟨y, rfl⟩, ι, a, J, c⟩ := nc_iff_etaleLocallyCrossing.mp h t
  obtain ⟨U, aff, hy, -⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ (⊤ : Y.Opens) from trivial)
  have : IsAffine U.toScheme := aff
  exact local_descent sq D (U.ι ≫ p) (U.ι ≫ a) J
    (by rw [Category.assoc]; exact c.precomp _) ⟨y, hy⟩

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_PerfectField
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# SNC over a perfect field, in customary local terms

For smooth finite type we give two equivalences:
* reduced closed subset locally cut out by products of parameters;
* Zariski locally, preimage of coordinate hyperplanes in an étale chart.

We use `SmoothID.local_iff_labels` for the passage from local parameters
to global labels.
-/

section

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Geo.SmoothID

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S : Scheme.{0}} {D : Set X} {f : X ⟶ S}

open Scheme.IdealSheafData

section

variable {ι : Type} [Fintype ι]

lemma IsLogChart.of_open (p : Y ⟶ X) [IsOpenImmersion p] {y : Y}
    {z : ι → X.Os (p y)}
    (h : IsLogChart (p ≫ f) (p ⁻¹' D) y (p.mapOs y ∘ z)) :
    IsLogChart f D (p y) z := by
  constructor
  · exact (Scheme.Hom.chart_iff_open p y z).mpr h.chart
  · apply ideal_map_injective p y
    rw [← stalk_comap, ← boundaryIdeal_comap, h.eqn,
      Ideal.map_span, Set.image_singleton, map_prod]
    rfl

lemma exists_logChart_of_open (p : Y ⟶ X) [IsOpenImmersion p] {y : Y}
    {w : ι → Y.Os y}
    (h : IsLogChart (p ≫ f) (p ⁻¹' D) y w) :
    ∃ z : ι → X.Os (p y), IsLogChart f D (p y) z := by
  choose z e using fun i => (p.bijective_mapOs y).surjective (w i)
  exact ⟨_, IsLogChart.of_open p ((show p.mapOs y ∘ z = w from funext e).symm ▸ h)⟩

open IsLocalRing

lemma IsLogChart.parameters {x : X} {z : ι → X.Os x} (h : IsLogChart f D x z) :
    ∃ (n : ℕ) (t : Fin n → maximalIdeal (X.Os x)),
      LinearIndependent (ResidueField (X.Os x)) (fun i => jet _ (t i)) ∧
      (boundaryIdeal D).stalk x = Ideal.span {∏ i, (t i).val} := by
  classical
  let p := fun i => ¬ IsUnit (z i)
  let e := (Fintype.equivFin {i // p i}).symm
  let t := fun i => (⟨z (e i), (e i).prop⟩ : maximalIdeal (X.Os x))
  refine ⟨_, t, (h.chart.coord.restrict
    (Subtype.val_injective.comp e.injective)).linearIndependent_jet t, ?_⟩
  have hu : IsUnit (∏ i : {i // ¬ p i}, z i) :=
    Finset.prod_induction _ _ (fun _ _ => IsUnit.mul) isUnit_one fun i _ => not_not.mp i.prop
  rw [h.eqn, ← Fintype.prod_subtype_mul_prod_subtype p z,
    Ideal.span_singleton_mul_right_unit hu,
    ← e.prod_comp (fun i => z i)]

end

lemma ZariskiLocallyCrossing.exists_logChart [IsReduced S]
    (h : ZariskiLocallyCrossing f D) (x : X) :
    ∃ (n : ℕ) (z : Fin n → X.Os x), IsLogChart f D x z := by
  obtain ⟨U, hx, _, _, _, ha⟩ := h x
  obtain ⟨z, hz⟩ := ha.snc.exists_logChart ⟨x, hx⟩ rfl
  exact ⟨_, exists_logChart_of_open U.ι hz⟩

variable {k : Type} [Field k] [PerfectField k] {π : X ⟶ Sp k} [CompactSpace X]

theorem snc_iff_localParameters :
    SNC π D ↔ Smooth π ∧ IsClosed D ∧ localParameters (boundaryIdeal D) := by
  constructor
  · intro h
    refine ⟨h.smooth, h.isClosed, ?_⟩
    intro x
    obtain ⟨_, hz⟩ := h.exists_logChart x rfl
    exact hz.parameters
  · rintro ⟨_, hD, hp⟩
    obtain ⟨_, _, hs, e⟩ := (local_iff_labels π _).mp hp
    refine ⟨_, _, hs, fun x => ?_⟩
    rw [← mem_support_boundaryIdeal hD, e]
    simp only [mem_support_prod, Finset.mem_univ, true_and]

theorem snc_iff_logChart :
    SNC π D ↔ IsClosed D ∧ ∀ x : X, ∃ (n : ℕ) (z : Fin n → X.Os x), IsLogChart π D x z := by
  refine ⟨fun h => ⟨h.isClosed, fun x => ⟨_, h.exists_logChart x rfl⟩⟩, ?_⟩
  rintro ⟨hD, h⟩
  choose n z hz using h
  exact snc_iff_localParameters.mpr
    ⟨Scheme.Hom.smooth_iff_forall_smoothAt.mpr (fun x => (hz x).chart.coord.smoothAt),
      hD, fun x => (hz x).parameters⟩

theorem snc_iff_zariskiLocallyCrossing :
    SNC π D ↔ ZariskiLocallyCrossing π D :=
  ⟨SNC.zariskiLocallyCrossing, fun h =>
    snc_iff_logChart.mpr ⟨h.etale.nc.isClosed, h.exists_logChart⟩⟩

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_RegularParameters
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# NC and SNC by products of parameters
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

section Ring

open Module IsLocalRing

variable {R : Type} [CommRing R] [IsRegularLocalRing R]

private lemma maximalImage :
    (maximalIdeal R).cotangentImage = ⊤ := by
  refine top_unique ?_
  intro v _
  obtain ⟨a, rfl⟩ := (maximalIdeal R).toCotangent_surjective v
  exact Ideal.mem_cotangentImage.mpr ⟨a, a.property, rfl⟩

private lemma full_parameters {ι : Type}
    (b : Basis ι (ResidueField R) (CotangentSpace R))
    (z : ι → maximalIdeal R) (h : ∀ j, b j = jet R (z j))
    (n : ℕ) (i : Fin n → ι) (hi : Function.Injective i) :
    ParameterEquation (Ideal.span {∏ j, (z (i j)).val}) := by
  have := b.linearIndependent.finite
  have hl : LinearIndependent (ResidueField R) (fun j => jet R (z j)) := by
    rw [← funext h]
    exact b.linearIndependent
  refine ⟨ι, inferInstance, fun j => (z j).val, fun _ _ e =>
    hl.injective (congrArg (jet R) (Subtype.ext e)), ?_, ?_, n, i, hi, rfl⟩
  · refine ker_residue.symm.trans (IsRegularLocalRing.ker_eq_span (residue R)
      residue_surjective z (fun i => ker_residue.ge (z i).property) hl ?_)
    rw [ker_residue, Ideal.cotangentRank, maximalImage, finrank_top, finrank_eq_nat_card_basis b]
  · rw [IsRegularLocalRing.dim_eq, embeddingDim, finrank_eq_nat_card_basis b]

lemma parameterEquation_iff (I : Ideal R) :
    ParameterEquation I ↔
      ∃ (n : ℕ) (t : Fin n → maximalIdeal R),
        LinearIndependent (ResidueField R) (fun j => jet R (t j)) ∧
          I = Ideal.span {∏ j, (t j).val} := by
  constructor
  · rintro ⟨ι, _, z, _, hz, hd, n, i, hi, e⟩
    let t : ι → maximalIdeal R := fun j => ⟨z j, hz.ge (Ideal.subset_span ⟨j, rfl⟩)⟩
    let := Fintype.ofFinite ι
    have hl : LinearIndependent (ResidueField R) (fun j => jet R (t j)) := by
      apply linearIndependent_of_top_le_span_of_card_eq_finrank
      · rw [← Ideal.cotangentImage_span_range t]
        change ⊤ ≤ (Ideal.span (Set.range z)).cotangentImage
        rw [← hz, maximalImage]
      · rw [IsRegularLocalRing.dim_eq, embeddingDim, Nat.card_eq_fintype_card] at hd
        exact_mod_cast hd.symm
    exact ⟨n, t ∘ i, hl.comp i hi, e⟩
  · rintro ⟨n, t, h, rfl⟩
    let b := Basis.sumExtend h
    choose z e using fun j => (maximalIdeal R).toCotangent_surjective (b (.inr j))
    refine full_parameters b (Sum.elim t z) ?_ n Sum.inl Sum.inl_injective
    rintro (j|j)
    · unfold b
      rw [Basis.sumExtend, Basis.reindex_apply, Basis.extend_apply_self]
      rfl
    · exact (e j).symm

end Ring

open Scheme.IdealSheafData

variable {X : Scheme.{0}}

private lemma shrink_eq {I J : X.IdealSheafData} [IsLocallyNoetherian X] {x : X}
    (e : I.stalk x = J.stalk x) :
    ∃ U : X.Opens, x ∈ U ∧ I.comap U.ι = J.comap U.ι := by
  obtain ⟨s, h, ho, hx⟩ := mem_nhds_iff.mp
    ((I.fg.fgAt x).eventually_eq (J.fg.fgAt x) e)
  let U : X.Opens := ⟨s, ho⟩
  refine ⟨U, hx, ext_stalk (fun y => ?_)⟩
  have : I.stalk (U.ι y) = J.stalk (U.ι y) := h y.property
  rw [stalk_comap, stalk_comap, this]

open AffineSpace

variable {k : Type} [Field k] [PerfectField k] {I : X.IdealSheafData} {D : Set X}

private lemma exists_prod (π : X ⟶ Sp k) [Smooth π] {x : X}
    (h : ParameterEquation (I.stalk x)) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X), IsOpenImmersion p ∧ x ∈ Set.range p ∧
      ∃ (n : ℕ) (J : Fin n → Y.IdealSheafData), (p ≫ π).SNC J ∧ I.comap p = ∏ j, J j := by
  have := π.isRegularLocalRing x
  obtain ⟨n, t, hl, e⟩ := (parameterEquation_iff _).mp h
  obtain ⟨U, hx, a, _, ha, ht⟩ := (((π.smoothAt x).coord_iff_jet t).mpr hl).exists_affineSpace
  let J := fun j : Fin n => (coordIdeal (Sp k) j).comap a
  have hs : (U.ι ≫ π).SNC J := ha ▸ ((snc_coordIdeal (Fin n) (Sp k)).precomp a)
  have := LocallyOfFiniteType.isLocallyNoetherian (U.ι ≫ π)
  let y : U.toScheme := ⟨x, hx⟩
  let φ : X.Os x →+* U.toScheme.Os y := U.ι.mapOs y
  obtain ⟨V, hy, eV⟩ := shrink_eq (I := I.comap U.ι) (J := ∏ j, J j) (x := y) (by
    rw [stalk_comap]
    change (I.stalk x).map φ = _
    rw [e, Ideal.map_span, Set.image_singleton, map_prod,
      ← Ideal.prod_span_singleton, stalk_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [show J j = (coordIdeal (Sp k) j).comap a from rfl, stalk_comap_coordIdeal]
    exact congrArg (fun a : U.toScheme.Os y => Ideal.span {a}) (ht j).symm)
  refine ⟨_, V.ι ≫ U.ι, inferInstance, ⟨⟨_, hy⟩, rfl⟩, ?_⟩
  rw [Category.assoc, comap_comp, eV, comap_prod]
  exact ⟨_, _, hs.precomp _, rfl⟩

open OAI.NumberTheory.Transcendence.Geo.SmoothID

omit [PerfectField k] in
private lemma parameterSNC_iff_local (π : X ⟶ Sp k) [Smooth π] :
    ParameterSNC I ↔ localParameters I := by
  refine forall_congr' (fun x => ?_)
  have := π.isRegularLocalRing x
  exact parameterEquation_iff _

variable {π : X ⟶ Sp k}

omit [PerfectField k] in
lemma SNC.parameterSNC (h : SNC π D) : ParameterSNC (boundaryIdeal D) := by
  have := h.smooth
  rw [parameterSNC_iff_local π]
  intro x
  obtain ⟨_, hz⟩ := h.exists_logChart x rfl
  exact hz.parameters

omit [PerfectField k] in
lemma NC.parameterNC (h : NC π D) : ParameterNC (boundaryIdeal D) := by
  intro x
  obtain ⟨_, p, hp, ⟨y, rfl⟩, hs⟩ := h x
  refine ⟨_, p, hp, y, rfl, ?_⟩
  rw [← boundaryIdeal_comap]
  exact hs.parameterSNC y

lemma ParameterSNC.parameterNC (h : ParameterSNC I) : ParameterNC I := by
  intro x
  refine ⟨_, 𝟙 X, inferInstance, x, rfl, ?_⟩
  rw [comap_id]
  exact h x

lemma ParameterNC.exists_snc (π : X ⟶ Sp k) [Smooth π] (h : ParameterNC I) (x : X) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧ x ∈ Set.range p ∧
      SNC (p ≫ π) (p ⁻¹' I.support) ∧
      I.comap p = boundaryIdeal (p ⁻¹' I.support) := by
  obtain ⟨_, a, _, y, rfl, hy⟩ := h x
  obtain ⟨_, b, _, ⟨z, rfl⟩, _, J, hJ, e⟩ := exists_prod (a ≫ π) hy
  rw [← comap_comp] at e
  have hm : ∀ t, t ∈ (b ≫ a) ⁻¹' I.support ↔ ∃ j, t ∈ (J j).support := by
    intro t
    rw [Set.mem_preimage]
    change _ ∈ I.support ↔ _
    rw [← mem_support_comap, e, mem_support_prod]
    simp only [Finset.mem_univ, true_and]
  refine ⟨_, b ≫ a, inferInstance, ⟨z, rfl⟩, ?_, ?_⟩
  · rw [Category.assoc]
    exact ⟨_, _, hJ, hm⟩
  · rw [boundaryIdeal_eq_prod hJ hm]
    exact e

lemma ParameterNC.nc (π : X ⟶ Sp k) [Smooth π] (h : ParameterNC I) : NC π I.support := by
  intro x
  obtain ⟨_, _, hp, hx, hs, _⟩ := h.exists_snc π x
  exact ⟨_, _, hp, hx, hs⟩

lemma ParameterNC.eq (π : X ⟶ Sp k) [Smooth π] (h : ParameterNC I) :
    I = boundaryIdeal I.support := by
  apply ext_stalk
  intro x
  obtain ⟨_, p, _, ⟨y, rfl⟩, _, e⟩ := h.exists_snc π x
  apply ideal_map_injective p y
  rw [← stalk_comap, ← stalk_comap, ← boundaryIdeal_comap, e]

theorem parameterNC_iff (π : X ⟶ Sp k) [Smooth π] :
    ParameterNC I ↔ NC π I.support ∧ I = boundaryIdeal I.support :=
  ⟨fun h => ⟨h.nc π, h.eq π⟩, fun ⟨h, e⟩ => e.symm ▸ h.parameterNC⟩

theorem nc_iff_parameterNC [Smooth π] :
    NC π D ↔ IsClosed D ∧ ParameterNC (boundaryIdeal D) := by
  refine ⟨fun h => ⟨h.isClosed, h.parameterNC⟩, fun ⟨hD, h⟩ => ?_⟩
  simpa only [coe_support_boundaryIdeal, hD.closure_eq] using h.nc π

theorem snc_iff_parameterSNC [Smooth π] [CompactSpace X] :
    SNC π D ↔ IsClosed D ∧ ParameterSNC (boundaryIdeal D) := by
  rw [snc_iff_localParameters, parameterSNC_iff_local π,
    and_iff_right (inferInstance : Smooth π)]

theorem parameterSNC_iff (π : X ⟶ Sp k) [Smooth π] [CompactSpace X] :
    ParameterSNC I ↔ SNC π I.support ∧ I = boundaryIdeal I.support := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => e.symm ▸ h.parameterSNC⟩
  have e := h.parameterNC.eq π
  exact ⟨snc_iff_parameterSNC.mpr ⟨I.support.isClosed, e ▸ h⟩, e⟩

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_CanonicalComparison
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparisons of canonical bundles (statements)
-/

section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

lemma constRdim (f : X ⟶ S) [Smooth f] [PreconnectedSpace X] : ConstRdim f :=
  have ⟨_, e⟩ := f.isLocallyConstant_rdim.exists_eq_const
  ⟨_, congrFun e⟩

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_JacobianScalar
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSky _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearTower _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instScalarFOppositeObjPre _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.scalarTot _root_.OAI.NumberTheory.Transcendence.CxSh.instIsLinearCosimp _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.scalarGod _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The determinant line and Jacobian scalar

For vector bundles of rank n on a scheme, we identify a line representing
the determinant. We deduce multiplicativity of this line in exact sequences.
After a choice of identification, we have volume functions (regular in
this line), with a simple formula under bundle maps. Their conversion factor
is the Jacobian scalar, regular in the ratio of determinant lines.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.ModSh

open LineBundle

variable {X Y : Scheme.{0}} {M N P : ModSh X.𝒪}

variable {n : ℕ}

lemma detLine_zero_rank (h : M.VBOfRank 0) : M.detLine.Isomorphic 1 := by
  rw [isomorphic_iff_equiv, toMod_one]
  exact ⟨h.detEquiv.symm.trans M.exteriorZero⟩

lemma detLine_exact {a b c : ℕ} (u : M.Hom N) (v : N.Hom P)
    (hu : ∀ x, Function.Injective (u x))
    (he : ∀ x, Function.Exact (u x) (v x))
    (hv : ∀ x, Function.Surjective (v x))
    (hM : M.VBOfRank a) (hN : N.VBOfRank b) (hP : P.VBOfRank c) (hr : a + c = b) :
    N.detLine.Isomorphic (M.detLine * P.detLine) := by
  rw [isomorphic_iff_equiv, toMod_mul]
  exact ⟨hN.detEquiv.symm.trans <|
    (detExact u v hu he hv hM.exists_basis hP.exists_basis hr).symm.trans <|
    (hM.detEquiv.tensor hP.detEquiv).trans <|
    tensorTwist _ _⟩

open Module

namespace VBOfRank

variable (h : M.VBOfRank n) {x : X}

lemma volume_basis (b : Basis (Fin n) (X.Os x) (M x)) (v : Fin n → M x) :
    h.volume x v = h.volume x b * b.det v :=
  DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b (h.volume x)) v

lemma isUnit_volume_basis (b : Basis (Fin n) (X.Os x) (M x)) :
    IsUnit (h.volume x b) := by
  obtain ⟨w, e⟩ := (h.detLinearEquiv x).surjective 1
  refine isUnit_iff_exists_inv'.mpr ⟨Wedge.volume b w, ?_⟩
  change Wedge.volume b w • h.detLinearEquiv x (Wedge.wedge _ n b) = _
  rw [← map_smul, Wedge.volume_smul, e]

lemma exists_os_basis (h : M.VBOfRank n) (x : X) :
    Nonempty (Basis (Fin n) (X.Os x) (M x)) :=
  h.exists_basis x

lemma isUnit_volume_iff (v : Fin n → M x) :
    IsUnit (h.volume x v) ↔ ∃ b : Basis (Fin n) (X.Os x) (M x), ⇑b = v := by
  refine ⟨?_, by rintro ⟨b, rfl⟩; exact h.isUnit_volume_basis b⟩
  obtain ⟨b⟩ := h.exists_os_basis x
  rw [h.volume_basis b, IsUnit.mul_iff, ← b.is_basis_iff_det]
  rintro ⟨_, hi, hs⟩
  exact ⟨Basis.mk hi hs.ge, Basis.coe_mk ..⟩

end VBOfRank

namespace Map

variable {Q : ModSh Y.𝒪} {p : Y ⟶ X}

section

variable {L : X.Line} {K : Y.Line} (u : Map p.map𝒪 L.toMod K.toMod)

lemma reg_lineScalar : (K / p.lineMap L).Reg u.lineScalar := by
  rw [div_eq_mul_inv, mul_comm]
  exact fun x => twRegOn_lineCoeff ((p.map𝒪.isBC_mapLine L).lift u) (Set.mem_univ x)

lemma lineScalar_mul_mapOs (y : Y) (a : X.Os (p y)) :
    u.lineScalar y * p.mapOs y a = u.stalkOs y a := by
  rw [mul_comm]
  exact (lineCoeff_apply ((p.map𝒪.isBC_mapLine L).lift u) y _).trans
    ((p.map𝒪.isBC_mapLine L).lift_apply u y a)

end

variable (u : Map p.map𝒪 M Q) (h : M.VBOfRank n) (k : Q.VBOfRank n)

lemma reg_jacobian : (Q.detLine / p.lineMap M.detLine).Reg (u.jacobian h k) :=
  (u.detMap h k).reg_lineScalar

lemma volume_comp (y : Y) (v : Fin n → M (p y)) :
    k.volume y (u.stalkOs y ∘ v) =
      u.jacobian h k y * p.mapOs y (h.volume (p y) v) := by
  rw [jacobian, lineScalar_mul_mapOs]
  apply congrArg (k.detLinearEquiv y)
  change Wedge.wedge _ _ _ = Wedge.mapₛₗ _ (u.stalkOs y)
    ((h.detLinearEquiv (p y)).symm (h.detLinearEquiv (p y) (Wedge.wedge _ _ _)))
  rw [LinearEquiv.symm_apply_apply, Wedge.mapₛₗ_wedge]

lemma isUnit_jacobian_iff (y : Y) :
    IsUnit (u.jacobian h k y) ↔ OAI.NumberTheory.Transcendence.IsBC (p.mapOs y) (u.stalkOs y) := by
  obtain ⟨b⟩ := h.exists_os_basis (p y)
  refine ((and_iff_left ((h.isUnit_volume_basis b).map (p.mapOs y))).symm).trans ?_
  rw [← IsUnit.mul_iff,
    ← u.volume_comp h k, k.isUnit_volume_iff]
  constructor
  · rintro ⟨c, e⟩
    exact OAI.NumberTheory.Transcendence.IsBC.of_basis b c _ (congrFun e.symm)
  · intro hb
    exact ⟨hb.basis b, funext (hb.basis_apply b)⟩

variable {u}

lemma IsBC.vbOfRank (hu : u.IsBC) (h : M.VBOfRank n) : Q.VBOfRank n :=
  fun _ => hu.isPullOn.freeAt Filter.univ_mem (h _)

lemma IsBC.detLine (hu : u.IsBC) (h : M.VBOfRank n) :
    Q.detLine.Isomorphic (p.lineMap M.detLine) := by
  have k := hu.vbOfRank h
  have : IsUnit (u.jacobian h k) :=
    Pi.isUnit_iff.mpr fun y => (u.isUnit_jacobian_iff h k y).mpr (hu y)
  exact Isomorphic.symm ⟨this.unit, principal_mul_eq_iff.mpr (u.reg_jacobian h k)⟩

end Map

lemma VBOfRank.pull (h : M.VBOfRank n) (p : Y ⟶ X) :
    (p.map𝒪.pullMod M).VBOfRank n :=
  (p.map𝒪.isBC_unitMod M).vbOfRank h

lemma VBOfRank.detLine_pull (h : M.VBOfRank n) (p : Y ⟶ X) :
    (p.map𝒪.pullMod M).detLine.Isomorphic (p.lineMap M.detLine) :=
  (p.map𝒪.isBC_unitMod M).detLine h

end OAI.NumberTheory.Transcendence.ModSh
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Cotangent
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSky _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearTower _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instScalarFOppositeObjPre _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.scalarTot _root_.OAI.NumberTheory.Transcendence.CxSh.instIsLinearCosimp _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.scalarGod _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Base.instMonoLogSchι _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cotangent bundle -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry.cotangent

variable {X Y S T : Scheme.{0}} {f : X ⟶ S}

open LogSch

lemma dx_rel (f : X ⟶ S) (x : X) (a : S.Os (f x)) :
    dx f x (f.mapOs x a) = 0 :=
  Diff.rel_dx ((unitsMap f).log.stalk x) a

variable {x : X} {ι : Type*} {z : ι → X.Os x}

lemma basis_apply (h : f.Chart x z) (i) : basis h i = dx f x (z i) :=
  (family f).strictBasis_apply (unitsMap_strict f x) h i

variable {p : Y ⟶ X} {q : T ⟶ S}

section

variable {g : Y ⟶ T}

lemma mapSquare_dx (w : p ≫ f = g ≫ q) (y : Y) (a : X.Os (p y)) :
    (mapSquare w).stalkOs y (dx f (p y) a) = dx g y (p.mapOs y a) :=
  ((familyMap w).allows y).omegaMap_dx a

lemma isBC_of_chart (w : p ≫ f = g ≫ q) {y : Y} {z : ι → X.Os (p y)}
    (hf : f.Chart (p y) z) (hg : g.Chart y (p.mapOs y ∘ z)) :
    IsBC (p.mapOs y) ((mapSquare w).stalkOs y) :=
  IsBC.of_basis (basis hf) (basis hg) _ fun i => by
    rw [basis_apply, basis_apply, mapSquare_dx]; rfl

lemma isBC_mapSquare [Smooth f] (sq : IsPullback p g f q) : (mapSquare sq.w).IsBC := by
  intro y
  obtain ⟨z, h⟩ := (f.smoothAt (p y)).exists_chart
  exact isBC_of_chart _ h (h.baseChange sq)

end

variable {g : Y ⟶ S}

lemma mapOver_dx (w : p ≫ f = g) (y : Y) (a : X.Os (p y)) :
    (mapOver w).stalkOs y (dx f (p y) a) = dx g y (p.mapOs y a) :=
  mapSquare_dx _ _ _

lemma isBC_of_etaleAt [Smooth f] (w : p ≫ f = g) {y : Y} (hp : p.EtaleAt y) :
    IsBC (p.mapOs y) ((mapOver w).stalkOs y) := by
  obtain ⟨z, h⟩ := (f.smoothAt (p y)).exists_chart
  exact isBC_of_chart _ h (w ▸ h.precomp hp)

lemma isBC_mapOver [Smooth f] [Etale p] (w : p ≫ f = g) : (mapOver w).IsBC :=
  fun y => isBC_of_etaleAt w (p.etaleAt y)

end OAI.NumberTheory.Vojta.Geometry.cotangent
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_LogCotangent
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Log cotangent bundle on an SNC pair -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry.logCotangent

open LogSch

variable {X Y S : Scheme.{0}} {x : X} {f : X ⟶ S} {D : Set X}

section

variable (f D)

lemma dx_α (m : MonoidAt D x) : dx f D x (α D x m) = α D x m • dlog f D x m :=
  ((family f D).diff.stalk x).dx_α m

lemma inclusion_dx (x : X) (a : X.Os x) :
    (inclusion f D).stalkOs x (cotangent.dx f x a) = dx f D x a :=
  (((familyForget f D).allows x).omegaMap_dx a).trans <|
    congrArg (dx f D x) (DFunLike.congr_fun (Scheme.Hom.id_mapOs x) a)

end

section

variable {p : Y ⟶ X} {g : Y ⟶ S} {E : Set Y}

lemma mapOver_dx (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ) (y : Y) (a : X.Os (p y)) :
    (mapOver w s).stalkOs y (dx f D (p y) a) = dx g E y (p.mapOs y a) :=
  ((familyMap w s).allows y).omegaMap_dx a

end

end OAI.NumberTheory.Vojta.Geometry.logCotangent
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Volume
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Volumes of coordinate tuples -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S : Scheme.{0}} {f : X ⟶ S} {p : Y ⟶ X} {g : Y ⟶ S} {n : ℕ}

namespace SmoothN

lemma exists_chart (h : SmoothN f n) (x : X) : ∃ z : Fin n → X.Os x, f.Chart x z :=
  have := h.smooth
  h.rdim x ▸ (f.smoothAt x).exists_chart

lemma precomp (h : SmoothN f n) (p : Y ⟶ X) [Etale p] : SmoothN (p ≫ f) n :=
  have := h.smooth
  ⟨inferInstance, fun y => by rw [p.rdim_comp, h.rdim, p.rdim_of_etale, zero_add]⟩

lemma volume_chart (h : SmoothN f n) {x : X} {z : Fin n → X.Os x} (c : f.Chart x z) :
    IsUnit (h.volume x z) :=
  h.cot.isUnit_volume_iff _ |>.mpr ⟨_, funext (cotangent.basis_apply c)⟩

variable (h : SmoothN f n) (k : SmoothN g n)

lemma reg_jacobian (w : p ≫ f = g) :
    (canonical g / p.lineMap (canonical f)).Reg (h.jacobian k w) :=
  (cotangent.mapOver w).reg_jacobian h.cot k.cot

lemma volume_pull (w : p ≫ f = g) (y : Y) (z : Fin n → X.Os (p y)) :
    k.volume y (p.mapOs y ∘ z) = h.jacobian k w y * p.mapOs y (h.volume (p y) z) := by
  rw [volume, volume, jacobian, ← (cotangent.mapOver w).volume_comp]
  exact congrArg (k.cot.volume y) (funext fun i => (cotangent.mapOver_dx w y (z i)).symm)

lemma isUnit_jacobian (w : p ≫ f = g) {y : Y} (hp : p.EtaleAt y) :
    IsUnit (h.jacobian k w y) :=
  have := h.smooth
  ((cotangent.mapOver w).isUnit_jacobian_iff h.cot k.cot y).mpr (cotangent.isBC_of_etaleAt w hp)

lemma volume_etale (w : p ≫ f = g) {y : Y} (hp : p.EtaleAt y) (z : Fin n → X.Os (p y)) :
    Associated (p.mapOs y (h.volume (p y) z)) (k.volume y (p.mapOs y ∘ z)) := by
  rw [h.volume_pull k w, mul_comm]
  exact associated_mul_unit_right _ _ (h.isUnit_jacobian k w hp)

end SmoothN

variable {K : Type} [Field K]

namespace SNCN

open logCotangent

variable {f : X ⟶ Sp K} {D : Set X}

variable (h : SNCN f D n)

lemma volume_incl (x : X) (z : Fin n → X.Os x) :
    h.volume x z = h.sectionIncl x * h.dim.volume x z := by
  refine Eq.trans ?_ (((inclusion f D).volume_comp h.dim.cot h.logCot x
    (cotangent.dx f x ∘ z)).trans (congrArg (h.sectionIncl x * ·)
      (DFunLike.congr_fun (Scheme.Hom.id_mapOs x) (h.dim.volume x z))))
  exact congrArg (h.logCot.volume x) (funext fun i => (inclusion_dx f D x (z i)).symm)

lemma volume_dlog (x : X) (m : Fin n → MonoidAt D x) :
    h.volume x (α D x ∘ m) =
      (∏ i, α D x (m i)) * h.logCot.volume x (_root_.OAI.NumberTheory.Vojta.Geometry.logCotangent.dlog f D x ∘ m) :=
  (congrArg (h.logCot.volume x) (funext fun i => dx_α f D (m i))).trans
    ((h.logCot.volume x).map_smul_univ (α D x ∘ m) (_root_.OAI.NumberTheory.Vojta.Geometry.logCotangent.dlog f D x ∘ m))

lemma volume_chart {x : X} {z : Fin n → X.Os x} (c : IsLogChart f D x z) :
    Associated (boundarySection D x) (h.volume x z) := by
  refine (c.associated h.snc.nc.isCartier).trans ?_
  obtain ⟨m, _, e⟩ := c.freeGenerators h.snc.nc
  obtain rfl : z = α D x ∘ m := (funext e).symm
  obtain ⟨b, hb⟩ := exists_basis h.snc.nc m c
  rw [h.volume_dlog]
  exact associated_mul_unit_right _ _ ((h.logCot.isUnit_volume_iff _).mpr ⟨b, funext hb⟩)

lemma associated_sectionIncl (x : X) : Associated (boundarySection D x) (h.sectionIncl x) := by
  obtain ⟨z, c⟩ := h.snc.exists_logChart x (h.dim.rdim x)
  refine (h.volume_chart c).trans ?_
  rw [h.volume_incl]
  exact (associated_mul_unit_right _ _ (h.dim.volume_chart c.chart)).symm

lemma associated_volume (x : X) (z : Fin n → X.Os x) :
    Associated (boundarySection D x * h.dim.volume x z) (h.volume x z) := by
  rw [h.volume_incl]
  exact (h.associated_sectionIncl x).mul_right _

variable {g : Y ⟶ Sp K} {E : Set Y}

lemma volume_pull (k : SNCN g E n) (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ)
    (y : Y) (z : Fin n → X.Os (p y)) :
    k.volume y (p.mapOs y ∘ z) = (mapOver w s).jacobian h.logCot k.logCot y *
      p.mapOs y (h.volume (p y) z) := by
  rw [volume, volume, ← (mapOver w s).volume_comp]
  exact congrArg (k.logCot.volume y) (funext fun i => (mapOver_dx w s y (z i)).symm)

lemma boundary_dvd (h : SNCN f D n) (k : SNCN g E n)
    (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ)
    (y : Y) (z : Fin n → X.Os (p y)) :
    p.mapOs y (boundarySection D (p y)) ∣
      boundarySection E y * k.dim.volume y (p.mapOs y ∘ z) := by
  refine dvd_trans ?_ (k.associated_volume _ _).symm.dvd
  rw [h.volume_pull k w s]
  exact dvd_mul_of_dvd_right (map_dvd _ (dvd_trans (dvd_mul_right _ _)
    (h.associated_volume _ _).dvd)) _

end SNCN

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_BundleProperties
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.PSpace.compactSpace_absolute _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open scoped RingSh.Realization

namespace OAI.NumberTheory.Vojta.Geometry
namespace BoundaryProperties

variable {X : Scheme.{0}} {n : ℕ}

namespace Alt

variable {A P N N' : X.Modules}

lemma post_bijective {P' : X.Modules} (i : P ≅ P') (j : N ≅ N') (a : Alt A P n)
    (ha : Function.Bijective (a.post (N := N))) :
    Function.Bijective ((a.post i.hom).post (N := N')) := by
  rw [← Function.Bijective.of_comp_iff _ (i.homCongr j).bijective]
  convert (congrPost j).bijective.comp ha using 1
  all_goals try with_reducible_and_instances rfl
  funext h
  change (a.post i.hom).post ((i.homCongr j) h) = (a.post h).post j.hom
  rw [post_comp, post_comp, i.homCongr_apply, i.hom_inv_id_assoc]

lemma exterior {P' : X.Modules} (i : P ≅ P') (a : Alt A P n)
    (ha : ∀ M, Function.Bijective (a.post (N := X.modFunctor.obj M))) :
    IsExterior A P' n := by
  let b := a.post i.hom
  refine ⟨b, fun N v => ?_⟩
  have hh : Function.Bijective (b.post (N := N)) :=
    post_bijective i (X.modEquivalence.counitIso.app N) a (ha _)
  obtain ⟨h, rfl⟩ := hh.surjective v
  exact ⟨h, fun _ _ => rfl, fun _ hh' => hh.injective (Alt.ext (funext fun U =>
    AlternatingMap.ext (hh' U)))⟩

end Alt

variable {M N : ModSh.{0, 0, 0} X.𝒪}

lemma exterior {P : X.Modules} (i : F (M.exterior n) ≅ P) : IsExterior (F M) P n := by
  let a := ofSecAlt (M.wedgeSh n).toSecAlt
  refine Alt.exterior i a fun N => ?_
  have hf : Function.Bijective (X.modFunctor.map (X := M.exterior n) (Y := N)) :=
    ⟨X.modFunctor.map_injective, X.modFunctor.map_surjective⟩
  rw [← Function.Bijective.of_comp_iff _ hf]
  exact ((M.exteriorUniversal N n).trans altEquiv).bijective

lemma sections {U : X.Opens} {s : M.Raw} (hs : M.sheets.RegOn (U : Set X) s) :
    ∃ t : Γ(F M, U), ∀ x (hx : x ∈ U),
      X.modStalk M x ((F M).presheaf.germ U x hx t) = s x :=
  ⟨M.sheets.mkSec _ (Sheets.regOn_iff_good.mp hs), fun x hx => X.modStalk_germ M U x hx _⟩

open Topology Filter

lemma locFree (h : M.VBOfRank n) : LocFree (F M) n := by
  intro x
  obtain ⟨s, hs, e⟩ := ModSh.freeAt_iff_basis.mp (h x)
  have he : ∀ᶠ y : X in 𝓝 x, (∀ i, M.RegAt y (s i)) ∧
      ∃ b : Module.Basis (Fin n) (X.Os y) (M y), ∀ i, b i = s i y :=
    Eventually.and (eventually_all.mpr fun i => Sheets.RegAt.eventually (hs i)) e
  obtain ⟨U, hU, hO, hx⟩ := mem_nhds_iff.mp he
  choose t ht using fun i => sections (M := M) (U := ⟨U, hO⟩) (s := s i)
    (fun _ hy => (hU hy).1 i)
  refine ⟨⟨U, hO⟩, hx, t, fun y hy => ?_⟩
  obtain ⟨b, hb⟩ := (hU hy).2
  refine ⟨b.map (X.modStalk M y).symm, fun i => ?_⟩
  rw [Module.Basis.map_apply, hb, ← ht i y hy]
  exact (X.modStalk M y).symm_apply_apply _

lemma divisor {D : Set X} (hc : (boundaryIdeal D).IsCartier) :
    IsDivisorLine (boundaryIdeal D) (sheaf (boundaryLine D)) := by
  obtain ⟨t, ht⟩ := sections (M := (boundaryLine D).toMod) (U := ⊤) (s := boundarySection D)
    (fun x _ => (cuts_boundary hc).reg x)
  refine ⟨t, fun x => ⟨X.modStalk _ x, ?_⟩⟩
  have e : (X.modStalk (boundaryLine D).toMod x
      ((sheaf (boundaryLine D)).presheaf.germ ⊤ x trivial t) : X.Os x) =
      boundarySection D x := ht x _
  rw [e]
  exact ⟨(cuts_boundary hc).stalk x, (cuts_boundary hc).regular hc x⟩

open Scheme.IdealSheafData

lemma facts {k : Type} [Field k] [CharZero k] [IsIntegral X] [CompactSpace X]
    (π : X ⟶ Sp k) [IsProper π] : Facts π where
  snc D := by
    constructor
    · intro h
      have := h.smooth
      exact ⟨h.smooth, snc_iff_parameterSNC.mp h⟩
    · rintro ⟨_, h⟩
      exact snc_iff_parameterSNC.mpr h
  nc _ := nc_iff_parameterNC
  sncIdeal _ := parameterSNC_iff π
  ncIdeal _ := parameterNC_iff π
  coordinates _ := ⟨nc_iff_etaleLocallyCrossing, snc_iff_zariskiLocallyCrossing⟩
  geometric := by
    intro _ K _ _ _ X' p π' sq
    refine ⟨nc_iff_baseChange sq, fun I => ?_⟩
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    have : Smooth π' := MorphismProperty.of_isPullback (P := @Smooth) sq ‹Smooth π›
    rw [parameterNC_iff π, parameterNC_iff π',
      show ((I.comap p).support : Set X') = p ⁻¹' I.support from
        Set.ext (fun _ => mem_support_comap ..), ← nc_iff_baseChange sq]
    refine and_congr_right fun h => ?_
    rw [h.boundaryIdeal_baseChange sq]
    refine ⟨fun e => congrArg (fun J : X.IdealSheafData => J.comap p) e,
      fun e => ext_stalk fun x => ?_⟩
    have : Surjective (Sp.map (algebraMap k K)) :=
      ⟨fun _ => ⟨Classical.ofNonempty, Subsingleton.elim _ _⟩⟩
    have : Surjective p := MorphismProperty.of_isPullback (P := @Surjective) sq.flip this
    have : Flat p := MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
    obtain ⟨y, rfl⟩ := p.surjective x
    exact ideal_map_injective p y (by rw [← stalk_comap, ← stalk_comap, e])
  subset _ := SNC.nc
  empty := ⟨snc_empty _, ((LineBundle.Isomorphic.refl _).mul boundaryLine_empty).trans
    (by rw [mul_one])⟩
  divisor _ h := ⟨(coe_support_boundaryIdeal _).trans h.isClosed.closure_eq,
    reduced_boundaryIdeal _, divisor h.isCartier⟩
  canonical := by
    intro
    obtain ⟨n, e⟩ := constRdim π
    have h := cotangent.vb e
    let x : X := Classical.ofNonempty
    exact ⟨n, F (cotangent π), by rw [← π.rdim_eq_dim x, e],
      ⟨_, Scheme.relativeDx_universal (LogSch.unitsMap_strict π)⟩,
      locFree h, exterior (X.modFunctor.mapIso h.detEquiv.toIso)⟩

end BoundaryProperties

theorem logMeaning : LogMeaning := by
  intro _ _ _ _ _ π _
  have := QuasiCompact.compactSpace_of_compactSpace π
  exact BoundaryProperties.facts π

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Comparison_Variety
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.LineBundle.powMap_apply _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Variety facts and log canonical line -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped OAI.NumberTheory.Transcendence.RingSh.Realization

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (lineMeaning logMeaning volumeSpec)
open Geometry.Bridge (sheaf)

variable {X : Scheme.{0}}
variable {L L' : X.Line} {M N : X.Modules}

variable {k : Type} [Field k] {π : X ⟶ sp k}

/-! ### Positivity -/

lemma Represents.ample_iff (h : Represents L M) [CompactSpace X] :
    Ample M ↔ L.IsAmple := by
  constructor
  · refine fun a => ⟨inferInstance, fun x => ?_⟩
    obtain ⟨n, hn, s, U, hx, hU⟩ := a x
    obtain ⟨e⟩ := h.pow n
    have r := raw_reg e s
    have hu y := (hU y).trans (raw_generates e ..)
    refine ⟨n, hn, raw e s, r, (hu x).mp hx, ?_⟩
    have eq : X.unitOpen (raw e s) = U.1 :=
      TopologicalSpace.Opens.ext (Set.ext fun y =>
        (lineMeaning.unitOpen _ _ r y).trans (hu y).symm)
    rw [eq]
    exact U.2
  · intro a x
    obtain ⟨n, hn, r, hr, hx, ha⟩ := a.exists_affine x
    obtain ⟨e⟩ := h.pow n
    obtain ⟨s, rfl⟩ := lift_global e hr
    have hu := lineMeaning.unitOpen _ _ hr
    exact ⟨n, hn, s, ⟨_, ha⟩, (hu x).mpr hx, fun y =>
      (hu y).trans (raw_generates e ..).symm⟩

private theorem global_iso (π : X ⟶ sp k) (e : M ≅ N) :
    letI := globals π M
    letI := globals π N
    Nonempty (Γ(M, ⊤) ≃ₗ[k] Γ(N, ⊤)) := by
  let := globals π M
  let := globals π N
  let f : Γ(M, ⊤) →ₗ[k] Γ(N, ⊤) := {
    __ := (e.hom.app ⊤).hom
    map_smul' a s := e.hom.app_smul (π.appTop ((Scheme.ΓSpecIso (.of k)).inv a)) s }
  exact ⟨LinearEquiv.ofBijective f (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤))⟩

private lemma Represents.dimensionOfSections_eq (h : Represents L M) (π : X ⟶ sp k) :
    dimensionOfSections π M = Geometry.h0 π L := by
  obtain ⟨e⟩ := h
  obtain ⟨f⟩ := global_iso π e
  let := globals π M
  let := globals π (sheaf L)
  exact f.finrank_eq

lemma Represents.big_iff [CharZero k] (π : X ⟶ sp k) [IsProper π] [IsIntegral X] (h : Represents L M) :
    OAI.NumberTheory.Vojta.Big π M ↔ Geometry.Big L := by
  obtain ⟨d, hd, hiff, _⟩ := (volumeSpec π L).growth
  have e (n) := (h.pow n).dimensionOfSections_eq π
  simp_rw [Big, e, ← hd, hiff]
  simp

/-! ### Uniqueness of the canonical bundle -/

private lemma kahler_unique (h : IsKaehlerDifferentialSheaf π M) (h' : IsKaehlerDifferentialSheaf π N) :
    Nonempty (M ≅ N) := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨d', hd'⟩ := h'
  obtain ⟨f, hf⟩ := (hd N).surjective d'
  obtain ⟨g, hg⟩ := (hd' M).surjective d
  dsimp only at hf hg
  refine ⟨⟨f, g, (hd M).injective ?_, (hd' N).injective ?_⟩⟩
  · exact show (d.postcomp f.val).postcomp g.val = d from hf.symm ▸ hg
  · exact show (d'.postcomp g.val).postcomp f.val = d' from hg.symm ▸ hf

private lemma factor {P Q : X.Modules} {n : ℕ} (i : M ≅ N) {a : Alt M P n} {b : Alt N Q n}
    {f : P ⟶ Q} (hf : Factors a (pre i.hom b) f)
    {g : Q ⟶ P} (hg : Factors b (pre i.inv a) g) :
    Factors a a (f ≫ g) := by
  intro U v
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hf]
  refine (hg U (fun j => i.hom.app U (v j))).trans ?_
  refine congrArg (a.app U) (funext fun j => ?_)
  change (i.hom ≫ i.inv).app U (v j) = _
  rw [Iso.hom_inv_id]; rfl

private lemma exterior_unique {P Q : X.Modules} {n : ℕ}
    (h : IsExteriorPower M P n) (h' : IsExteriorPower N Q n) (i : M ≅ N) :
    Nonempty (P ≅ Q) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  obtain ⟨f, hf⟩ := (ha Q (pre i.hom b)).exists
  obtain ⟨g, hg⟩ := (hb P (pre i.inv a)).exists
  exact ⟨⟨f, g,
    (ha P a).unique (factor i hf hg) (fun _ _ => rfl),
    (hb Q b).unique (factor i.symm hg hf) (fun _ _ => rfl)⟩⟩

/-- The common differential sheaf has a unique rank, as seen at any one stalk. -/
lemma canonical_unique [Nonempty X]
    (h : Canonical π M) (h' : Canonical π N) : Nonempty (M ≅ N) := by
  obtain ⟨_, n, A, kA, lA, mA⟩ := h
  obtain ⟨_, d, B, kB, lB, mB⟩ := h'
  obtain ⟨i⟩ := kahler_unique kA kB
  let x : X := Classical.ofNonempty
  obtain ⟨_, hx, _, ha⟩ := lA x
  obtain ⟨a, _⟩ := ha x hx
  obtain ⟨_, hx, _, hb⟩ := lB x
  obtain ⟨b, _⟩ := hb x hx
  have nd : n = d := by
    simpa using Fintype.card_congr ((a.map (stalkEquiv i x)).indexEquiv b)
  subst d
  exact exterior_unique mA mB i

variable [CharZero k] [IsIntegral X]

lemma canonical [IsProper π] [Smooth π] :
    Canonical π (sheaf (Geometry.canonical π)) := by
  obtain ⟨n, M, _, h, l, a, hA⟩ := (logMeaning π).canonical
  exact ⟨(represents_sheaf _).line, n, M, h, l, ⟨a.app, a.natural⟩,
    fun N b => hA N ⟨b.app, b.natural⟩⟩

lemma normalCrossings_iff (π : X ⟶ sp k) [IsProper π] [Smooth π] (D : X.IdealSheafData) :
    HasNormalCrossings D ↔ Geometry.NC π D.support ∧ D = vanishing D.support :=
  (logMeaning π).ncIdeal D

lemma divisor (π : X ⟶ sp k) [IsProper π] [Smooth π]
    {D : X.IdealSheafData} (h : HasNormalCrossings D) :
    IsReduced D.subscheme ∧ IsEffectiveCartier D ∧ D = vanishing (D.support : Set X) := by
  obtain ⟨h', e⟩ := (normalCrossings_iff π D).mp h
  refine ⟨?_, (effectiveCartier_iff D).mpr ?_, e⟩
  · rw [e]
    exact ((logMeaning π).divisor _ h').2.1
  · rw [e]
    have := QuasiCompact.compactSpace_of_compactSpace π
    exact h'.isCartier

lemma logCanonical_iff [IsProper π] [Smooth π] {D : X.IdealSheafData} (h : HasNormalCrossings D) :
    IsLogCanonicalBundle π D M ↔ Represents (Geometry.logCanonical π D.support) M := by
  obtain ⟨_, eff, e⟩ := divisor π h
  let L := Geometry.canonical π
  let B := Geometry.cartierLine D
  have eq : Geometry.logCanonical π D.support = L * B :=
    congrArg (fun I => L * Geometry.cartierLine I) e.symm
  rw [eq]
  constructor
  · rintro ⟨_, _, k, b, ⟨i⟩⟩
    exact (Represents.mul (canonical_unique k canonical) ((lineOf_iff eff).mp b)).trans i.symm
  · rintro ⟨i⟩
    obtain ⟨j⟩ := (represents_sheaf L).mul (represents_sheaf B)
    exact ⟨_, _, canonical, (lineOf_iff eff).mpr (represents_sheaf _), ⟨i ≪≫ j.symm⟩⟩

theorem represents_logCanonicalBundle (π : X ⟶ sp k) [IsProper π] [Smooth π] {D : X.IdealSheafData} (h : HasNormalCrossings D) :
    Represents (Geometry.logCanonical π D.support) (logCanonicalBundle π D) :=
  (logCanonical_iff h).mp
    (Classical.epsilon_spec (p := IsLogCanonicalBundle π D)
      ⟨_, (logCanonical_iff h).mpr (represents_sheaf _)⟩)

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Comparison_GeneralType
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Resolution and general type -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (logMeaning)

variable {X Y : Scheme.{0}}

attribute [local instance] IsProjective.isProper

lemma projective_iff (f : Y ⟶ X) :
    OAI.NumberTheory.Vojta.Projective f ↔ IsProjective f := by
  unfold OAI.NumberTheory.Vojta.Projective
  have hr : IsProjective f ↔ ∃ (ι : Type) (_ : Finite ι) (g : Y ⟶ PSpace ι),
      IsClosedImmersion (Limits.prod.lift f g) :=
    ⟨fun h => h.embedding, fun h => ⟨h⟩⟩
  rw [hr]
  exact exists_congr fun ι => by rw [PSpace.eq_proj]

lemma positiveDimensional_iff (i : Y ⟶ X) :
    IsPositiveDimensionalSubvariety i ↔ IsIntegral Y ∧ IsClosedImmersion i ∧ Nontrivial Y := by
  unfold IsPositiveDimensionalSubvariety
  exact and_congr_right fun _ => and_congr_right fun _ => (OAI.NumberTheory.Vojta.nontrivial_iff_topologicalKrullDim_pos Y).symm

variable {k : Type} [Field k] [CharZero k]
variable {π : X ⟶ sp k} {D : Set X} {f : Y ⟶ X}

lemma resolution_iff (h : IsClosed D) :
    Resolution π D f ↔ Geometry.Resolves π D f := by
  constructor
  · rintro ⟨_, _, hp, hb, hd⟩
    have hproj := (projective_iff _).mp hp
    exact ⟨‹_›, hproj, hb,
      ((logMeaning (f ≫ π)).snc _).mpr ⟨‹_›, h.preimage f.continuous, hd⟩⟩
  · rintro ⟨hi, hp, hb, hd⟩
    obtain ⟨hs, _, hd⟩ := ((logMeaning (f ≫ π)).snc _).mp hd
    exact ⟨hi, hs, (projective_iff _).mpr hp, hb, hd⟩

lemma represents_logCanonical (hf : Geometry.Resolves π D f) :
    Represents (Geometry.logCanonical (f ≫ π) (f ⁻¹' D)) (logK π D f) := by
  have := hf.integral
  have := hf.projective
  have H := logMeaning (f ≫ π)
  obtain ⟨hs, _, _⟩ := (H.snc _).mp hf.snc
  have nc := H.subset _ hf.snc
  have r := represents_logCanonicalBundle (f ≫ π) (D := Geometry.boundaryIdeal (f ⁻¹' D)) ((H.nc _).mp nc).2
  rw [(H.divisor _ nc).1] at r
  exact r

lemma res_big_iff (hf : Geometry.Resolves π D f) :
    Big (f ≫ π) (logK π D f) ↔ Geometry.Big (Geometry.logCanonical (f ≫ π) (f ⁻¹' D)) := by
  have := hf.integral
  have := hf.projective
  exact (represents_logCanonical hf).big_iff _

lemma generalType_iff (π : X ⟶ sp k) (h : IsClosed D) :
    GeneralType π D ↔ Geometry.LogGeneral π D :=
  exists_congr fun _ => exists_congr fun _ => by
    rw [resolution_iff h]
    exact and_congr_right res_big_iff

lemma logGeneralTypePair_iff (π : X ⟶ sp k) (h : IsClosed D) :
    Pair π D ↔ Geometry.GeomLogGeneral π D :=
  generalType_iff _ (h.preimage (proj π).continuous)

lemma exceptionalUnion_eq (π : X ⟶ sp k) (h : IsClosed D) :
    exceptionalUnion π D = Geometry.badUnion π D := by
  refine congrArg (D ∪ ·) (Set.ext fun x => ?_)
  simp only [Set.mem_ofPred_eq, positiveDimensional_iff]
  constructor
  · rintro ⟨Y, i, ⟨a, b, c⟩, ne, ng, hx⟩
    exact ⟨Y, a, c, i, b, ne,
      (generalType_iff _ (h.preimage i.continuous)).not.mp ng, hx⟩
  · rintro ⟨Y, a, c, i, b, ne, ng, hx⟩
    exact ⟨Y, i, ⟨a, b, c⟩, ne,
      (generalType_iff _ (h.preimage i.continuous)).not.mpr ng, hx⟩

lemma exceptionalLocus_eq (π : X ⟶ sp k) (h : IsClosed D) :
    E π D = Geometry.exceptional π D :=
  congrArg ((proj π) '' ·) (exceptionalUnion_eq _ (h.preimage (proj π).continuous))

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Comparison_LocalOrder
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOsOfIsIntegral _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.Scheme.instIsNoetherianRingOsOfIsLocallyNoetherian _root_.AlgebraicGeometry.Scheme.instIsReducedOsOfIsReduced _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local orders in stalk coordinates

The generic-fibre identification for a model determines a scalar for every
choice of stalk coordinates. Its value at a frame compares the two orders,
and generates the model lattice over the completed valuation ring.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (heightCertificate cvHeights lineMeaning LineModel)
open Geometry.Bridge (sheaf)

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ sp k} {L : X.Line} {M : X.Modules}

lemma chart_coord (m : Model π M) (e : M ≅ sheaf L) (b : StalkCoordinates m.ext) :
    ∃ c : Chart m e, coord c.present = b := by
  obtain ⟨N, d, rfl⟩ := present_coords m.line b
  obtain ⟨p, hp⟩ := lineMeaning.pullback m.j N
  let A := Scheme.Modules.pullbackPushforwardAdjunction m.j
  let i := (Scheme.Modules.pullback m.j).mapIso d ≪≫ p
  let t := i.symm ≪≫ m.ident ≪≫ e
  obtain ⟨u, hu, ht⟩ := lineMeaning.to_unit _ _ t
  refine ⟨⟨N, d, u, hu, ?_⟩, rfl⟩
  intro U s x hx
  let s' : Γ(sheaf (m.j.lineMap N), m.j ⁻¹ᵁ U) :=
    (A.homEquiv _ _ p.hom).app U (d.hom.app U s)
  have hs : e.hom.app _ (restrictSection m s) = t.hom.app _ s' := by
    have h : m.ident.hom ≫ e.hom =
        (Scheme.Modules.pullback m.j).map d.hom ≫ p.hom ≫ t.hom := by
      rw [← Category.assoc]
      exact (i.hom_inv_id_assoc _).symm
    have h' := congrArg (A.homEquiv _ _) h
    rw [A.homEquiv_naturality_right, A.homEquiv_naturality_left, A.homEquiv_naturality_right] at h'
    exact congrArg (fun f => f.app U s) h'
  erw [raw_eval _ _ x hx, hs, eval_mul t u ht, Scheme.Hom.rawMap_apply, raw_eval d _ _ hx]
  exact congrArg (u.val x * ·) (hp U _ _ hx)

lemma chart (m : Model π M) (e : M ≅ sheaf L) : Nonempty (Chart m e) := by
  obtain ⟨b⟩ := (lineFacts _).coords _ m.line
  obtain ⟨c, _⟩ := chart_coord m e b
  exact ⟨c⟩

variable {m : Model π M} {e : M ≅ sheaf L}
variable {F : Type} [Field F]

lemma Chart.value (c : Chart m e)
    (x : X.pt F) {U : m.Y.Opens} (s : Γ(m.ext, U)) (hx : m.j x.support ∈ U) :
    OAI.NumberTheory.Vojta.value (coord e) (restrictSection m s) x.hom hx =
      x.eval c.unit * (m.j.pt x).eval (raw c.present s) := by
  refine (value_eq e (restrictSection m s) x hx).trans ?_
  rw [Scheme.pt.eval_pt, ← map_mul]
  exact x.eval_congr (c.restrict s _ hx)

variable [NumberField k]

lemma strict_model [IsIntegral X] (π : X ⟶ sp k) [IsProper π] (h : IsLine M) :
    ∃ m : Model π M, IsIntegral m.Y ∧ Flat m.base := by
  obtain ⟨L, ⟨e⟩⟩ := isLine_iff_exists_representation.mp h
  obtain ⟨m, hi, hf⟩ := heightCertificate.strict_model π L
  obtain ⟨p, _⟩ := lineMeaning.pullback m.j m.line
  obtain ⟨t, _⟩ := lineMeaning.from_unit _ _ _ m.regular
  exact ⟨⟨_, _, m.proper, _, m.pb, _, (represents_sheaf m.line).line, p ≪≫ t ≪≫ e.symm⟩, hi, hf⟩

variable [NumberField F]

lemma unit_iff (w : Primes F) (t : Ov w) :
    IsUnit t ↔ valV w (t : Kv w) = 1 := by
  have h : (valV w).Integers (Ov w) := Valuation.integer.integers _
  exact h.isUnit_iff_valuation_eq_one

/-- Base change of the model point to the completed DVR.
We use this to transfer the formula for order in a frame to the
completed setting. -/
private lemma completion (q : LineModel π L) (x : X.pt F) (w : Primes F) :
    let P := fun y : q.Y.pt (Ov w) =>
      y.map (Ov w).subtype = q.j.pt (x.map (algebraMap F (Kv w)))
    (∃! y, P y) ∧ ∀ y, P y → y.support = (q.extPt x w).support := by
  intro P
  let i := algebraMap F (Kv w)
  have val : ∀ b, valV w (i b) = w.valuation F b := w.valuedAdicCompletion_eq_valuation'
  let r := (i.comp (dvr w).subtype).codRestrict (Ov w)
    (fun a => (val _).trans_le a.property)
  have : IsLocalHom r := by
    have h : (w.valuation F).Integers (dvr w) := Valuation.integer.integers _
    constructor
    intro a ha
    exact (h.isUnit_iff_valuation_eq_one).mpr
      ((val _).symm.trans ((unit_iff w (r a)).mp ha))
  have hy : P ((q.extPt x w).map r) := by
    unfold P
    rw [Scheme.pt.pt_map, ← q.extPt_map, Scheme.pt.map_map, Scheme.pt.map_map]
    rfl
  have := Geometry.sep_of_sep q.base
  have eq (y) (e : P y) : y = (q.extPt x w).map r :=
    Geometry.pt_unique _ Subtype.val_injective (e.trans hy.symm)
  exact ⟨⟨_, hy, eq⟩, fun y h => by rw [eq y h, Scheme.pt.support_map]⟩

/-- Compute order using any frame at the reduction over the completed valuation ring. -/
private lemma value_frame (q : LineModel π L) (x : X.pt F) (w : Primes F)
    {y : q.Y.pt (Ov w)}
    (hy : y.map (Ov w).subtype = q.j.pt (x.map (algebraMap F (Kv w))))
    {u : q.Y.Rawˣ} (hu : q.line.RegAt y.support u.val)
    (a : F) (ha : a ≠ 0) :
    valV w (algebraMap F (Kv w) (a / (x.eval q.iso * (q.j.pt x).eval u))) =
      WithZero.exp (-q.ord x w a) := by
  rw [(completion q x w).2 y hy] at hu
  exact (w.valuedAdicCompletion_eq_valuation' _).trans
    (q.ord_any_frame x w ha hu (Pi.isUnit_iff.mp u.isUnit _))

variable [Algebra k F]

omit [NumberField k] in
/-- Adjust the parenthesization in the definition of Extends. -/
lemma extends_iff (x : Pt π F) (w : Primes F)
    (y : m.Y.pt (Ov w)) :
    Extends m x w y.hom ↔
      y.map (Ov w).subtype = m.j.pt ((schemePoint x).map (algebraMap F (Kv w))) := by
  unfold Extends
  rw [← Category.assoc]
  exact ⟨fun h => Scheme.pt.ext h, congrArg Scheme.pt.hom⟩

lemma Chart.extends_one (c : Chart m e) (x : Pt π F) (w : Primes F) :
    ∃! y, Extends m x w y := by
  obtain ⟨y, hy, h⟩ := (completion c.rep (schemePoint x) w).1
  exact ⟨y.hom, (extends_iff ..).mpr hy,
    fun z hz => congrArg Scheme.pt.hom (h ⟨z⟩ ((extends_iff ..).mp hz))⟩

open OAI.NumberTheory.Transcendence.LineBundle

/-- A frame specializing to the chosen basis; hence generization acts on
any regular section's coordinate by applying the ring map and multiplying
by the frame's value at the generization. -/
private lemma generic_value (L : X.Line)
    {R T : Type} [CommRing R] [CommRing T] [IsLocalRing R] [IsLocalRing T]
    (y : X.pt R) (i : R →+* T) :
    ∃ u : X.Rawˣ, L.RegAt y.support u.val ∧
      ∀ s : X.Raw, L.RegAt y.support s →
        (y.map i).eval u * i (y.eval s) = (y.map i).eval s := by
  obtain ⟨t, ht, e⟩ : ∃ t : X.Raw, L.RegAt y.support t ∧ t y.support = 1 :=
    L.sheets.exists_regAt (x := y.support) _
  have htu : IsUnit (t y.support) := e.symm ▸ isUnit_one
  let u : X.Rawˣ := unitize t
  have hu : L.RegAt y.support u.val := ht.unitize htu
  have e' : y.eval u = 1 := by rw [Scheme.pt.eval_def, unitize_apply htu, e, map_one]
  refine ⟨u, hu, fun s hs => ?_⟩
  let r := u⁻¹.val * s
  have eq : u.val * r = s := Units.mul_inv_cancel_left u s
  rw [← eq, map_mul, e', one_mul, ← y.eval_map_of_reg i r (hu.frame_iff'.mp hs), ← map_mul]

/-- Comparison scalar giving both lattice and order. -/
private lemma comparison (c : Chart m e) (x : Pt π F) (w : Primes F)
    (y : m.Y.pt (Ov w)) (hy : Extends m x w y.hom) :
    ∃ z : Kv w, z ≠ 0 ∧
      (∀ U (h : y.support ∈ U) (s : Γ(m.ext, U)), ∃ hx,
        z * (value (coord c.present) s y.hom h : Ov w) =
        algebraMap F (Kv w) (value (coord e) (restrictSection m s) x.val hx)) ∧
      ∀ a : F, a ≠ 0 → valV w (algebraMap F (Kv w) a / z) =
        WithZero.exp (-c.rep.ord (schemePoint x) w a) := by
  rw [extends_iff] at hy
  obtain ⟨u, hu, hu'⟩ := generic_value c.extension y (Ov w).subtype
  let ι := algebraMap F (Kv w)
  refine ⟨ι ((schemePoint x).eval c.unit * (m.j.pt (schemePoint x)).eval u),
    (((c.unit.isUnit.map _).mul (u.isUnit.map _)).map ι).ne_zero, ?_, ?_⟩
  · rw [Scheme.pt.pt_map] at hy
    intro U h s
    have hx := (y.specializes_support_map (Ov w).subtype).mem_open U.isOpen h
    rw [hy, Scheme.pt.support_map] at hx
    refine ⟨hx, ?_⟩
    change ι _ * _ = ι (value _ _ (schemePoint x).hom _)
    have hs := hu' _ (raw_regOn c.present s h)
    rw [hy, Scheme.pt.eval_map, Scheme.pt.eval_map] at hs
    rw [c.value (schemePoint x) s hx, value_eq c.present s y h, map_mul, map_mul, mul_assoc]
    exact congrArg (_ * ·) hs
  · intro a ha
    rw [← map_div₀]
    exact value_frame c.rep (schemePoint x) w hy hu a ha

lemma Chart.isOrder (c : Chart m e) (x : Pt π F) (a : F) (ha : a ≠ 0) (w : Primes F) :
    IsOrder m (coord e) x w a (c.rep.ord (schemePoint x) w a) := by
  intro y hy U h s hs
  obtain ⟨z, _, hsec, hval⟩ := comparison c x w ⟨y⟩ hy
  obtain ⟨hx, eq⟩ := hsec U h s
  have hu := (unit_iff w _).mp
    ((fibreFacts (coord c.present) y).unit s h (hs _ h))
  refine ⟨hx, ?_⟩
  rw [map_div₀, ← eq, map_div₀, map_mul, hu, mul_one, ← map_div₀, hval a ha]

lemma Chart.isOrder_iff (c : Chart m e) (x : Pt π F) (a : F) (ha : a ≠ 0)
    (w : Primes F) (n : ℤ) :
    IsOrder m (coord e) x w a n ↔ c.rep.ord (schemePoint x) w a = n := by
  have h := c.isOrder x a ha w
  refine ⟨fun hn => ?_, fun eq => eq ▸ h⟩
  obtain ⟨y, hy, _⟩ := c.extends_one x w
  obtain ⟨U, hU, s, hs⟩ := (lineFacts _).frame _ m.line (supp y)
  obtain ⟨_, v⟩ := h y hy U hU s hs
  obtain ⟨_, v'⟩ := hn y hy U hU s hs
  exact neg_inj.mp (WithZero.exp_inj.mp (v.symm.trans v'))

lemma Chart.ord_eq (c : Chart m e) (x : Pt π F) (a : F) (ha : a ≠ 0) (w : Primes F) :
    ord m (coord e) x w a = c.rep.ord (schemePoint x) w a :=
  ((c.isOrder_iff x a ha w _).mp (Classical.epsilon_spec ⟨_, c.isOrder x a ha w⟩)).symm

lemma Chart.formula_eq (c : Chart m e) (H : Hermitian π (coord e))
    (x : Pt π F) (a : F) (ha : a ≠ 0) :
    formula m (coord e) H x a = Geometry.cvHeight c.rep (metric e H) (schemePoint x) a := by
  simp_rw [formula, c.ord_eq x a ha]
  rfl

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_AlgebraicPoint_TruncatedBoundOfClosedPoints
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.PSpace.chartPoly_X _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Theorem A from the closed-point form -/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

section

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}} {π : X ⟶ Sp K} [IsProper π]

lemma AlgPoint.rank_le (x : AlgPoint π (AlgebraicClosure K)) {r : ℕ}
    (hr : Module.finrank K x.field ≤ r) :
    Module.finrank ℚ x.field ≤ r * Module.finrank ℚ K := by
  rw [← Module.finrank_mul_finrank ℚ K x.field, mul_comm]
  exact Nat.mul_le_mul_right _ hr

lemma IsWeilHeight.near [IsIntegral X] {L : X.Line}
    {h : AlgPoint π (AlgebraicClosure K) → ℝ} (hh : IsWeilHeight L h) :
    ∃ f : X → ℝ, IsWeil L f ∧ ∃ C : ℝ, ∀ x, |h x - f x.support| ≤ C := by
  obtain ⟨m, H, C, hC⟩ := hh
  obtain ⟨f, hf, hf'⟩ := (cvHeights π).exactHeight m H
  refine ⟨f, hf, C, fun x => ?_⟩
  rw [← x.support_desc, ← hf' _ _ one_ne_zero]
  exact hC x

end

namespace WeilProof

lemma Near.symm {ι : Type*} {f g : ι → ℝ} (h : Near f g) : Near g f :=
  let ⟨C, hc⟩ := h
  ⟨C, fun i => (abs_sub_comm ..).trans_le (hc i)⟩

lemma Near.trans {ι : Type*} {f g k : ι → ℝ} (h : Near f g) (h' : Near g k) : Near f k :=
  let ⟨C, hc⟩ := h
  let ⟨D, hd⟩ := h'
  ⟨C + D, fun i => (abs_sub_le _ _ _).trans (add_le_add (hc i) (hd i))⟩

variable {K : Type} [Field K] [NumberField K]
variable {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp K} [IsProper π]
variable {L : X.Line}
local notation "Funcs" p : arg => (AlgPoint p (AlgebraicClosure K) → ℝ)
variable {h : AlgPoint π (AlgebraicClosure K) → ℝ}

lemma exists_height (π : X ⟶ Sp K) [IsProper π] (L : X.Line) :
    ∃ h : Funcs π, IsWeilHeight L h := by
  obtain ⟨m⟩ := (cvHeights π).model L
  obtain ⟨H⟩ := (cvHeights π).metric L
  exact ⟨fun x => cvHeight m H x.desc 1, m, H, 0, by simp⟩

lemma lift {f : X → ℝ} (hf : IsWeil L f) :
    IsWeilHeight L h ↔ Near h (fun x => f x.support) := by
  have aux (m : LineModel π L) (H : HermitianMetric L) :
      Near (fun x : AlgPoint π (AlgebraicClosure K) => f x.support)
        (fun x => cvHeight m H x.desc 1) := by
    obtain ⟨C, hC⟩ := ((cvHeights π).iff m H f).mp hf
    exact ⟨C, fun x => by simpa only [x.support_desc] using hC x.desc⟩
  constructor
  · rintro ⟨m, H, hm⟩
    exact Near.trans hm (aux m H).symm
  · intro hn
    obtain ⟨m⟩ := (cvHeights π).model L
    obtain ⟨H⟩ := (cvHeights π).metric L
    exact ⟨m, H, hn.trans (aux m H)⟩

end WeilProof

open WeilProof

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Birational_IsomorphismLocus
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Vojta.Geometry

universe u
variable {X Y Z W : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma Birat.isDominant (h : Birat f) : IsDominant f := by
  obtain ⟨_, i, _, _, _, _⟩ := h
  exact .of_comp i f

lemma mem_isoLocus {y : Y} : y ∈ isoLocus f ↔ ∃ U : Y.Opens, IsIso (f ∣_ U) ∧ y ∈ U := by
  simp [isoLocus]

private lemma isIso_refine {W₁ W₂ : Scheme.{u}} {a : W₁ ⟶ Y} {b : W₂ ⟶ Y}
    {p : Z ⟶ W₁} {q : Z ⟶ X} (h : IsPullback q p f a)
    {p' : W ⟶ W₂} {q' : W ⟶ X} (h' : IsPullback q' p' f b)
    (hp : IsIso p') [IsOpenImmersion b] (hle : Set.range a ⊆ Set.range b) :
    IsIso p := by
  let t := IsOpenImmersion.lift b a hle
  have e : t ≫ b = a := IsOpenImmersion.lift_fac ..
  obtain ⟨s, hq, hp'⟩ := h'.exists_lift q (p ≫ t) (by rw [Category.assoc, e, h.w])
  have hpb : IsPullback s p p' t := .of_right (by rwa [hq, e]) hp' h'
  exact MorphismProperty.of_isPullback (P := .isomorphisms _) hpb hp

lemma isIso_of_range_subset_isoLocus {p : W ⟶ X} {f' : W ⟶ Z} {q : Z ⟶ Y}
    (h : IsPullback p f' f q) (hle : Set.range q ⊆ isoLocus f) : IsIso f' := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms _)
  intro z
  obtain ⟨U, e, hz⟩ := mem_isoLocus.mp (hle (Set.mem_range_self z))
  refine ⟨q ⁻¹ᵁ U, hz, isIso_refine ((isPullback_morphismRestrict ..).flip.paste_horiz h)
    (isPullback_morphismRestrict ..).flip e ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨_, x.2⟩, rfl⟩

lemma isIso_iff_range_subset_isoLocus {p : W ⟶ X} {f' : W ⟶ Z} {q : Z ⟶ Y}
    (h : IsPullback p f' f q) [IsOpenImmersion q] :
    IsIso f' ↔ Set.range q ⊆ isoLocus f := by
  refine ⟨fun hi _ hy ↦ mem_isoLocus.mpr ⟨q.opensRange,
      isIso_refine (isPullback_morphismRestrict ..).flip h hi ?_, hy⟩,
    isIso_of_range_subset_isoLocus h⟩
  rintro _ ⟨x, rfl⟩
  exact x.2

lemma isIso_restrict_iff {U : Y.Opens} :
    IsIso (f ∣_ U) ↔ U ≤ isoLocus f := by
  simpa using isIso_iff_range_subset_isoLocus (isPullback_morphismRestrict f U).flip

instance instIsIsoSchemeMorphismRestrictIsoLocus (f : X ⟶ Y) : IsIso (f ∣_ isoLocus f) :=
  isIso_restrict_iff.mpr le_rfl

section

variable [IsSeparated f] [AlgebraicGeometry.IsReduced X]

lemma isPullback_of_dominant_section {i : Z ⟶ X} {j : Z ⟶ Y}
    [IsDominant i] [IsOpenImmersion j] (h : i ≫ f = j) :
    IsPullback i (𝟙 Z) f j := by
  have h' : i ≫ f = 𝟙 Z ≫ j := h.trans (Category.id_comp _).symm
  obtain ⟨s, h₁, h₂⟩ := (IsPullback.of_hasPullback f j).exists_lift _ _ h'
  have : IsClosedImmersion (s ≫ pullback.snd f j) := by rw [h₂]; infer_instance
  have := IsClosedImmersion.of_comp s (pullback.snd f j)
  have : IsDominant (s ≫ pullback.fst f j) := by rw [h₁]; infer_instance
  have := IsDominant.of_comp_of_isOpenImmersion s (pullback.fst f j)
  have := isReduced_of_isOpenImmersion (pullback.fst f j)
  have := IsSchemeTheoreticallyDominant.of_isDominant s
  have : IsIso s := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr s.ker_eq_bot
  exact .of_iso_pullback ⟨h'⟩ (asIso s) h₁ h₂

lemma range_subset_isoLocus_of_dominant_section {i : Z ⟶ X} {j : Z ⟶ Y}
    [IsDominant i] [IsOpenImmersion j] (h : i ≫ f = j) :
    Set.range j ⊆ isoLocus f :=
  (isIso_iff_range_subset_isoLocus (isPullback_of_dominant_section h)).mp inferInstance

lemma Birat.dense_isoLocus (h : Birat f) : Dense (isoLocus f : Set Y) := by
  obtain ⟨_, i, _, _, _, _⟩ := h
  exact (i ≫ f).denseRange.mono (range_subset_isoLocus_of_dominant_section rfl)

end

lemma Birat.surjective [UniversallyClosed f] (h : Birat f) : Surjective f :=
  have := h.isDominant
  surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Birational_Existence
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of projective resolutions, with boundary

`exists_resolves` is used throughout (including A to handle nonprojective
proper varieties). Use the Chow lemma projective modification from
`Transcendence.Deep.PBC`, followed by two applications of
`Transcendence.Geo` resolution in characteristic zero: first to obtain
a smooth projective model, then again to resolve the inverse image of D
(using its open complement as input). Doing this in two steps gives SNC even for boundaries of
arbitrary codimension.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {k : Type} [Field k]

lemma integral_of_denseOpen [IsIntegral X] (U : X.Opens) (h : Dense (U : Set X)) :
    IsIntegral (U : Scheme) := by
  have : Nonempty (U : Scheme) := h.nonempty.to_subtype
  exact isIntegral_of_isOpenImmersion U.ι

lemma chow (π : X ⟶ Sp k) [IsIntegral X] [IsProper π] :
    ∃ (Y : Scheme) (p : Y ⟶ X), IsIntegral Y ∧ IsProjective (p ≫ π) ∧ Birat p := by
  obtain ⟨Y, p, U, j, -, hd, hpb, _, _, -, -, hp⟩ := BoxProjective.chow π
  have := integral_of_denseOpen U hd
  refine ⟨Y, p, isIntegral_of_schemeDominant j, hp.isProjective, _, j, ?_, inferInstance, ?_⟩
  · exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb.flip inferInstance
  · rw [hpb.w, Category.id_comp, isDominant_iff, DenseRange, U.range_ι]
    exact ⟨inferInstance, hd⟩

attribute [local instance] IsProjective.isProper

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Comparison_HeightCharacterization
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bridge on Weil heights: proof -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry

namespace WeilProof

variable {K : Type} [Field K] [NumberField K]
variable {X Y : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp K} [IsProper π]
variable {L M : X.Line}
local notation "Funcs" p : arg => (AlgPoint p (AlgebraicClosure K) → ℝ)
variable {h k : AlgPoint π (AlgebraicClosure K) → ℝ}

lemma iff_near (hh : IsWeilHeight L h) (k : Funcs π) :
    IsWeilHeight L k ↔ Near k h := by
  obtain ⟨_, hf, _⟩ := hh.near
  rw [lift hf] at hh ⊢
  exact ⟨fun hk => hk.trans hh.symm, fun hk => hk.trans hh⟩

lemma pull [IsIntegral Y] (f : Y ⟶ X) [IsProper (f ≫ π)] (hh : IsWeilHeight L h) :
    IsWeilHeight (f.lineMap L) (fun y => h (AlgPoint.image f y)) := by
  obtain ⟨_, hf, C, hc⟩ := hh.near
  exact (lift (heightSpec.pull hf f)).mpr ⟨C, fun y => hc (AlgPoint.image f y)⟩

lemma tensor (hh : IsWeilHeight L h) (hk : IsWeilHeight M k) :
    IsWeilHeight (L * M) (fun x => h x + k x) := by
  obtain ⟨_, hf, C, hc⟩ := hh.near
  obtain ⟨_, hg, D, hd⟩ := hk.near
  refine (lift (heightSpec.mul hf hg)).mpr ⟨C + D, fun x => ?_⟩
  dsimp only
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (hc x) (hd x))

lemma iso (hh : IsWeilHeight L h) (e : L.Isomorphic M) : IsWeilHeight M h := by
  obtain ⟨_, hf, hb⟩ := hh.near
  exact (lift (heightSpec.iso hf e)).mpr hb

lemma generated (π : X ⟶ Sp K) [IsProper π]
    {ι : Type} [Finite ι] (a : ι → X.Raw) (ha : M.Generates a) :
    IsWeilHeight M (proHeight a : Funcs π) := by
  obtain ⟨_, hf⟩ := heightSpec.exists_height π M
  obtain ⟨C, hc⟩ := hf.projective heightSpec.toCenterSpec π ha
  refine (lift hf).mpr (Near.symm ⟨C, fun x => ?_⟩)
  dsimp only [proHeight]
  rw [← x.support_desc, ← projectiveHeight_eq (Set.finite_range _)]
  exact hc x.desc

end WeilProof

open WeilProof

theorem weilTheorem : WeilTheorem := by
  intro K _ _ X _ π _
  refine { exists_height := exists_height π
           iff := iff_near
           pull := fun f _ _ _ => WeilProof.pull f
           tensor := _root_.OAI.NumberTheory.Vojta.Geometry.WeilProof.tensor
           iso := iso
           generated := generated π
           criterion := ?_
           presentation := ?_ }
  · intro L h Y _ f _ _ M N e ι κ _ _ a b ha hb
    obtain ⟨k, hk⟩ := exists_height π L
    have ht := _root_.OAI.NumberTheory.Vojta.Geometry.WeilProof.tensor (iso (WeilProof.pull f hk) e) (generated _ b hb)
    rw [div_mul_cancel] at ht
    have cmp : Near (fun y => k (AlgPoint.image f y))
        (fun y => proHeight a y - proHeight b y) := by
      obtain ⟨C, hc⟩ := (iff_near (generated _ a ha) _).mp ht
      refine ⟨C, fun y => ?_⟩
      dsimp only
      rw [sub_sub_eq_add_sub]
      exact hc y
    change _ ↔ Near (fun y => h (AlgPoint.image f y)) _
    rw [iff_near hk]
    constructor
    · rintro ⟨D, hd⟩
      exact Near.trans ⟨D, fun y => hd _⟩ cmp
    · intro hn
      obtain ⟨D, hd⟩ := hn.trans cmp.symm
      refine ⟨D, fun x => ?_⟩
      have := IsProper.of_comp f π
      obtain ⟨y, hy⟩ := f.ac_surjective x.val
      have comm : y.hom ≫ f ≫ π = Sp.map (algebraMap K _) := by
        rw [← Category.assoc, show y.hom ≫ f = x.val.hom from congrArg Scheme.pt.hom hy]
        exact x.prop
      rw [← show AlgPoint.image f ⟨y, comm⟩ = x from Subtype.ext hy]
      exact hd _
  · intro L
    obtain ⟨Y, f, _, _, hf⟩ := chow π
    have := IsProjective.isProper (f ≫ π)
    have := IsProper.of_comp f π
    obtain ⟨N, hN⟩ := IsProjective.exists_isAmple (f ≫ π)
    have := hN.compactSpace
    obtain ⟨n, g, g'⟩ := ((hN.eventually_globallyGenerated_mul
      (f.lineMap L)).and hN.eventually_globallyGenerated).exists
    refine ⟨Y, inferInstance, f, inferInstance, hf.surjective,
      _, _, ?_, g.exists_generates, g'.exists_generates⟩
    rw [mul_div_cancel_left]

end OAI.NumberTheory.Vojta.Geometry
end

section
-- module Solutions.OAIQ843VT.Vojta_Comparison_WeilHeight
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Weil heights in arbitrary stalk coordinates -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Comparison

open Geometry (cvHeights weilTheorem IsWeilHeight)

attribute [local instance] FieldOfDefinition.num

variable {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} [IsIntegral X]
variable {π : X ⟶ sp k} [IsProper π] {L : X.Line} {M : X.Modules}

/-- A fixed model, stalk coordinates and metric determine a Weil height up to bounded error. -/
lemma Represents.weil_iff_bounded_difference (h : Represents L M)
    (m : Model π M) (b : StalkCoordinates M) (H : Hermitian π b) (f : AlgPt π → ℝ) :
    IsWeilHeight L (f ∘ points.symm) ↔
      ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x, |f x - formula m b H P.desc 1| ≤ C := by
  let g : AlgPt π → ℝ := fun x => formula m b H (field x).desc 1
  have hg : IsWeilHeight L (g ∘ points.symm) := by
    obtain ⟨L', e, rfl⟩ := present_coords h.line b
    obtain ⟨c⟩ := chart m e
    have h' : Represents L' M := ⟨e⟩
    refine (weilTheorem π).iso ⟨c.rep, metric e H, 0, fun x => ?_⟩ (h'.isomorphic h)
    exact abs_nonpos_iff.mpr (sub_eq_zero.mpr (c.formula_eq H _ _ one_ne_zero))
  rw [(weilTheorem π).iff hg]
  refine exists_congr fun C => ⟨fun h x P => ?_, fun h x => h (points.symm x) _⟩
  rw [(fieldOfDefinition_subsingleton x).elim P (field x)]
  exact h (points x)

lemma exists_metric (π : X ⟶ sp k) [IsProper π] (h : IsLine M) (b : StalkCoordinates M) :
    Nonempty (Hermitian π b) := by
  obtain ⟨L, e, rfl⟩ := present_coords h b
  obtain ⟨H⟩ := (cvHeights π).metric L
  exact ⟨hermitian π e H⟩

lemma Represents.weil (h : Represents L M) {f : AlgPt π → ℝ} :
    Weil M f ↔ IsWeilHeight L (f ∘ points.symm) := by
  refine ⟨fun ⟨m, b, H, hf⟩ => (h.weil_iff_bounded_difference m b H f).mpr hf, fun hf => ?_⟩
  obtain ⟨m, _⟩ := strict_model π h.line
  obtain ⟨b⟩ := (lineFacts X).coords M h.line
  obtain ⟨H⟩ := exists_metric π h.line b
  exact ⟨m, b, H, (h.weil_iff_bounded_difference m b H f).mp hf⟩

end OAI.NumberTheory.Vojta.Comparison
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_AlgebraicPoint_OpenBoundOfClosedPoints
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.Scheme.instIsDominantHomFnPtFn _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Theorem B from the closed-point form -/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

theorem openBound_of_closedPoints (h : ClosedPointOpenHeightBound) : AlgebraicPoint.HeightBoundOnOpen := by
  intro K _ _ X π _ _ hdim D hcl hp hl H hamp M r hr c hc hc' f hf
  have := IsProjective.isProper π
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton π
  have : Nontrivial X := (nontrivial_iff_topologicalKrullDim_pos X).mpr hdim
  obtain ⟨g, hg, C₁, h₁⟩ := hf.near
  obtain ⟨C, hC⟩ := h π D hcl hp hl H hamp g hg M r hr c hc hc'
  refine ⟨C + c * C₁, fun x hx hd => ?_⟩
  have hx' := hC x.desc (by rwa [x.support_desc]) (x.rank_le hd)
  rw [x.support_desc] at hx'
  linarith only [hx', mul_le_mul_of_nonneg_left (abs_le.mp (h₁ x)).2 hc.le]

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Birational_BigPullback
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Big pullback along a birational morphism
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

lemma Birat.genericPoint_mem_isoLocus {X Y : Scheme} {f : Y ⟶ X}
    [IrreducibleSpace X] [AlgebraicGeometry.IsReduced Y] [IsSeparated f]
    (hf : Birat f) : genericPoint X ∈ isoLocus f := by
  obtain ⟨x, hx⟩ := hf.dense_isoLocus.nonempty
  exact (genericPoint_specializes x).mem_open (isoLocus f).isOpen hx

lemma Big.pull_birat {X Y : Scheme.{0}} {f : Y ⟶ X} {L : X.Line}
    [IrreducibleSpace X] [AlgebraicGeometry.IsReduced Y] [IsSeparated f]
    [CompactSpace X] [QuasiSeparatedSpace X]
    (h : Big L) (hf : Birat f) : Big (f.lineMap L) :=
  have := hf.isDominant
  h.pull_isAffineHom f hf.genericPoint_mem_isoLocus

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Scheme_GeometricIntegrality
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.Scheme.pt.complexPlots _root_.AlgebraicGeometry.Scheme.pt.complexTopology _root_.AlgebraicGeometry.Scheme.pt.t2Space _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {K : Type} [Field K]

lemma geom_integral_of_dominant (π : Y ⟶ Sp K) (f : X ⟶ Y) [QuasiCompact f]
    [IsDominant f] [AlgebraicGeometry.IsReduced Y] (h : GeometricallyIntegral (f ≫ π)) :
    GeometricallyIntegral π := by
  have : IsSchemeTheoreticallyDominant f := .of_isDominant _
  exact geomIntegral_of_schemeDominant f π h

lemma geom_integral_of_regular {F : Type} [Field F] [Algebra K F] [CharZero K]
    (h : ∀ x : F, IsAlgebraic K x → ∃ k, algebraMap K F k = x) :
    GeometricallyIntegral (Sp.map (algebraMap K F)) := by
  refine ⟨geometrically_iff_of_commRing.mpr ?_⟩
  intro E _ _ Y _ _ hp
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : IsDomain (F ⊗[K] E) := OAI.NumberTheory.Transcendence.Groups.tensor_domain_of_regular h
  let e := hp.isoPullback ≪≫ pullbackSpecIso K F E
  have : Nonempty Y := ⟨e.inv (Classical.arbitrary _)⟩
  exact isIntegral_of_isOpenImmersion e.hom

variable [IsIntegral X]

lemma geom_integral_of_function (π : X ⟶ Sp K) [CharZero K]
    (h : letI := π.spFn.toAlgebra
         ∀ x : X.Fn, IsAlgebraic K x → ∃ k, π.spFn k = x) :
    GeometricallyIntegral π := by
  apply geom_integral_of_dominant _ X.ptFn.hom
  rw [π.ptFn_comp_sp]
  let := π.spFn.toAlgebra
  exact geom_integral_of_regular h

lemma geom_integral_of_closed (π : X ⟶ Sp K) [CharZero K] [IsAlgClosed K] :
    GeometricallyIntegral π := by
  let := π.spFn.toAlgebra
  refine geom_integral_of_function π (fun x hx => ?_)
  have h := mem_algebraicClosure_iff.mpr hx
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K X.Fn)] at h
  exact IntermediateField.mem_bot.mp h

end OAI.NumberTheory.Vojta.Geometry
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_RestrictionInequalities
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.SFT.instIsIsoPost _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsLocalHomOsCarrierResidueFieldRingHomRes _root_.AlgebraicGeometry.Scheme.instIsPreimmersionHomCarrierResidueFieldPtRes _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence Function
open ModSh

variable {k : Type} [Field k] {X Y : Scheme.{0}}

section

variable (π : X ⟶ Sp k) {F G H : ModSh.{0, 0, 0} X.𝒪}

theorem h0_congr (u : F.Hom G) (hu : ∀ x, Bijective (u x)) :
    h0 π F = h0 π G := by
  have h : Bijective u.sections := by
    apply (G.hZero.bijective.of_comp_iff' u.sections).mp
    rw [show G.hZero ∘ u.sections = u.H 0 ∘ F.hZero from (funext u.H_hZero).symm]
    exact (u.bijective_H hu 0).comp F.hZero.bijective
  exact congrArg Int.ofNat (LinearEquiv.ofBijective (map π u) h).finrank_eq

variable [IsProjective π]

theorem h0_prod (hf : F.FP) (hg : G.FP) :
    h0 π (F.prod G) = h0 π F + h0 π G := by
  have := finite_S π hf
  have := finite_S π hg
  let e : S π (F.prod G) ≃ₗ[k] S π F × S π G :=
    { F.prodSections G with
      map_smul' := fun c s => (F.prodSections G).map_smul (π.spSections c) s }
  rw [h0, h0, h0, e.finrank_eq, Module.finrank_prod, Nat.cast_add]

end

variable (π : X ⟶ Sp k) {L B : X.Line}

section

variable [IsIntegral X] {s : X.Raw}

theorem gen_unit_of_ne (hs : L.Reg s) (h : s ≠ 0) :
    IsUnit (s (genericPoint X)) := by
  change IsUnit (X.atGen s)
  exact isUnit_iff_ne_zero.mpr ((reg_ne_zero_iff hs (genericPoint X)).mp h)

theorem eff_iff_hd [IsProjective π] : Eff L ↔ 0 < hd π L := by
  have := finite_S π L.fp
  rw [hd, h0, Int.natCast_pos, Module.finrank_pos_iff]
  change Eff L ↔ Nontrivial L.toMod.Sections
  constructor
  · rintro ⟨s, hs, x, hx⟩
    exact ⟨L.sectionOfReg _ hs, 0, fun e => hx.ne_zero (congrArg (fun a => a.app x ()) e)⟩
  · intro h
    obtain ⟨s, hne⟩ := exists_ne (0 : L.toMod.Sections)
    have hs := L.reg_sections s
    exact ⟨_, hs, _, gen_unit_of_ne hs (fun e => hne (by ext x; exact congrFun e x))⟩

end

section Restrict

variable (j : Y ⟶ X) (L : X.Line)

variable [IsClosedImmersion j]

open IsClosedImmersion

theorem resMap_bij [IsOpenImmersion j] {x : X} (hx : x ∈ Set.range j) :
    Bijective (resMap j L x) := by
  obtain ⟨y, rfl⟩ := hx
  apply ((counit_bij j L y).of_comp_iff' _).mp
  rw [show counit j L y ∘ resMap j L (j y) = j.mapOs y from funext (counit_resMap j L y)]
  exact ConcreteCategory.bijective_of_isIso (j.stalkMap y)

end Restrict

theorem hd_split [IsProjective π] {Z : Scheme.{0}}
    (j : Y ⟶ X) [IsClosedImmersion j] [IsOpenImmersion j]
    (i : Z ⟶ X) [IsClosedImmersion i] [IsOpenImmersion i]
    (hc : Set.range i = (Set.range j)ᶜ) (L : X.Line) :
    hd π L = hd (j ≫ π) (j.lineMap L) + hd (i ≫ π) (i.lineMap L) := by
  have := IsProjective.isProper π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  rw [hd, hd, hd, ← h0_push π, ← h0_push π, ← h0_prod π (resMod_fp j L) (resMod_fp i L)]
  apply h0_congr π ((resMap j L).prod (resMap i L))
  intro x
  by_cases hx : x ∈ Set.range j
  · have h := resMap_bij j L hx
    have := resMod_subsingleton i L (x := x) (by rw [hc]; exact not_not_intro hx)
    refine ⟨fun _ _ e => h.1 (congrArg Prod.fst e), fun b => ?_⟩
    obtain ⟨a, ha⟩ := h.2 b.1
    exact ⟨a, Prod.ext ha (Subsingleton.elim ..)⟩
  · have h := resMap_bij i L (x := x) (by rw [hc]; exact hx)
    have := resMod_subsingleton j L hx
    refine ⟨fun _ _ e => h.1 (congrArg Prod.snd e), fun b => ?_⟩
    obtain ⟨a, ha⟩ := h.2 b.2
    exact ⟨a, Prod.ext (Subsingleton.elim ..) ha⟩

variable {j : Y ⟶ X} {s : X.Raw}

theorem hd_le_mul [IsIntegral X] [IsProjective π] (h : Eff B) (L : X.Line) :
    hd π L ≤ hd π (L * B) := by
  obtain ⟨s, hs, x, hx⟩ := h
  obtain ⟨_, _, _, hc⟩ := exists_cut_of_ne hs (fun e => hx.ne_zero (congrFun e x))
  simpa only [mul_div_cancel_right, sub_nonneg] using (hc.restriction π (L * B)).1

end OAI.NumberTheory.Vojta.Geometry.Numerical
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_HyperplaneSections
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.SFT.instMonoClosedImm _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGASh.ConstMap.instSubsingletonInt _root_.OAI.NumberTheory.Transcendence.CDGASh.pieceSheets_additive _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.DiffSh.instAdditiveCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.DiffSh.instHasMulCarrierStalkCDGASheets _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometry for estimates on sections

* Clopen induction.
* Pure dimension bookkeeping.
* Positive-dimensional smooth connected projective varieties
  over an infinite field admit smooth, nonempty hyperplane sections.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence TopologicalSpace

variable {k : Type} [Field k] {X Y : Scheme.{0}}

/-- Induction on nonempty schemes, splitting clopens. -/
theorem clopen_induction [Nonempty X] [NoetherianSpace X]
    (P : Scheme.{0} → Prop)
    (base : ∀ (T : Scheme.{0}) [ConnectedSpace T], P T)
    (split : ∀ {T Y Z : Scheme.{0}} [Nonempty T] [Nonempty Y] [Nonempty Z]
      (j : Y ⟶ T) [IsClosedImmersion j] [IsOpenImmersion j]
      (i : Z ⟶ T) [IsClosedImmersion i] [IsOpenImmersion i],
      Set.range i = (Set.range j)ᶜ → P Y → P Z → P T) :
    P X := by
  suffices h : ∀ C : Closeds X, ∀ (T : Scheme.{0}) [Nonempty T]
      (f : T ⟶ X) [IsClosedImmersion f], Set.range f = C → P T from
    h ⟨_, (IsClosedImmersion.isClosedEmbedding (𝟙 X)).isClosed_range⟩ X (𝟙 X) rfl
  intro C
  induction C using (wellFounded_lt (α := Closeds X)).induction with
  | h C ih =>
    intro T _ f _ hf
    by_cases ht : PreconnectedSpace T
    · have : ConnectedSpace T := ⟨inferInstance⟩
      exact base T
    rw [preconnectedSpace_iff_clopen] at ht
    push Not at ht
    obtain ⟨u, hu, hne, hne'⟩ := ht
    let U : T.Opens := ⟨u, hu.isOpen⟩
    let V : T.Opens := ⟨uᶜ, hu.compl.isOpen⟩
    have : IsClosedImmersion U.ι :=
      ⟨⟨U.ι.isOpenEmbedding.isEmbedding, U.range_ι.symm ▸ hu.isClosed⟩⟩
    have : IsClosedImmersion V.ι :=
      ⟨⟨V.ι.isOpenEmbedding.isEmbedding, V.range_ι.symm ▸ hu.compl.isClosed⟩⟩
    have : Nonempty (U : Scheme) :=
      Set.nonempty_coe_sort.mpr hne
    have : Nonempty (V : Scheme) :=
      Set.nonempty_coe_sort.mpr (Set.nonempty_compl.mpr hne')
    have step {Y : Scheme.{0}} [Nonempty Y] (j : Y ⟶ T) [IsClosedImmersion j]
        (hj : Set.range j ≠ Set.univ) : P Y := by
      refine ih ⟨_, (j ≫ f).isClosedEmbedding.isClosed_range⟩ ?_ Y (j ≫ f) rfl
      rw [lt_iff_le_not_ge]
      change Set.range (j ≫ f) ⊂ (C : Set X)
      rw [← hf]
      constructor
      · rintro _ ⟨y, rfl⟩
        exact ⟨j y, rfl⟩
      · intro h
        refine hj (Set.eq_univ_of_forall fun t => ?_)
        obtain ⟨y, hy⟩ := h (Set.mem_range_self t)
        exact ⟨y, f.isClosedEmbedding.injective hy⟩
    exact split U.ι V.ι (by rw [U.range_ι, V.range_ι]; rfl)
      (step U.ι (by rw [U.range_ι]; exact hne'))
      (step V.ι (by rw [V.range_ι]; exact mt Set.compl_univ_iff.mp hne.ne_empty))

variable {π : X ⟶ Sp k} {d : ℕ}

theorem exists_pure [ConnectedSpace X] (π : X ⟶ Sp k) [Smooth π] :
    ∃ d, Pure π d :=
  ⟨π.rdim (Classical.ofNonempty : X), fun x =>
    Nat.cast_injective ((π.rdim_eq_dim x).trans (π.rdim_eq_dim _).symm)⟩

theorem Pure.dim [Nonempty X] [Smooth π] (hp : Pure π d) :
    topologicalKrullDim X = d := by
  rw [π.dim_eq_iSup_rdim]
  unfold Pure at hp
  simp only [hp, iSup_const]

theorem Pure.pull [Smooth π] (hp : Pure π d) (j : Y ⟶ X) [IsOpenImmersion j] :
    Pure (j ≫ π) d := by
  intro y
  rw [Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, hp (j y), zero_add]

theorem nontrivial_of_dim (h : 0 < topologicalKrullDim X) : Nontrivial X :=
  (subsingleton_or_nontrivial X).resolve_left fun _ =>
    h.not_ge (topologicalKrullDim_zero_of_discreteTopology _)

variable [IsProjective π] {A : X.Line}

variable [IsIntegral X]

/-- No section of a very ample bundle on a positive-dimensional integral
projective variety can be everywhere nonvanishing. -/
theorem exists_zero [Nontrivial X] (ha : A.IsVeryAmple π)
    {s : X.Raw} (hs : A.Reg s) : ∃ x, ¬ IsUnit (s x) := by
  have := IsProjective.isProper π
  by_contra! h
  obtain ⟨u, rfl⟩ := (Pi.isUnit_iff.mpr h : IsUnit s)
  have e : LineBundle.Isomorphic 1 A := ⟨u, (mul_one _).trans hs.eq_principalLine.symm⟩
  exact not_big_one π (e.big_iff.mpr (ample_of_very ha).big)

/-- Existence of smooth hypersurface from Bertini. -/
theorem hyperplane [Infinite k] [Smooth π] (ha : A.IsVeryAmple π)
    (hp : Pure π (d+1)) :
    ∃ (Z : Scheme.{0}) (_ : Nonempty Z) (j : Z ⟶ X) (_ : IsClosedImmersion j)
      (_ : IsProjective (j ≫ π)) (_ : Smooth (j ≫ π)) (_ : Pure (j ≫ π) d)
      (s : X.Raw), Cut j A s := by
  have := IsProjective.isProper π
  have h : π.SNC (fun (_ : Empty) => ⊤) := Scheme.Hom.snc_empty.mpr inferInstance
  obtain ⟨ι, _, t, ht, _⟩ := LineBundle.isVeryAmple_iff.mp ha
  let := Fintype.ofFinite ι
  obtain ⟨c, I, hI, hb⟩ := (h.bertini A.reg_zero ht.reg (ht.hasCoords.jetSeparatesAt π)).exists
  let s : X.Raw := ∑ i, π.spCoord (c i) * t i
  have hs : Cuts I A s := ⟨π.reg_sum_spCoord ht.reg c, by simpa only [zero_add] using hI⟩
  have hc : Cut I.subschemeι A s :=
    ⟨by rwa [I.ker_subschemeι], fun x =>
      isRegular_iff_mem_nonZeroDivisors.mpr (hs.regular (hb.isCartier none) x)⟩
  have := IsProjective.of_isClosedImmersion I.subschemeι
  refine ⟨_, ?_, I.subschemeι, inferInstance, inferInstance,
    (hb.stratum_one none I.ker_subschemeι).smooth, ?_, s, hc⟩
  · have : Nontrivial X := nontrivial_of_dim (by rw [hp.dim]; exact_mod_cast Nat.succ_pos d)
    obtain ⟨x, hx⟩ := exists_zero ha hs.reg
    obtain ⟨z, -⟩ := not_not.mp (mt (hc.unit_iff x).mpr hx)
    exact ⟨z⟩
  · intro z
    have hrd := (hb.sncAt (I.subschemeι z)).rdim_stratum_range
      (e := fun _ : Unit => none) (fun _ _ _ => rfl) (by rw [iSup_const]; exact I.ker_subschemeι)
    rw [hp _, Nat.card_unique] at hrd
    exact (Nat.succ.inj hrd).symm

end OAI.NumberTheory.Vojta.Geometry.Numerical
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_CurveDegree
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Degree on integral curves

* Serre vanishing yields eventual equality for restriction.
* Degree (zeros of section) in terms of dimension-differences.
* Well-definedness and additivity of degree.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence Filter

variable {k : Type} [Field k] {X Y : Scheme.{0}}
variable {A B L : X.Line}

variable {π : X ⟶ Sp k} [IsProjective π]

section

variable [IsAlgClosed k] (π)
include π

theorem numClass_pow (L : X.Line) (n : ℕ) : numClass (L ^ n) = n • numClass L :=
  map_nsmul (numHom π) n (Additive.ofMul L)

theorem numClass_zpow (L : X.Line) (n : ℤ) : numClass (L ^ n) = n • numClass L :=
  map_zsmul (numHom π) n (Additive.ofMul L)

theorem numClass_div (L B : X.Line) : numClass (L / B) = numClass L - numClass B :=
  map_sub (numHom π) (Additive.ofMul L) (Additive.ofMul B)

end

/-- Restrict numerical proportionality along closed immersion. -/
theorem numClass_restrict (j : Y ⟶ X) [IsClosedImmersion j]
    {n : ℤ} (h : numClass L = n • numClass A) :
    numClass (j.lineMap L) = n • numClass (j.lineMap A) := by
  refine Subtype.ext (funext fun t => ?_)
  have := t.closed
  let t' : Test X := ⟨_, t.integral, t.dim, t.i ≫ j, inferInstance⟩
  have h' := congrArg (fun z : NOne X => z.val t') h
  change (degree ((t.i ≫ j).lineMap L) : ℝ) =
    n • (degree ((t.i ≫ j).lineMap A) : ℝ) at h'
  rw [Scheme.Hom.comp_lineMap] at h'
  exact h'

theorem degree_eq_mul [IsIntegral X] (hdim : topologicalKrullDim X = 1)
    {n : ℤ} (h : numClass L = n • numClass A) :
    degree L = n * degree A := by
  let t : Test X := ⟨X, inferInstance, hdim, 𝟙 X, inferInstance⟩
  have h' := congrArg (fun z : NOne X => z.val t) h
  change (degree (Scheme.Hom.lineMap (𝟙 X) L) : ℝ) =
    n • (degree (Scheme.Hom.lineMap (𝟙 X) A) : ℝ) at h'
  rw [Scheme.Hom.id_lineMap, MonoidHom.id_apply, MonoidHom.id_apply,
    zsmul_eq_mul, ← Int.cast_mul] at h'
  exact Int.cast_injective h'

end OAI.NumberTheory.Vojta.Geometry.Numerical
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_SmoothDifferentials
attribute [-instance] _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instAlgebraOsFn _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.Scheme.instIsFractionRingOsFn _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSky _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearTower _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instScalarFOppositeObjPre _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.scalarTot _root_.OAI.NumberTheory.Transcendence.CxSh.instIsLinearCosimp _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.scalarGod _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact sequence of smooth differentials; canonical comparison formulas -/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

open Module

private lemma exact_of_basis {R M N P ι κ : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    {u : M →ₗ[R] N} {v : N →ₗ[R] P}
    (a : Basis ι R M) (b : Basis κ R P) (c : Basis (ι ⊕ κ) R N)
    (hu : ∀ i, u (a i) = c (.inl i))
    (hz : ∀ i, v (c (.inl i)) = 0)
    (hv : ∀ j, v (c (.inr j)) = b j) :
    Function.Injective u ∧ Function.Exact u v ∧ Function.Surjective v := by
  let e := c.equiv (a.prod b) (Equiv.refl _)
  have h₁ : e.toLinearMap.comp u = LinearMap.inl R M P := a.ext fun i => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hu, Basis.equiv_apply, Basis.prod_apply]
    rfl
  have h₂ : v = (LinearMap.snd R M P).comp e.toLinearMap := c.ext fun i => by
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Basis.equiv_apply, Basis.prod_apply]
    cases i with
    | inl i => exact hz _
    | inr j => exact hv _
  have hx (x : M) : e (u x) = (x, 0) := DFunLike.congr_fun h₁ x
  have hy (y : N) : v y = (e y).2 := DFunLike.congr_fun h₂ y
  refine ⟨fun x x' h => congrArg Prod.fst ((hx x).symm.trans
    ((congrArg e h).trans (hx x'))), fun y => ?_, fun z => ?_⟩
  · rw [hy]
    exact ⟨fun h => ⟨(e y).1, e.injective ((hx _).trans <| Prod.ext rfl h.symm)⟩, by
      rintro ⟨x, rfl⟩; rw [hx]⟩
  · exact ⟨e.symm (0, z), by rw [hy, e.apply_symm_apply]⟩

variable {X Y S T : Scheme.{0}}

namespace cotangent

variable (f : X ⟶ S) (g : S ⟶ T)

lemma towerRight_dx (x : X) (a : X.Os x) :
    towerRight f g x (dx (f ≫ g) x a) = dx f x a :=
  (mapSquare_dx (Category.id_comp (f ≫ g)) x a).trans
    (congrArg (dx f x) (DFunLike.congr_fun (Scheme.Hom.id_mapOs x) a))

lemma tower_exact [Smooth f] [Smooth g] (x : X) :
    Function.Injective (towerLeft f g x) ∧
    Function.Exact (towerLeft f g x) (towerRight f g x) ∧
    Function.Surjective (towerRight f g x) := by
  obtain ⟨z, h⟩ := (f.smoothAt x).exists_chart
  obtain ⟨t, k⟩ := (g.smoothAt (f x)).exists_chart
  have bc : IsBC (f.mapOs x) ((f.map𝒪.unitMod (cotangent g)).stalkOs x) :=
    f.map𝒪.isBC_unitMod _ _
  refine exact_of_basis (R := X.Os x) (bc.basis (basis k)) (basis h)
    (basis (h.comp k)) (fun i => ?_) (fun i => ?_) (fun j => ?_)
  · rw [bc.basis_apply, basis_apply, basis_apply]
    exact ((f.map𝒪.isBC_unitMod (cotangent g)).lift_apply
      (mapOver (p := f) (f := g) rfl) x _).trans (mapOver_dx rfl _ _)
  · rw [basis_apply, towerRight_dx]
    exact dx_rel f x (t i)
  · rw [basis_apply, basis_apply, towerRight_dx]
    rfl

end cotangent

open cotangent

variable {f : X ⟶ S} [Smooth f]

lemma canonical_baseChange {p : Y ⟶ X} {q : T ⟶ S}
    {g : Y ⟶ T} (sq : IsPullback p g f q) (hf : ConstRdim f) :
    (canonical g).Isomorphic (p.lineMap (canonical f)) :=
  have ⟨_, e⟩ := hf
  (isBC_mapSquare sq).detLine (vb e)

lemma canonical_precomp (p : Y ⟶ X) [Etale p] (hf : ConstRdim f) :
    (canonical (p ≫ f)).Isomorphic (p.lineMap (canonical f)) :=
  have ⟨_, e⟩ := hf
  (isBC_mapOver rfl).detLine (vb e)

lemma canonical_comp {g : S ⟶ T} [Smooth g] (hf : ConstRdim f) (hg : ConstRdim g) :
    (canonical (f ≫ g)).Isomorphic (canonical f * f.lineMap (canonical g)) := by
  obtain ⟨m, e⟩ := hf
  obtain ⟨n, d⟩ := hg
  have t := tower_exact f g
  have e' (x : X) : (f ≫ g).rdim x = n + m := by rw [f.rdim_comp, e, d, add_comm]
  rw [mul_comm]
  exact (ModSh.detLine_exact _ _ (fun x => (t x).1) (fun x => (t x).2.1) (fun x => (t x).2.2)
    ((vb d).pull f) (vb e') (vb e) rfl).trans (((vb d).detLine_pull f).mul (.refl _))

lemma canonical_etale (f : X ⟶ S) [Etale f] : (canonical f).Isomorphic 1 :=
  ModSh.detLine_zero_rank (vb f.rdim_of_etale)

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Logarithmic_Discrepancy
attribute [-instance] _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.AbSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarFlatCxOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSingleOfScalar _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarSky _root_.OAI.NumberTheory.Transcendence.AbSh.instScalarStep _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Semi.instIsLinearTower _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instCoeFunForallSubcomplexStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instPartialOrder _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.instStablePull _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarCx _root_.OAI.NumberTheory.Transcendence.CxSh.Subcomplex.scalarQuot _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.Hom.instZero _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearSec _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instIsLinearStalk _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.instScalarFOppositeObjPre _root_.OAI.NumberTheory.Transcendence.CxSh.Tower.scalarTot _root_.OAI.NumberTheory.Transcendence.CxSh.instIsLinearCosimp _root_.OAI.NumberTheory.Transcendence.CxSh.instModuleCarrierGodDataOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.instScalarStageOfScalar _root_.OAI.NumberTheory.Transcendence.CxSh.scalarGod _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.Geom.instScalarPushCx _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteNegIndex _root_.OAI.NumberTheory.Transcendence.QC.Exp.instFiniteStdIndex _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instEssSurjModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFaithfulModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instFullModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsEquivalenceModShSheafOfModulesObjModFunctor _root_.OAI.NumberTheory.Transcendence.RingSh.Realization.instIsIsoSheafOfModulesObjAsRingSheafTensorCompare _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdd _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Site.GIter.instAdditiveSheets _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instNeg _root_.OAI.NumberTheory.Transcendence.Site.GIter.instSub _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZSMul _root_.OAI.NumberTheory.Transcendence.Site.GIter.instZero _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Site.instEssSurjAbShSheafObjAddCommGrpCatAbFunctor _root_.OAI.NumberTheory.Transcendence.Site.instIsCofilteredElementsObjFiberUp _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallyInjectiveObjAddCommGrpCatAddMonoidHomCarrierTopologyUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Site.instIsLocallySurjectiveObjTopologyAddCommGrpCatAddMonoidHomCarrierUnitAssocAb _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.Arc.HeightFiltration.Test.instFintypeMons _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
attribute [-simp] _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.PSpace.chartPoly_X _root_.AlgebraicGeometry.PSpace.generates_pull_X_hom _root_.AlgebraicGeometry.PSpace.poly_C _root_.AlgebraicGeometry.PSpace.poly_X _root_.AlgebraicGeometry.PSpace.prod_lift_rawMap_relX _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_neg _root_.AlgebraicGeometry.Scheme.Hom.Tangent.raw_sum _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_C _root_.AlgebraicGeometry.Scheme.Hom.polyRaw_X _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Sp.pt_conj _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.pull_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.Generates.scale_hom _root_.OAI.NumberTheory.Transcendence.LineBundle.powMap_apply _root_.OAI.NumberTheory.Transcendence.LineBundle.sectionOfReg_apply _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison section of log canonical lines

For a map p between smooth schemes of equal constant dimension over a
field, with normal crossings boundary D on target and E on source, such
that E contains the inverse image of D, we obtain a section s of

  logCanonical(E) / p* logCanonical(D),

uniquely specified by p*σD · s = σE · J(p), where σ denotes boundary section
and J(p) denotes Jacobian. Indeed p*σD is regular (nonzerodivisor) since E is
a divisor. For divisibility it suffices to see p*σD divides σE · vol(p*z)
for any tuple z from target; check this étale locally, reducing to the SNC
case done in Volume. In the case of exact inverse image, σE divides p*σD,
so s is invertible wherever p is étale.
-/

section
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y : Scheme.{0}} {p : Y ⟶ X} {D : Set X} {E : Set Y}

lemma dvd_of_mapOs_dvd (p : Y ⟶ X) [Flat p] (y : Y) {a b : X.Os (p y)}
    (h : p.mapOs y a ∣ p.mapOs y b) : a ∣ b := by
  let := (p.mapOs y).toAlgebra
  have : Module.FaithfullyFlat (X.Os (p y)) (Y.Os y) := p.faithfullyFlat_mapOs y
  rw [← Ideal.mem_span_singleton,
    ← (Ideal.span {a}).comap_map_eq_self_of_faithfullyFlat (B := Y.Os y),
    Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  exact h

lemma boundarySection_comap (p : Y ⟶ X) [Smooth p] (hc : (boundaryIdeal D).IsCartier)
    (y : Y) :
    Associated (p.rawMap (boundarySection D) y) (boundarySection (p ⁻¹' D) y) := by
  have h := (cuts_boundary hc).comap p
  rw [← boundaryIdeal_comap] at h
  have hc' := isCartier_boundaryIdeal_comap p hc
  obtain ⟨u, _, e⟩ := h.exists_iso (cuts_boundary hc') hc'
  rw [← e, Pi.mul_apply]
  exact associated_mul_unit_right _ _ (Pi.isUnit_iff.mp u.isUnit y)

variable {K : Type} [Field K] {f : X ⟶ Sp K} {g : Y ⟶ Sp K} {n : ℕ}

namespace NCN

open CategoryTheory.Limits

lemma exists_split (h : NCN f D n) (k : NCN g E n) (p : Y ⟶ X) (y : Y) :
    ∃ (X' Y' : Scheme.{0}) (i : X' ⟶ X) (j : Y' ⟶ Y) (q : Y' ⟶ X'),
      Etale i ∧ Etale j ∧ j ≫ p = q ≫ i ∧ y ∈ Set.range j ∧
      SNCN (i ≫ f) (i ⁻¹' D) n ∧ SNCN (j ≫ g) (j ⁻¹' E) n := by
  obtain ⟨Y₁, b, _, ⟨y₁, rfl⟩, hy⟩ := k.nc y
  obtain ⟨X', i, _, ⟨x', e⟩, hx⟩ := h.nc ((b ≫ p) y₁)
  obtain ⟨y', _, rfl⟩ := Scheme.Pullback.exists_preimage_pullback x' y₁ e
  refine ⟨X', _, i, pullback.snd i (b ≫ p) ≫ b, pullback.fst i (b ≫ p), inferInstance,
    inferInstance, by rw [Category.assoc, pullback.condition], ⟨y', rfl⟩,
    ⟨hx, h.dim.precomp _⟩, ?_, k.dim.precomp _⟩
  rw [Category.assoc]
  exact hy.precomp (pullback.snd i (b ≫ p))

lemma volume_dvd (h : NCN f D n) (k : NCN g E n) (w : p ≫ f = g)
    (s : Set.MapsTo p Eᶜ Dᶜ) (y : Y) (z : Fin n → X.Raw) :
    p.rawMap (boundarySection D) y ∣ boundarySection E y *
      k.dim.volume y (fun a => p.rawMap (z a) y) := by
  obtain ⟨X', Y', i, j, q, _, _, e, ⟨u, rfl⟩, h', k'⟩ := h.exists_split k p y
  have w' : q ≫ i ≫ f = j ≫ g := by rw [← Category.assoc, ← e, Category.assoc, w]
  have s' : Set.MapsTo q (j ⁻¹' E)ᶜ (i ⁻¹' D)ᶜ := by
    intro v hv
    change (q ≫ i) v ∈ Dᶜ
    rw [← e]
    exact s (x := j v) hv
  have comm (t : X.Raw) : j.mapOs u (p.rawMap t (j u)) =
      q.mapOs u (i.rawMap t (q u)) := by
    have eq : (j ≫ p).rawMap t u = (q ≫ i).rawMap t u := by rw [e]
    rw [Scheme.Hom.comp_rawMap, Scheme.Hom.comp_rawMap] at eq
    exact eq
  apply dvd_of_mapOs_dvd j u
  rw [comm, map_mul]
  refine dvd_trans ((boundarySection_comap i h.nc.isCartier _).map _).dvd ?_
  refine dvd_trans (h'.boundary_dvd k' w' s' _ (fun a => i.rawMap (z a) (q u)))
    (mul_dvd_mul (boundarySection_comap j k.nc.isCartier u).symm.dvd ?_)
  refine dvd_trans ?_ (k.dim.volume_etale k'.dim rfl (j.etaleAt u) _).symm.dvd
  exact dvd_of_eq (congrArg (k'.dim.volume u) (funext fun a => (comm (z a)).symm))

variable (h : NCN f D n) (k : NCN g E n)

lemma jacobian_dvd (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ) (y : Y) :
    p.rawMap (boundarySection D) y ∣ boundarySection E y * h.dim.jacobian k.dim w y := by
  obtain ⟨z, c⟩ := h.dim.exists_chart (p y)
  choose t _ e using fun a => X.exists_regAt (z a)
  obtain rfl : z = fun a => t a (p y) := (funext e).symm
  refine dvd_trans ?_ (associated_mul_unit_right _ _
    ((h.dim.volume_chart c).map (p.mapOs y))).symm.dvd
  rw [mul_assoc, ← h.dim.volume_pull k.dim w]
  exact h.volume_dvd k w s y t

open scoped nonZeroDivisors

include h k in
lemma regular_pull (s : Set.MapsTo p Eᶜ Dᶜ) (y : Y) :
    p.rawMap (boundarySection D) y ∈ (Y.Os y)⁰ := by
  have := k.dim.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian g
  have hc := (cuts_boundary h.nc.isCartier).comap p
  refine hc.regular (k.nc.isCartier.of_support_le ?_ (fun _ => ⟨_, hc.stalk _⟩)) y
  intro u hu
  rw [mem_support_comap, mem_support_boundaryIdeal h.nc.isClosed] at hu
  rw [mem_support_boundaryIdeal k.nc.isClosed]
  by_contra hn
  exact s hn hu

lemma exists_discrepancy (w : p ≫ f = g) (s : Set.MapsTo p Eᶜ Dᶜ) :
    ∃ t : Y.Raw, (logCanonical g E / p.lineMap (logCanonical f D)).Reg t ∧
      p.rawMap (boundarySection D) * t = boundarySection E * h.dim.jacobian k.dim w := by
  choose t e using h.jacobian_dvd k w s
  have eq : p.rawMap (boundarySection D) * t = boundarySection E * h.dim.jacobian k.dim w :=
    funext fun y => (e y).symm
  refine ⟨t, ((cuts_boundary h.nc.isCartier).comap p).reg.div (h.regular_pull k s) ?_, eq⟩
  rw [eq, logCanonical, logCanonical, map_mul, ← div_div, mul_div_cancel,
    mul_comm (canonical g), mul_div_assoc]
  exact (cuts_boundary k.nc.isCartier).reg.mul (h.dim.reg_jacobian k.dim w)

open Scheme.IdealSheafData

include h k in
lemma discrepancy (w : p ≫ f = g) (e : E = p ⁻¹' D) :
    ∃ t : Y.Raw,
      (logCanonical g E / p.lineMap (logCanonical f D)).Reg t ∧
      ∀ y, p.EtaleAt y → IsUnit (t y) := by
  subst E
  obtain ⟨t, ht, eq⟩ := h.exists_discrepancy k w (fun _ h => h)
  refine ⟨t, ht, fun y hp => ?_⟩
  have hle : (boundaryIdeal D).comap p ≤ boundaryIdeal (p ⁻¹' D) :=
    le_boundaryIdeal_iff.mpr fun y hy => (mem_support_comap _ _ _).mpr
      ((mem_support_boundaryIdeal h.nc.isClosed).mpr hy)
  have hc := cuts_boundary k.nc.isCartier
  obtain ⟨u, hu⟩ := (hc.dvd_iff ((cuts_boundary h.nc.isCartier).comap p) y).mpr (stalk_mono hle y)
  have e : u * t y = h.dim.jacobian k.dim w y :=
    (mul_cancel_left_mem_nonZeroDivisors (hc.regular k.nc.isCartier y)).mp (by
      rw [← mul_assoc, ← hu]
      exact congrFun eq y)
  exact (IsUnit.mul_iff.mp (e.symm ▸ h.dim.isUnit_jacobian k.dim w hp)).2

end NCN

lemma NC.discrepancy (p : Y ⟶ X) [Smooth f] [Smooth (p ≫ f)]
    (h : NC f D) (k : NC (p ≫ f) (p ⁻¹' D))
    (hf : ConstRdim f) (hg : ConstRdim (p ≫ f)) :
    ∃ t : Y.Raw,
      (logCanonical (p ≫ f) (p ⁻¹' D) / p.lineMap (logCanonical f D)).Reg t ∧
      ∀ y, p.EtaleAt y → IsUnit (t y) := by
  by_cases he : ∃ y, p.EtaleAt y
  · obtain ⟨y, hy⟩ := he
    obtain ⟨n, e⟩ := hf
    obtain ⟨m, d⟩ := hg
    have hn : SmoothN f n := ⟨inferInstance, e⟩
    obtain ⟨z, c⟩ := hn.exists_chart (p y)
    obtain rfl : m = n := (d y).symm.trans ((c.precomp hy).rdim.trans (by simp))
    exact NCN.discrepancy ⟨h, hn⟩ ⟨k, inferInstance, d⟩ rfl rfl
  · exact ⟨0, LineBundle.reg_zero _, fun y hp => (he ⟨y, hp⟩).elim⟩

theorem canonicalSpec : CanonicalSpec where
  canonical_baseChange := canonical_baseChange
  canonical_precomp p := canonical_precomp p
  canonical_comp := canonical_comp
  canonical_etale := canonical_etale
  discrepancy p := by
    intro f _ D h k
    have := k.smooth
    exact h.discrepancy p k.nc

end OAI.NumberTheory.Vojta.Geometry
end
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_ConeSeparation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Separating additive maps

We use a simple ordered-group form of Hahn-Banach. For a commutative group
with a submonoid of nonnegatives and a positive order unit, one can separate
any non-order-unit by a nonnegative additive functional into the reals. Here
order unit means having cofinal natural multiples (no positivity required).
-/

section

namespace OAI.NumberTheory.Vojta.Geometry.Numerical
namespace Separation

variable {G : Type*} [AddCommGroup G]

open Set

/-- A consistent submonoid extends to one giving a total comparison. -/
private theorem total
    (C : AddSubmonoid G) (consistent : G → Prop)
    (hc : ∀ {a b}, ¬ consistent a → ¬ consistent b → ¬ consistent (a + b))
    (hC : ∀ a ∈ C, consistent a) :
    ∃ D : AddSubmonoid G, C ≤ D ∧ (∀ a ∈ D, consistent a) ∧
      ∀ a, a ∈ D ∨ -a ∈ D := by
  let good := {D : AddSubmonoid G | ∀ a ∈ D, consistent a}
  obtain ⟨D, hCD, hD, hmax⟩ := zorn_le_nonempty₀ good (by
    intro t ht chain y hy
    refine ⟨sSup t, ?_, fun _ hz => le_sSup hz⟩
    intro a ha
    obtain ⟨d, hd, ha⟩ :=
      (AddSubmonoid.mem_sSup_of_directedOn ⟨_, hy⟩ chain.directedOn).mp ha
    exact ht hd a ha) C hC
  refine ⟨D, hCD, hD, fun a => ?_⟩
  by_contra! he
  have aux {b : G} (hb : b ∉ D) :
      ∃ d ∈ D, ∃ n : ℕ, 0 < n ∧ ¬consistent (d + n • b) := by
    by_contra! hx
    have hE : D ⊔ AddSubmonoid.closure {b} ∈ good := by
      intro c h
      obtain ⟨d, hd, z, hz, rfl⟩ := AddSubmonoid.mem_sup.mp h
      obtain ⟨_ | n, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hz
      · simpa using hD d hd
      · exact hx d hd _ (Nat.succ_pos _)
    exact hb ((sup_le_iff.mp (hmax hE le_sup_left)).2
      (AddSubmonoid.subset_closure rfl))
  obtain ⟨d, hd, n, hn, hc₁⟩ := aux he.1
  obtain ⟨d', hd', m, hm, hc₂⟩ := aux he.2
  have scale {b : G} {l : ℕ} (h : ¬consistent b) (hl : 0 < l) : ¬consistent (l • b) := by
    induction l, hl using Nat.le_induction with
    | base => simpa
    | succ l _ ih => rw [succ_nsmul]; exact hc ih h
  apply hc (scale hc₁ hm) (scale hc₂ hn)
  rw [smul_add, smul_add, add_add_add_comm, smul_neg, smul_neg, smul_comm n m,
    add_neg_cancel, add_zero]
  exact hD _ (D.add_mem (D.nsmul_mem hd _) (D.nsmul_mem hd' _))

/-- A consistent family of lower bounds on all elements admits a common additive
majorant (feasibility form). -/
theorem lower_bounds (P : G → ℝ → Prop) (zip : P 0 0)
    (add : ∀ {x y r s}, P x r → P y s → P (x+y) (r+s))
    (all : ∀ x, ∃ r, P x r) (consistent : ∀ r, P 0 r → r ≤ 0) :
    ∃ d : G →+ ℝ, ∀ x r, P x r → r ≤ d x := by
  let C : AddSubmonoid (G × ℝ) :=
    ⟨⟨{t | P t.1 t.2}, fun a b => add a b⟩, zip⟩
  obtain ⟨D, hCD, hD, hor⟩ := total C (fun t => t.1 = 0 → t.2 ≤ 0)
    (by
      intro a b ha hb
      push Not at *
      exact ⟨show a.1 + b.1 = 0 by rw [ha.1, hb.1, add_zero], add_pos ha.2 hb.2⟩)
    (by rintro ⟨x, r⟩ h e; change x = 0 at e; subst x; exact consistent r h)
  let s (x : G) := {r | (x, r) ∈ D}
  let f (x : G) := sSup (s x)
  have ne x : (s x).Nonempty := (all x).imp fun _ hr => hCD hr
  have opp {x r t} (hr : r ∈ s x) (ht : t ∈ s (-x)) : r+t ≤ 0 :=
    hD _ (D.add_mem hr ht) (add_neg_cancel x)
  have bd x : BddAbove (s x) := by
    obtain ⟨t, ht⟩ := ne (-x)
    exact ⟨-t, fun _ hr => le_neg_iff_add_nonpos_right.mpr (opp hr ht)⟩
  have zero : f 0 = 0 :=
    (csSup_le (ne 0) (fun _ hr => hD _ hr rfl)).antisymm
      (le_csSup (bd _) (show (0, 0) ∈ D from D.zero_mem))
  have super x y : f x + f y ≤ f (x+y) :=
    le_sub_iff_add_le.mp <| csSup_le (ne x) fun _ hr =>
      le_sub_iff_add_le.mpr <| le_sub_iff_add_le'.mp <| csSup_le (ne y) fun _ ht =>
        le_sub_iff_add_le'.mpr <| le_csSup (bd _) (D.add_mem hr ht)
  have opp' x : -f (-x) ≤ f x := by
    refine le_of_forall_gt_imp_ge_of_dense ?_
    intro r hr
    have hx := hor (x, r)
    exact neg_le.mpr <| le_csSup (bd _) (hx.resolve_left fun h =>
      hr.not_ge (le_csSup (bd _) h))
  have add' x y : f (x+y) = f x + f y := by
    refine le_antisymm ?_ (super x y)
    calc
      _ ≤ f x + -f (-y) := by
        rw [← sub_eq_add_neg, le_sub_iff_add_le]
        simpa using super (x+y) (-y)
      _ ≤ _ := by gcongr; exact opp' y
  exact ⟨⟨⟨f, zero⟩, add'⟩, fun x r h => le_csSup (bd x) (hCD h)⟩

/-- Separate `x` from the order units (using `u` to normalize).
In the application `u` is a positive order unit. The hypotheses here use
a sign choice in `outside`: no natural multiple of x dominates a strictly
positive multiple of u, even though integer multiples of u are cofinal. -/
theorem separate (C : G → Prop) (zero : C 0)
    (add : ∀ {a b}, C a → C b → C (a+b)) (u x : G)
    (cofinal : ∀ a, ∃ z : ℤ, C (a - z • u))
    (outside : ∀ (z : ℤ), 0 < z → ∀ m : ℕ, ¬C (m • x - z • u)) :
    ∃ d : G →+ ℝ, d u = 1 ∧ d x ≤ 0 ∧ ∀ a, C a → 0 ≤ d a := by
  let P (a : G) (r : ℝ) := ∃ z : ℤ, (z : ℝ) = r ∧ ∃ m : ℕ, C (a + m • x - z • u)
  obtain ⟨d, hd⟩ := lower_bounds P
    ⟨0, by simp, 0, by simpa⟩ (by
      rintro a b _ _ ⟨z, rfl, m, ha⟩ ⟨w, rfl, n, hb⟩
      refine ⟨z+w, by simp, m+n, ?_⟩
      rw [add_smul, add_smul, add_add_add_comm, ← sub_add_sub_comm]
      exact add ha hb)
    (by intro a; obtain ⟨z, h⟩ := cofinal a; exact ⟨z, z, rfl, 0, by simpa⟩)
    (by
      rintro _ ⟨z, rfl, m, h⟩
      have hz : z ≤ 0 := le_of_not_gt fun hz => outside z hz m (by simpa using h)
      exact_mod_cast hz)
  have lo := hd u 1 ⟨1, by simp, 0, by simpa⟩
  have hi := hd (-u) (-1) ⟨-1, by simp, 0, by simpa⟩
  have hx := hd (-x) 0 ⟨0, by simp, 1, by simpa⟩
  exact ⟨d, le_antisymm (by simpa using hi) lo, by simpa using hx,
    fun a ha => hd a 0 ⟨0, by simp, 0, by simpa⟩⟩

end Separation
end OAI.NumberTheory.Vojta.Geometry.Numerical
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_FiniteDifferences
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Cube.instDecidableEq _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite differences

Elementary device for using (eventual) Hilbert functions without
setting up multivariate Hilbert polynomials.
-/

section

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open Filter

namespace Leading

variable {d : ℕ} {f g : ℤ → ℤ} {a b : ℤ}

lemma succ : Leading (d+1) f a ↔ Leading d (fun n => f n - f (n-1)) a := .rfl

lemma unique (h : Leading d f a) (g : Leading d f b) : a = b := by
  induction d generalizing f with
  | zero =>
    rw [Leading] at h g
    obtain ⟨_, ha, hb⟩ := (h.and g).exists
    exact ha.symm.trans hb
  | succ d ih => exact ih (succ.mp h) (succ.mp g)

lemma congr (h : Leading d f a) (e : ∀ᶠ n in atTop, f n = g n) : Leading d g a := by
  induction d generalizing f g with
  | zero =>
    rw [Leading] at h ⊢
    filter_upwards [h, e] with i hi he using he.symm.trans hi
  | succ d ih =>
    refine succ.mpr (ih (succ.mp h) ?_)
    obtain ⟨n, hn⟩ := eventually_atTop.mp e
    filter_upwards [eventually_ge_atTop (n+1)] with i hi
    rw [hn i (by omega), hn _ (by omega)]

lemma shift (h : Leading d f a) (k : ℤ) : Leading d (fun n => f (n+k)) a := by
  induction d generalizing f with
  | zero =>
    rw [Leading] at h ⊢
    obtain ⟨m, hm⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop (m-k)] with i hi
    exact hm _ (by omega)
  | succ d ih =>
    refine succ.mpr ((ih (succ.mp h)).congr (Eventually.of_forall fun n => ?_))
    rw [show n+k-1 = n-1+k by omega]

lemma add (h : Leading d f a) (k : Leading d g b) :
    Leading d (fun n => f n + g n) (a+b) := by
  induction d generalizing f g with
  | zero =>
    rw [Leading] at h k ⊢
    filter_upwards [h, k] with _ hi hj
    rw [hi, hj]
  | succ d ih =>
    refine succ.mpr ((ih (succ.mp h) (succ.mp k)).congr (Eventually.of_forall fun _ => ?_))
    omega

lemma mul (h : Leading d f a) (c : ℤ) : Leading d (fun n => c * f n) (c*a) := by
  induction d generalizing f with
  | zero =>
    rw [Leading] at h ⊢
    filter_upwards [h] with _ hi
    rw [hi]
  | succ d ih =>
    refine succ.mpr ((ih (succ.mp h)).congr (Eventually.of_forall fun _ => ?_))
    rw [mul_sub]

lemma sub (h : Leading d f a) (k : Leading d g b) :
    Leading d (fun n => f n - g n) (a-b) := by
  simpa [sub_eq_add_neg] using h.add (k.mul (-1))

lemma zero (d : ℕ) : Leading d (fun _ => 0) 0 := by
  induction d with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ d ih => simpa [succ] using ih

lemma comp_mul_zero (h : Leading d f 0) {c : ℤ} (hc : 0 < c) :
    Leading d (fun n => f (c*n)) 0 := by
  induction d generalizing f with
  | zero =>
    rw [Leading] at h ⊢
    obtain ⟨m, hm⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop 0] with n hn hn'
    exact hm _ (le_trans hn (le_mul_of_one_le_left hn' (by omega)))
  | succ d ih =>
    have aux (m : ℤ) (hm : 0 ≤ m) : Leading d (fun n => f n - f (n-m)) 0 := by
      induction m, hm using Int.leInduction with
      | base => simpa using zero d
      | succ m hm hj =>
        rw [← zero_add (0 : ℤ)]
        refine (hj.add ((succ.mp h).shift (-m))).congr (Eventually.of_forall fun n => ?_)
        rw [show n + -m = n-m by omega, show n-m-1 = n-(m+1) by omega]
        omega
    refine succ.mpr ((ih (aux c hc.le)).congr (Eventually.of_forall fun n => ?_))
    rw [mul_sub, mul_one]

lemma eventually_pos (h : Leading d f a) (ha : 0 < a) :
    ∀ᶠ n in atTop, 0 < f n := by
  induction d generalizing f with
  | zero =>
    rw [Leading] at h
    filter_upwards [h] with _ he
    exact ha.trans_eq he.symm
  | succ d ih =>
    obtain ⟨m, hm⟩ := eventually_atTop.mp (ih (succ.mp h))
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (m-f m+1)] with n hn hn'
    suffices f m + (n-m) ≤ f n by omega
    clear hn'
    induction n, hn using Int.leInduction with
    | base => omega
    | succ n hn hn' =>
      have := hm (n+1) (by omega)
      rw [add_sub_cancel_right] at this
      omega

lemma nonneg (h : Leading d f a) (hf : ∀ᶠ n in atTop, 0 ≤ f n) : 0 ≤ a := by
  by_contra! ha
  obtain ⟨n, hn, hp⟩ := (hf.and ((h.mul (-1)).eventually_pos (by omega))).exists
  omega

end Leading

variable {n : ℤ}

lemma box_neg (d : ℕ) (hn : n < 0) : box (d+1) n = 0 := by
  unfold box
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  rfl

lemma box_step (d : ℕ) (hn : 0 ≤ n) :
    box (d+1) n = box (d+1) (n-1) + box d n := by
  unfold box
  rw [show n-1+↑(d+1) = n+d by omega,
    show (n+↑(d+1)).toNat = (n+d).toNat + 1 by omega,
    Nat.choose, Nat.cast_add, add_comm]

lemma box_mono (d : ℕ) : Monotone (box d) := by
  intro n m h
  exact Int.ofNat_le.mpr (Nat.choose_le_choose d (by omega))

lemma box_leading (d : ℕ) : Leading d (box d) 1 := by
  induction d with
  | zero => exact Eventually.of_forall box_zero
  | succ d ih =>
    refine Leading.succ.mpr (ih.congr ?_)
    filter_upwards [eventually_ge_atTop 0] with n hn
    rw [box_step d hn]
    omega

lemma box_jump (d : ℕ) (m : ℤ) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    m * box d n ≤ box (d+1) (n+m) - box (d+1) n := by
  induction m, hm using Int.leInduction with
  | base => simp
  | succ m hm ih =>
    rw [add_mul, one_mul, ← add_assoc, box_step d (by omega), add_sub_cancel_right]
    have := box_mono d (show n ≤ n+m+1 by omega)
    omega

/-- Telescoping estimate used to absorb numerical equivalence.
At step j the resource has nominal degree n = k + m*(k-j),
so its allowable one-step loss is a dimension-d estimate.
It is covered by reserve equal to a (d+1)-dimensional box
at n+m. -/
lemma survives_loss {d : ℕ} {m v : ℤ} {h : ℤ → ℤ} (g : ℤ → ℤ → ℤ)
    (hm : 0 ≤ m) (hv : 0 < v) (hl : Leading (d+1) h v)
    (base : ∀ k, g k 0 = h ((m+1)*k))
    (loss : ∀ k j, g k j - g k (j+1) ≤ m * v * box d ((m+1)*k-m*j)) :
    ∀ᶠ k in atTop, 0 < g k k := by
  let reserve (n : ℤ) := v * box (d+1) (n + m)
  have hr : Leading (d+1) reserve v := by
    simpa [reserve] using ((box_leading (d+1)).shift m).mul v
  have hs : Leading (d+1) (fun n => h n - reserve n) 0 := by simpa using hl.sub hr
  have pos := ((hs.comp_mul_zero (show 0 < m+1 by omega)).add hr).eventually_pos (by omega)
  filter_upwards [eventually_ge_atTop 0, pos] with k hk hp
  have aux (j : ℤ) (hj : 0 ≤ j) (hjk : j ≤ k) :
      h ((m+1)*k) - reserve ((m+1)*k) ≤ g k j - reserve ((m+1)*k-m*j) := by
    induction j, hj using Int.leInduction with
    | base => simp [base]
    | succ j hj ih =>
      refine (ih (by omega)).trans ?_
      have step := (loss k j).trans (show _ ≤ reserve ((m+1)*k-m*j)
          - reserve ((m+1)*k-m*(j+1)) by
        unfold reserve
        rw [← mul_sub, mul_comm m v, mul_assoc,
          show (m+1)*k - m*(j+1)+m = (m+1)*k - m*j by ring]
        apply mul_le_mul_of_nonneg_left _ hv.le
        refine box_jump d m hm ?_
        have := mul_le_mul_of_nonneg_left (show j ≤ k by omega) hm
        rw [add_mul, one_mul]
        omega)
      omega
  have final := aux k hk le_rfl
  rw [show (m+1)*k-m*k = k by ring] at final
  omega

end OAI.NumberTheory.Vojta.Geometry.Numerical
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_MorseEstimate
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.instIsDomainOs _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.Geom.Trans.instSubsingleton _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommRingStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Site.Gen.instSubsingletonTopSite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.AffineSpace.blow_rawMap _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Scheme.IdealSheafData.eval_ptOs _root_.AlgebraicGeometry.Scheme.pt.eval_conj _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_ring _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.spCoord_geom _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A variant of the Morse inequality argument

A bundle numerically equal to a very ample is Q-effective. Instead of proving
numerical invariance of ampleness we track the leading term `μ` of the Hilbert
function and the first variation in a numerically proportional direction `L`.
These are obtained from suitable hypersurface sections, reducing calculation
to degree on curves; and they also give useful upper bounds on dimensions
by iterative slicing.

See `qEff_of_numerical` below for the final deduction.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open CategoryTheory AlgebraicGeometry Filter

variable {k : Type} [Field k] {X Y : Scheme.{0}}

variable {π : X ⟶ Sp k} [IsProjective π] {A B : X.Line} {d : ℕ} {μ ν : ℤ}

lemma Estimate.split {Z : Scheme.{0}}
    (j : Y ⟶ X) [IsClosedImmersion j] [IsOpenImmersion j]
    (i : Z ⟶ X) [IsClosedImmersion i] [IsOpenImmersion i]
    (hc : Set.range i = (Set.range j)ᶜ)
    (hy : Estimate (j ≫ π) (j.lineMap A) d μ)
    (hz : Estimate (i ≫ π) (i.lineMap A) d ν) :
    Estimate π A d (μ+ν) where
  pos := add_pos hy.pos hz.pos
  leading := (hy.leading.add hz.leading).congr (Eventually.of_forall fun t => by
    rw [hd_split π j i hc, map_zpow, map_zpow])
  variation := by
    intro d' e L n h
    rw [mul_add]
    refine ((hy.variation e _ _ (numClass_restrict j h)).add
      (hz.variation e _ _ (numClass_restrict i h))).congr (Eventually.of_forall fun t => ?_)
    rw [hd_split π j i hc, hd_split π j i hc]
    simp only [map_div, map_zpow]
    omega
  bound L n h := by
    rw [hd_split π j i hc, add_mul]
    exact add_le_add (hy.bound _ _ (numClass_restrict j h))
      (hz.bound _ _ (numClass_restrict i h))

variable {j : Y ⟶ X} [IsClosedImmersion j] {s : X.Raw} (ha : A.IsVeryAmple π)

lemma Cut.diff (hc : Cut j B s) (ha : A.IsVeryAmple π) :
    ∀ᶠ t : ℤ in atTop, hd π (A ^ t) - hd π (A ^ t / B) =
      hd (j ≫ π) ((j.lineMap A) ^ t) := by
  simpa only [mul_one, map_zpow] using hc.eventually ha 1

lemma Cut.leading (hc : Cut j A s) (ha : A.IsVeryAmple π)
    (hy : Estimate (j ≫ π) (j.lineMap A) d μ) :
    Leading (d+1) (fun t => hd π (A ^ t)) μ := by
  refine Leading.succ.mpr (hy.leading.congr ?_)
  filter_upwards [hc.diff ha] with t ht
  rw [zpow_sub, zpow_one, ← div_eq_mul_inv, ht]

variable [IsAlgClosed k] [IsIntegral X]

lemma Estimate.zero (π : X ⟶ Sp k) [IsProjective π] (hdim : topologicalKrullDim X ≤ 0)
    (A : X.Line) :
    Estimate π A 0 (hd π 1) := by
  obtain ⟨_, _⟩ := discrete_of_dim π hdim
  have h (L : X.Line) : hd π L = hd π 1 := by rw [hd_discrete, hd_discrete]
  refine ⟨(eff_iff_hd π).mp eff_one, Eventually.of_forall fun t => h _, by simp, ?_⟩
  intro L n _
  rw [box_zero, mul_one, h L]

include ha

lemma Cut.variation (hc : Cut j A s)
    (hdim : topologicalKrullDim X = ↑(d+1))
    (hy : Estimate (j ≫ π) (j.lineMap A) d μ) :
    Variation π A d μ := by
  intro L n h
  cases d with
  | zero =>
    have hd' : topologicalKrullDim X = 1 := by simpa using hdim
    have hdeg (M : X.Line) : ∀ᶠ t : ℤ in atTop,
        hd π (A ^ t) - hd π (A ^ t / M) = degree M := by
      filter_upwards [eventually_degree π hd' ha M⁻¹ M] with t ht
      rwa [← div_eq_mul_inv, div_mul_cancel] at ht
    have em : degree A = μ := by
      have hly := hy.leading
      rw [Leading] at hly
      obtain ⟨_, h₁, h₂, h₃⟩ := ((hdeg A).and ((hc.diff ha).and hly)).exists
      exact h₁.symm.trans (h₂.trans h₃)
    rw [← em, ← degree_eq_mul hd' h]
    exact hdeg L
  | succ d =>
    refine Leading.succ.mpr
      ((hy.variation rfl _ _ (numClass_restrict j h)).congr ?_)
    filter_upwards [hc.diff ha, hc.eventually ha L⁻¹] with t h₁ h₂
    rw [← div_eq_mul_inv, map_div, map_zpow, div_right_comm] at h₂
    rw [zpow_sub, zpow_one, ← div_eq_mul_inv]
    omega

lemma Cut.estimate (hc : Cut j A s)
    (hdim : topologicalKrullDim X = ↑(d+1))
    (hy : Estimate (j ≫ π) (j.lineMap A) d μ) :
    Estimate π A (d+1) μ := by
  have hv := hc.variation ha hdim hy
  refine ⟨hy.pos, hc.leading ha hy,
    fun e => (Nat.succ.inj e) ▸ hv, ?_⟩
  have negcase (L : X.Line) (n : ℤ) (h : numClass L = n • numClass A)
      (hn : n < 0) : hd π L ≤ μ * box (d+1) n := by
    rw [box_neg _ hn, mul_zero]
    by_contra! hh
    have he := (eff_iff_hd π).mpr hh
    refine (mul_neg_of_neg_of_pos hn hy.pos).not_ge
      ((hv _ _ h).nonneg (Eventually.of_forall fun t => sub_nonneg.mpr ?_))
    simpa only [div_mul_cancel] using hd_le_mul π he (A ^ t / L)
  intro L n h
  rcases lt_or_ge n (-1) with hn|hn
  · exact negcase L n h (by omega)
  induction n, hn using Int.leInduction generalizing L with
  | base => exact negcase _ _ h (by omega)
  | succ n hn ih =>
    have h₁ := ih (L / A) (by
      rw [numClass_div π, h, add_smul, one_smul, add_sub_cancel_right])
    have h₂ := (hc.restriction π L).2.1.trans (hy.bound _ _ (numClass_restrict j h))
    rw [box_step d (by omega), add_sub_cancel_right, mul_add]
    omega

omit ha
variable (k)

omit [IsAlgClosed k] in
lemma allEstimate_of_connected (d : ℕ)
    (base : ∀ (T : Scheme.{0}) [ConnectedSpace T], HasEstimate k d T) :
    AllEstimate k d := by
  intro T _ π _ _
  have := IsProjective.isProper π
  have := isNoetherian_of_finiteType π
  refine clopen_induction (X := T) (HasEstimate k d) base ?_ π
  intro U Y Z _ _ _ j _ _ i _ _ hc hy hz ρ _ _ hp A ha
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.of_isClosedImmersion i
  obtain ⟨_, hy'⟩ := hy _ (hp.pull j) _ (ha.pull_immersion j)
  obtain ⟨_, hz'⟩ := hz _ (hp.pull i) _ (ha.pull_immersion i)
  exact ⟨_, Estimate.split j i hc hy' hz'⟩

lemma allEstimate (d : ℕ) : AllEstimate k d := by
  induction d with
  | zero =>
    refine allEstimate_of_connected k 0 ?_
    intro T _ π _ _ hp A _
    have := π.isIntegral_of_smooth
    exact ⟨_, Estimate.zero π (by rw [hp.dim]; simp) A⟩
  | succ d ih =>
    refine allEstimate_of_connected k _ ?_
    intro T _ π _ _ hp A ha
    have := π.isIntegral_of_smooth
    obtain ⟨_, _, j, _, _, _, hy, _, hc⟩ := hyperplane ha hp
    obtain ⟨_, hy'⟩ := ih _ _ hy _ (ha.pull_immersion j)
    exact ⟨_, hc.estimate ha hp.dim hy'⟩

variable {k}
include ha

/-- One-step cost of imposing a hypersurface numerically equal to `mA`. -/
lemma Estimate.loss [Smooth π] (hx : Estimate π A (d+1) μ)
    (hp : Pure π (d+1)) (hb : B.IsVeryAmple π)
    (m : ℤ) (h : numClass B = m • numClass A)
    (L : X.Line) (n : ℤ) (hl : numClass L = n • numClass A) :
    hd π L - hd π (L / B) ≤ m * μ * box d n := by
  obtain ⟨_, _, i, _, _, _, hy, _, hc⟩ := hyperplane hb hp
  obtain ⟨v, hv⟩ := allEstimate k d _ _ hy _ (ha.pull_immersion i)
  have e : m * μ = v :=
    ((hx.variation rfl _ _ h).congr (hc.diff ha)).unique hv.leading
  rw [e]
  exact (hc.restriction π L).2.1.trans (hv.bound _ _ (numClass_restrict i hl))

/-- Morse argument: removing `k` copies of `B` from `(m+1)k A` costs too little
to kill every section. -/
lemma Estimate.morse [Smooth π] (hx : Estimate π A (d+1) μ)
    (hp : Pure π (d+1)) (hb : B.IsVeryAmple π)
    (m : ℤ) (hm : 0 ≤ m) (h : numClass B = m • numClass A) :
    QEff (A ^ (m+1) / B) := by
  let g (a b : ℤ) := hd π (A ^ ((m+1)*a) / B ^ b)
  have hpos : ∀ᶠ a in atTop, 0 < g a a := by
    refine survives_loss g hm hx.pos hx.leading (fun _ => by simp [g]) ?_
    intro a b
    unfold g
    rw [zpow_add_one, ← div_div]
    refine hx.loss ha hp hb m h _ _ ?_
    rw [numClass_div π, numClass_zpow π, numClass_zpow π, h,
      ← mul_smul, mul_comm b, sub_smul]
  obtain ⟨a, ha, ha'⟩ := ((eventually_gt_atTop 0).and hpos).exists
  refine ⟨a.toNat, by omega, (eff_iff_hd π).mpr ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg ha.le, div_zpow, ← zpow_mul]
  exact ha'

/-- A bundle numerically equal to a very ample is Q-effective. -/
theorem qEff_of_numerical [Smooth π] (L : X.Line) (h : numClass L = numClass A) :
    QEff L := by
  obtain ⟨d, hp⟩ := exists_pure π
  cases d with
  | zero =>
    obtain ⟨_, _⟩ := discrete_of_dim π (by rw [hp.dim]; simp)
    have eq : hd π L = hd π 1 := by rw [hd_discrete, hd_discrete]
    exact Eff.qEff ((eff_iff_hd π).mpr (eq.symm ▸ (eff_iff_hd π).mp eff_one))
  | succ d =>
    have := IsProjective.isProper π
    obtain ⟨n, hn, hb⟩ := ((eventually_ge_atTop 1).and
      ((ample_of_very ha).eventually_isVeryAmple_mul L⁻¹ π)).exists
    let m : ℤ := (n : ℤ) - 1
    have hm : 0 ≤ m := by dsimp [m]; omega
    rw [← div_eq_mul_inv, ← zpow_natCast, show (n : ℤ) = m+1 by dsimp [m]; omega] at hb
    obtain ⟨_, hx⟩ := allEstimate k _ _ _ hp _ ha
    have hq := hx.morse ha hp hb m hm (by
      rw [numClass_div π, numClass_zpow π, h, add_smul, one_smul, add_sub_cancel_right])
    rwa [div_div_cancel] at hq

end OAI.NumberTheory.Vojta.Geometry.Numerical
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_PositiveFunctionals
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instAddCommGroupS _root_.OAI.NumberTheory.Vojta.Geometry.Numerical.instModuleS
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.LineBundle.powMap_apply _root_.OAI.NumberTheory.Transcendence.LogSch.Hom.comm_raw _root_.OAI.NumberTheory.Transcendence.LogSch.comp_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.id_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeComp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.PrelogSh.Map.schemeId_rawMap _root_.OAI.NumberTheory.Transcendence.QC.twistPoly_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Testing pseudo-effectivity by additive functionals
-/

section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

private theorem relation
    {G ι σ : Type*} [AddCommGroup G]
    (f : ι → (G →+ ℝ)) (ints : ∀ i g, ∃ z : ℤ, (z : ℝ) = f i g)
    (d : G →+ ℝ) (ker : ∀ g, (∀ i, f i g = 0) → d g = 0)
    (c : σ → ℝ) (s : Finset σ) (x : σ → G)
    (h : ∀ i, ∑ a ∈ s, c a • f i (x a) = 0) :
    ∑ a ∈ s, c a • d (x a) = 0 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert b s hb ih =>
    by_cases hz : ∀ i, f i (x b) = 0
    · rw [Finset.sum_insert hb, ker _ hz, smul_zero, zero_add]
      exact ih x fun i => by simpa [Finset.sum_insert hb, hz] using h i
    obtain ⟨i, hi⟩ := not_forall.mp hz
    choose z he using fun a => ints i (x a)
    let y (a : σ) := z b • x a - z a • x b
    have hy (g : G →+ ℝ) :
        ∑ a ∈ s, c a • g (y a) =
          f i (x b) * ∑ a ∈ insert b s, c a • g (x a) := by
      calc
        _ = ∑ a ∈ insert b s, c a • g (y a) := by
          rw [Finset.sum_insert hb, show y b = 0 from sub_self _, map_zero, smul_zero, zero_add]
        _ = ∑ a ∈ insert b s, (f i (x b) * (c a • g (x a))
            - (c a • f i (x a)) * g (x b)) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          simp only [y, map_sub, map_zsmul, zsmul_eq_mul, he, smul_eq_mul]
          ring
        _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h, zero_mul, sub_zero,
          ← Finset.mul_sum]
    have eq := ih y fun j => by rw [hy, h, mul_zero]
    rw [hy] at eq
    exact (mul_eq_zero.mp eq).resolve_left hi

open Additive

variable {X : Scheme.{0}}

/-- Any additive functional killing the numerical kernel gives a real linear form
on numerical space (integer-valued test coordinates). -/
lemma extends_linear (additive : ∀ L M : X.Line, degrees (L*M) = degrees L + degrees M)
    (d : Additive X.Line →+ ℝ)
    (ker : ∀ L, degrees L = 0 → d (ofMul L) = 0) :
    ∃ F : NOne X →ₗ[ℝ] ℝ, ∀ L, F (numClass L) = d (ofMul L) := by
  let p := Finsupp.linearCombination ℝ (numClass (X := X))
  let q := Finsupp.linearCombination ℝ (fun L => d (ofMul L))
  have hp : Function.Surjective p := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.map_injective_of_injective (NOne X).subtype_injective
    rw [Finsupp.range_linearCombination, Submodule.map_subtype_top,
      Submodule.map_span, ← Set.range_comp]
    rfl
  let f (t : Test X) : Additive X.Line →+ ℝ :=
    AddMonoidHom.mk' (fun L => degrees L.toMul t) (fun L M => congrFun (additive _ _) t)
  have h : LinearMap.ker p ≤ LinearMap.ker q := by
    intro x hx
    rw [LinearMap.mem_ker, Finsupp.linearCombination_apply, Finsupp.sum] at hx ⊢
    refine relation f (fun _ _ => ⟨_, rfl⟩) d
      (fun _ hg => ker _ (funext hg)) x x.support ofMul ?_
    intro i
    let ev := (LinearMap.proj i).comp (NOne X).subtype
    have eq := congrArg ev hx
    simp only [map_sum, map_smul, map_zero] at eq
    exact eq
  refine ⟨((LinearMap.ker p).liftQ q h).comp
    (p.quotKerEquivOfSurjective hp).symm.toLinearMap, fun L => ?_⟩
  rw [show numClass L = p (Finsupp.single L 1) by simp [p], LinearMap.comp_apply,
    LinearEquiv.coe_coe, p.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  simp [q]

/-- A linear form nonnegative on effective divisors is nonnegative on
pseudo-effective classes. -/
lemma nonneg_of_pseudoeffective {F : NOne X →ₗ[ℝ] ℝ}
    (nn : ∀ L, Eff L → 0 ≤ F (numClass L))
    {z} (hz : z ∈ pseudoeffective X) : 0 ≤ F z := by
  let : TopologicalSpace (NOne X) := numericalTopology _
  have hF : Continuous F :=
    (continuous_apply F).comp (continuous_induced_dom
      (f := fun x : NOne X => fun g : NOne X →ₗ[ℝ] ℝ => g x))
  refine (isClosed_le continuous_const hF).closure_subset ?_
  refine closure_mono ?_ hz
  intro y hy
  change 0 ≤ F y
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨_, h, rfl⟩ := hx; exact nn _ h
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_nonneg hx hy
  | smul c x _ hx =>
    change 0 ≤ F ((c : ℝ) • x)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg c.prop hx

/-- An effective representative (up to nonnegative scaling) belongs to
the pseudo-effective cone. -/
lemma mem_of_eff_smul (L : X.Line) (h : Eff L) (r : ℝ) (hr : 0 ≤ r) :
    r • numClass L ∈ pseudoeffective X := by
  let : TopologicalSpace (NOne X) := numericalTopology _
  exact subset_closure ((effCone X).smul_mem hr
    (Submodule.subset_span ⟨_, h, rfl⟩))

end OAI.NumberTheory.Vojta.Geometry.Numerical
end
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_RationalEffectivity
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pseudo-effective threshold versus Q-effectivity

As a substitute for the usual theory of big cones:
* Separate a non-big bundle from big bundles working purely in the group
  of line bundles with nonnegativity given by `QEff`.
* The separating functional must be numerical by the Morse argument
  (any numerically trivial twist of a very ample bundle is Q-effective).
* It therefore gives inequalities also on limits of effective classes,
  i.e., pseudo-effective classes, by passing to the rationally generated
  real space of numerical classes.
-/

namespace OAI.NumberTheory.Vojta.Geometry.Numerical

open CategoryTheory AlgebraicGeometry Additive

variable {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
    (π : X ⟶ Sp k) [IsProjective π] {L H : X.Line}
include π

theorem mem_of_qEff_smul (h : QEff L) (r : ℝ) (hr : 0 ≤ r) :
    r • numClass L ∈ pseudoeffective X := by
  obtain ⟨n, hn, h⟩ := h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h' := mem_of_eff_smul _ h (r/n) (div_nonneg hr hn'.le)
  rwa [numClass_pow π, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_mul_cancel₀ _ hn'.ne'] at h'

theorem mem_candidates {a b : ℕ} (hb : 0 < b) (h : QEff (L ^ b / H ^ a)) :
    (a : ℝ) / b ∈ candidates L H := by
  refine ⟨by positivity, ?_⟩
  have hb' : (b : ℝ) ≠ 0 := by positivity
  have h' := mem_of_qEff_smul π h (b : ℝ)⁻¹ (by positivity)
  rwa [numClass_div π, numClass_pow π, numClass_pow π,
    ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, ← div_eq_inv_mul] at h'

theorem le_threshold {a b : ℕ} (hg : GoodThreshold L H)
    (hb : 0 < b) (h : QEff (L ^ b / H ^ a)) :
    (a : ℝ) / b ≤ pseudoeffectiveThreshold L H :=
  hg.isLUB.1 (mem_candidates π hb h)

variable [IsIntegral X] [Smooth π]

theorem zero_of_null (d : Additive X.Line →+ ℝ)
    (hd : ∀ M, QEff M → 0 ≤ d (ofMul M)) (L : X.Line) (h : degrees L = 0) :
    d (ofMul L) = 0 := by
  obtain ⟨A, ha⟩ := IsProjective.exists_isVeryAmple π
  have hc : numClass L = 0 := Subtype.ext h
  have bound (z : ℤ) : z • d (ofMul L) ≤ d (ofMul A) := by
    rw [← map_zsmul, ← sub_nonneg, ← map_sub]
    exact hd (A / L ^ z) (qEff_of_numerical ha _ (by
      rw [numClass_div π, numClass_zpow π, hc, smul_zero, sub_zero]))
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · obtain ⟨n, hn⟩ := exists_lt_nsmul (neg_pos.mpr h) (d (ofMul A))
    exact hn.not_ge (by simpa using bound (-n))
  · obtain ⟨n, hn⟩ := exists_lt_nsmul h (d (ofMul A))
    exact hn.not_ge (by simpa using bound n)

variable [Nontrivial X]

/-- A non-big bundle can be separated even on numerical space. -/
theorem separator (hu : Big H) {M : X.Line} (hM : ¬ Big M) :
    ∃ F : NOne X →ₗ[ℝ] ℝ, F (numClass H) = 1 ∧ F (numClass M) ≤ 0 ∧
      ∀ x ∈ pseudoeffective X, 0 ≤ F x := by
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨d, du, dm, hd⟩ := Separation.separate
    (fun a : Additive X.Line => QEff a.toMul) qEff_one (fun h k => h.mul k)
    (ofMul H) (ofMul M)
    (by
      intro a
      obtain ⟨n, he, _⟩ := (hu.eventually_eff_big a.toMul).exists
      refine ⟨-(n : ℤ), show QEff (a.toMul / H ^ (-(n : ℤ))) from ?_⟩
      rw [zpow_neg, zpow_natCast, div_inv_eq_mul, mul_comm]
      exact he.qEff)
    (by
      intro z hz n h
      change QEff (M ^ n / H ^ z) at h
      rw [← Int.toNat_of_nonneg hz.le, zpow_natCast] at h
      have b : Big (M ^ n) := by simpa using (hu.pow (show 0 < z.toNat by omega)).mul_qEff h
      cases n with
      | zero => exact not_big_one π (by simpa using b)
      | succ => exact hM (b.of_pow (by omega)))
  obtain ⟨F, hf⟩ := extends_linear (degrees_mul π) d
    (zero_of_null π d (fun _ => hd _))
  exact ⟨F, by rwa [hf], by rwa [hf], fun _ =>
    nonneg_of_pseudoeffective (fun _ h => by rw [hf]; exact hd _ h.qEff)⟩

omit [IsAlgClosed k] π [IsIntegral X] [Nontrivial X] in
theorem upper {F : NOne X →ₗ[ℝ] ℝ} (hu : F (numClass H) = 1)
    (nn : ∀ x ∈ pseudoeffective X, 0 ≤ F x) :
    F (numClass L) ∈ upperBounds (candidates L H) := by
  intro t ht
  have h := nn _ ht.2
  rwa [map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_nonneg] at h

theorem goodThreshold (hu : Big H) {a₀ b₀ : ℕ}
    (hb₀ : 0 < b₀) (h : QEff (L ^ b₀ / H ^ a₀)) :
    GoodThreshold L H := by
  have := IsProjective.isProper π
  have lub : IsLUB (candidates L H) (pseudoeffectiveThreshold L H) := by
    obtain ⟨_, one, _, nn⟩ := separator π hu (not_big_one π)
    exact isLUB_csSup ⟨_, mem_candidates π hb₀ h⟩ ⟨_, upper one nn⟩
  refine ⟨lub, fun a b hb ht => Big.qEff ?_⟩
  by_contra nb
  obtain ⟨F, one, bad, nn⟩ := separator π hu nb
  refine ht.not_ge ((lub.2 (upper one nn)).trans ?_)
  rw [numClass_div π, numClass_pow π, numClass_pow π, map_sub,
    map_nsmul, map_nsmul, one, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    sub_nonpos, mul_comm] at bad
  exact (le_div_iff₀ (by positivity)).mpr bad

end OAI.NumberTheory.Vojta.Geometry.Numerical
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_Numerical_ThresholdPositivity
attribute [-instance] _root_.AlgebraicGeometry.A1.instIsAffineX _root_.AlgebraicGeometry.A1.instSmoothπ _root_.AlgebraicGeometry.Gm.instIsAffineX _root_.AlgebraicGeometry.Gm.instIsOpenImmersionHomToA1 _root_.AlgebraicGeometry.Gm.instIsOpenImmersionOpenEmbedding _root_.AlgebraicGeometry.Gm.instSmoothπ _root_.AlgebraicGeometry.ProjectiveLine.instIsClosedImmersionMk _root_.AlgebraicGeometry.ProjectiveLine.instIsProjectiveπ _root_.AlgebraicGeometry.ProjectiveLine.instIsProperπ _root_.AlgebraicGeometry.SFT.instCompactSpaceCarrierCarrierCommRingCatX _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.AlgebraicGeometry.instFlatHomOsPtOs _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsAffineHomπ _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instIsOpenImmersionChart _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Resolution.Model.instSmoothπ _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instFiniteSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instIsPreimmersionHomSubtypeMemIntermediateFieldFieldDesc _root_.OAI.NumberTheory.Vojta.Geometry.AlgPoint.instNumberFieldSubtypeMemIntermediateFieldField _root_.OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Bridge.Atlas.instNonemptyA
attribute [-simp] _root_.AlgebraicGeometry.A1.lift_coord _root_.AlgebraicGeometry.A1.ptEquiv_cast _root_.AlgebraicGeometry.A1.ptEquiv_map _root_.AlgebraicGeometry.Gm.lift_coord _root_.AlgebraicGeometry.Gm.lift_coord_val _root_.AlgebraicGeometry.Gm.ptEquiv_cast _root_.AlgebraicGeometry.Gm.ptEquiv_map _root_.AlgebraicGeometry.Gm.toA1_coord _root_.AlgebraicGeometry.ProjectiveLine.hom_mkPt _root_.AlgebraicGeometry.SFT.sectionEquiv_hom _root_.AlgebraicGeometry.SFT.sectionEquiv_pt _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.AlgebraicGeometry.Sp.pt_conj _root_.AlgebraicGeometry.Sp.unitMap_map_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit _root_.AlgebraicGeometry.Sp.val_globalUnit_symm _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_hom _root_.OAI.NumberTheory.Transcendence.Deep.Crys.Data.map_sp _root_.OAI.NumberTheory.Transcendence.LogSch.affineChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.frob_rawMap _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_geom _root_.OAI.NumberTheory.Transcendence.LogSch.fromSp_ring _root_.OAI.NumberTheory.Transcendence.LogSch.unitsChart_geom _root_.OAI.NumberTheory.Transcendence.LogSch.α_ofGenerator _root_.OAI.NumberTheory.Transcendence.ModSh.detPiLine_stalk _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.liftLog_hom _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.IsStrict.pull_liftLog _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pre _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.geom_pull _root_.OAI.NumberTheory.Transcendence.PLRingSh.Chart.pull_map _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.chart_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_hom_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.iso_inv_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.lift_coord _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_hom_raw _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Tot.triv_inv_coord _root_.OAI.NumberTheory.Transcendence.RingSh.Map.mapLineOfEq_stalk_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Positivity and meaning of τ
-/

namespace OAI.NumberTheory.Vojta.Geometry

open CategoryTheory AlgebraicGeometry

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}

namespace Numerical

variable [IsAlgClosed k]

theorem goodTau
    {π : X ⟶ Sp k} [IsProjective π] [IsIntegral X] [Nontrivial X]
    {D : Set X} (he : ExceptionalProperties π D) (h : LogGeneral π D)
    {H : X.Line} (ha : H.IsAmple) :
    GoodTau π D H (sInf (thresholds π D H)) := by
  have ne : (thresholds π D H).Nonempty := by
    obtain ⟨_, f, hf, _⟩ := h
    have hne : (𝟙 X) ⁻¹' badUnion π D ≠ Set.univ := by
      rw [← he.eq_badUnion]
      exact he.ne_univ
    exact ⟨_, X, inferInstance, inferInstance, 𝟙 X, inferInstance, hne,
      _, f, by rw [Category.id_comp]; exact hf, rfl⟩
  obtain ⟨n, hn, slope⟩ := he.slope ha
  have good {Y : Scheme.{0}} [IsIntegral Y] [Nontrivial Y] (i : Y ⟶ X)
      [IsClosedImmersion i] (hne : i ⁻¹' badUnion π D ≠ Set.univ)
      {V : Scheme.{0}} (f : V ⟶ Y) (hf : Resolves (i ≫ π) (i ⁻¹' D) f) :
      let L := logCanonical (f ≫ i ≫ π) (f ⁻¹' i ⁻¹' D)
      let H' := (f ≫ i).lineMap H
      (1 : ℝ)/n ≤ pseudoeffectiveThreshold L H' ∧ GoodThreshold L H' := by
    have := IsProjective.isProper π
    have := QuasiCompact.compactSpace_of_compactSpace (i ≫ π)
    have := LocallyOfFiniteType.isLocallyNoetherian (i ≫ π)
    have := hf.integral
    have := hf.projective
    have := IsProjective.isProper (f ≫ i ≫ π)
    have := IsProper.of_comp f (i ≫ π)
    have := hf.birat.surjective
    have := f.surjective.nontrivial
    rw [← Category.assoc]
    have : IsProjective ((f ≫ i) ≫ π) := by rw [Category.assoc]; exact hf.projective
    have := geom_integral_of_closed ((f ≫ i) ≫ π)
    have snc : SNC ((f ≫ i) ≫ π) ((f ≫ i) ⁻¹' D) := by rw [Category.assoc]; exact hf.snc
    have := snc.smooth
    intro L H'
    have hb : Big H' := by
      dsimp only [H']
      rw [Scheme.Hom.comp_lineMap]
      exact (ha.pull_affine i).big.pull_birat hf.birat
    have hq : QEff (L ^ n / H' ^ (1 : ℕ)) := by
      rw [pow_one]
      rw [← he.eq_badUnion] at hne
      exact slope (f ≫ i) snc hb (fun e => hne (f.surjective.preimage_injective e))
    have hg := goodThreshold ((f ≫ i) ≫ π) hb hn hq
    exact ⟨by simpa using le_threshold ((f ≫ i) ≫ π) hg hn hq, hg⟩
  have bd : (1 : ℝ)/n ∈ lowerBounds (thresholds π D H) := by
    rintro _ ⟨_, _, _, i, _, hne, _, f, hf, rfl⟩
    exact (good i hne f hf).1
  have glb := isGLB_csInf ne ⟨_, bd⟩
  refine ⟨lt_of_lt_of_le (by positivity) (glb.2 bd), glb, ?_⟩
  intro Y _ _ i _ hne V f hf
  exact ⟨glb.1 ⟨Y, inferInstance, inferInstance, i, inferInstance, hne, V, f, hf, rfl⟩,
    (good i hne f hf).2⟩

end Numerical

theorem positiveGeometricThreshold (he : ExceptionalLocusTheorem) : PositiveGeometricThreshold := by
  intro k _ _ X _ π _ _ D hD hne h H ha
  have := GeometricallyIntegral.isIntegral_of_subsingleton (geomπ π)
  have := (geomProj π).surjective.nontrivial
  have hd := hD.preimage (geomProj π).continuous
  have hne' : geomProj π ⁻¹' D ≠ Set.univ :=
    fun e => hne ((geomProj π).surjective.preimage_injective (e.trans Set.preimage_univ.symm))
  have facts := he (geomπ π) hd hne'
  have : IsAffineHom (geomProj π) := isAffineHom_isStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback π (geomBase k)).flip inferInstance
  exact Numerical.goodTau (facts.props (facts.geom_iff.mpr h)) h (ha.pull_affine _)

end OAI.NumberTheory.Vojta.Geometry
end

section
-- module Solutions.OAIQ843VT.Vojta_Geometry_HeightAndFiniteness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height and finiteness theorems for framed line bundles -/

namespace OAI.NumberTheory.Vojta.Geometry

theorem exceptional_valid : ExceptionalLocusTheorem :=
  exceptionalLocusTheorem_s843 canonicalSpec DenseOpen.denseOpen_s843

theorem thresholds_valid : PositiveGeometricThreshold :=
  positiveGeometricThreshold exceptional_valid

private theorem closedPointOpenBound : ClosedPointOpenHeightBound :=
  openHeightBound_of_truncatedBound_s843 closedPointTruncatedBound_s843 heightSpec countSpec thresholds_valid canonicalSpec

theorem openHeightBound : AlgebraicPoint.HeightBoundOnOpen :=
  openBound_of_closedPoints closedPointOpenBound

end OAI.NumberTheory.Vojta.Geometry
end

section
-- module Solutions.OAIQ843VT.Vojta_Main
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Truncated Vojta inequalities and strong Bombieri–Lang -/

namespace OAI.NumberTheory.Vojta

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Comparison
open scoped Classical

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num

/-- Theorem B. Every positive slope below the geometric threshold gives a height bound
on the complement of the exceptional locus. -/
theorem height_bound_on_open_oai :
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K)
    (_ : Projective π) [GeometricallyIntegral π] (_ : 0 < topologicalKrullDim X)
    (D : Set X) (_ : IsClosed D) (_ : D ≠ Set.univ) (_ : Pair π D)
    (H : X.Modules) (_ : IsLine H) (_ : Ample H)
    (M : CountingModel π) (r : ℕ) (_ : 1 ≤ r)
    (c : ℝ) (_ : 0 < c) (_ : c < slopeThreshold π D H)
    (h_H : AlgPt π → ℝ) (_ : Weil H h_H),
    ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
      supp x.val ∉ E π D → Module.finrank K P.F ≤ r →
      c * h_H x ≤ normalizedLogDiscriminant P.F + count M D P.desc + C := by
  intro K _ _ X π hp _ d D cl ne pair H l a M r hr c hc lt f hf
  obtain ⟨L, h⟩ := isLine_iff_exists_representation.mp l
  have := (projective_iff π).mp hp
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := GeometricallyIntegral.isIntegral_of_subsingleton π
  rw [slopeThreshold_eq_s843 π cl h] at lt
  obtain ⟨C, hC⟩ :=
    Geometry.openHeightBound π d D cl ne ((logGeneralTypePair_iff π cl).mp pair) L
      (h.ample_iff.mp a) (model M) r hr c hc lt _ (h.weil.mp hf)
  refine ⟨C, fun x P => ?_⟩
  rw [(fieldOfDefinition_subsingleton x).elim P (field x), count_eq, exceptionalLocus_eq π cl]
  exact hC (points x)

end OAI.NumberTheory.Vojta
end

theorem solution : type_of% @OAI.NumberTheory.Vojta.height_bound_on_open_oai := @OAI.NumberTheory.Vojta.height_bound_on_open_oai
