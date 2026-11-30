-- Prove2me | solution 1 for GRHLean.CMLattice.exists_formal_parameter
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T00:47:09.455771+00:00
-- url     : https://prove2.me/submissions/f4167714-fc27-4179-a75b-68981f463675

import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.IsSimpleRing
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Subgroup
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Algebra.LieRinehartAlgebra.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Card
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.NonAssoc.LieAdmissible.Defs
import Mathlib.Algebra.NonAssoc.PreLie.Basic
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.Monoid.Unbundled.Units
import Mathlib.Algebra.Order.Quantale
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Ring.Action.Basic
import Mathlib.Algebra.Ring.Action.End
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.CentroidHom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Star.Subsemiring
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.Ray
import Mathlib.Analysis.Normed.Operator.Perturbation.StrictByFinite
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.CategoryTheory.Action.Concrete
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FinEnum
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finsupp.PWO
import Mathlib.Data.FunLike.Fintype
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Rat.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.Subtype
import Mathlib.Data.ZMod.Units
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Module
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Niven
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.NumberTheory.NumberField.DirichletDensity
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.NumberTheory.Padics.AddChar
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.Measure.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.IsBounded
import Mathlib.Order.Filter.Tendsto
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.Coalgebra.Hom
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.Ideal.Finsupp
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.IdealFilter.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.IsGaloisGroup.Defs
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.Perfectoid.Untilt
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Algebra.Basic
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Have
import Mathlib.Tactic.Monotonicity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.Peel
import Mathlib.Tactic.Qify
import Mathlib.Tactic.Replace
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.IntermediateField
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.ProperAction.Torsor
import Mathlib.Topology.Algebra.RestrictedProduct.Units
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.Valued.ValuedField
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.Uniformizable
import Definitions.hex_8c.hex_fb.Def_GRHLeanT262
import Definitions.hex_56.hex_20.Def_GRHLeanT280
import Theorems.hex_cf.hex_0c.Thm_GRHLean_CMLattice_exists_unit_coeff_degree_le
import Theorems.hex_6a.hex_33.Thm_GRHLean_CMLattice_one_le_norm_coeff_translatedWp_nonsplit
import Theorems.hex_24.hex_4a.Thm_GRHLean_mem_normPairClosure_of_pow_eq
import Theorems.hex_41.hex_71.Thm_GRHLean_norm_coeff_le_of_deriv

section
-- module Solutions.GRHLean.Lib.CM.LocalHeight.IntegralParameter
attribute [-instance] _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerAinfOFlatCarrier _root_.GRHLean.instIsScalarTowerSubtypeMemSubring_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingResidueField_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTopologicalSpaceDiscreteUnits _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.IsClassFunction _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Local heights and Tate's trick, and integrality of CM theta functions and torsion translates.
For prime discriminant with 2 split, all primes are covered here, including 2 and the supersingular
ones. By good reduction the naive height is exactly quadratic under doubling, so no limit is taken,
and Tate's trick bounds translates and isogeny pull-backs. Source: J. Silverman, Advanced Topics
(1994), VI; K. Bannai, S. Kobayashi, Algebraic theta functions and p-adic interpolation of
Eisenstein-Kronecker numbers, Duke Math. J. 153 (2010), 2.14-2.16; B. Mazur, J. Tate, The p-adic
sigma function, Duke Math. J. 62 (1991).

General lemmas of commutative and general algebra (textbook or folklore).

Known result: Good reduction of CM curves, and Weber's unit for discriminants 1 modulo 8. For prime
discriminant with 2 split, an explicit cubic has unit discriminant at every prime. The proof uses a
monotone quantity along the cycle of 2-isogenies, without modular polynomials or Tate modules.
Source: J. Milne, Complex Multiplication (2020); for the unit, M. Deuring, Die Klassenkörper der
komplexen Multiplikation (1958), S. Lang, Elliptic Functions, B. Birch, Weber's class invariants,
Mathematika 16 (1969).

This file: Exponential of formal series; Legendre bounds for valuations of factorials. Normalised CM
cubic has unit discriminant at every prime; ultrametric bounds. Local height of the curve; Tate's
trick under torsion translation and isogeny. Rings of integral power series in a parameter;
stability for the curve's parameter. -/

open _root_.GRHLean.Nat _root_.Nat _root_.GRHLean.PowerSeries _root_.GRHLean.PowerSeries _root_.PowerSeries _root_.PowerSeries.WithPiTopology

variable {p : ℕ} [hp : Fact p.Prime] {σ} {c : ℂ_[p]} (a : MvPowerSeries σ ℂ_[p]) {n K : ℕ}

lemma expSubst_sum {I t} {a : I → _} (h : ∀ i, (a i).constantCoeff = 0) : expSubst (t.sum a) =
  ∏ i ∈ t, @expSubst p _ σ (a i) :=
  t.cons_induction (by simp [subst_zero_eq_C_constantCoeff]) (by simp_all [expSubst_add])

lemma norm_natCast_eq_inv_pow_padicValNat : n ≠ 0 → ‖(n : ℂ_[p])‖ = (↑p)⁻¹ ^ padicValNat p n :=
    (by simpa [Padic.norm_eq_zpow_neg_valuation, ·] using PadicComplex.norm_extends' p n)

variable {d} (C : CMLattice d) {K : Type*} [Field K] (ι : ℂ →+* K) {p : ℕ}
  [Fact p.Prime] {x y : ℂ_[p]} [Fact n.Prime]

section

open _root_.IsUltrametricDist _root_.GRHLean.QuadField _root_.NumberField _root_.GRHLean.PeriodPair _root_.PeriodPair _root_.Submodule

attribute [-simp] Asymptotics.isBigO_top sup_of_le_left sup_of_le_right

attribute [local simp] Asymptotics.IsBigO.add Asymptotics.IsBigO.const_mul_left
  Asymptotics.isBigO_zero thetaShift_apply CMLattice.monomialSection CMLattice.t_notMem abs_of_pos
  add_mem_cancel_left map_ofNat mul_assoc pow_le_one_iff_of_nonneg

end

attribute [-simp] RingHomCompTriple.comp_apply add_eq_zero

variable {a c : ℂ_[p]} {B} {T : ℂ_[p]⟦X⟧} (h : IsSeriesGenerator B T) (k :
  T.constantCoeff = 0) {f : ℂ_[p]⟦X⟧}

attribute [local simp ↓] IsSeriesGenerator HasSubst.of_constantCoeff_zero' coe_substAlgHom
  constantCoeff_substInvOfIsUnit isUnit_iff_constantCoeff map_subst subst_X subst_comp_subst_apply
  subst_smul subst_substInvOfIsUnit_left subst_substInvOfIsUnit_right mul_le_one₀

include h

lemma IsSeriesGenerator.of_mem : f ∈ B → f.constantCoeff = 0 → f.coeff 1 = 1 →
  IsSeriesGenerator B f := by
  simp_all [coeff]; introv _ _ _
  rw [(id (⟨subst (substInvOfIsUnit x _) ·, _⟩) : (subst x).Surjective).exists] <;>
    simp_all [constantCoeff, map]

lemma IsSeriesGenerator.rescale_mem : rescale a T ∈ B → f ∈ B → rescale a f ∈ B := by
  simp_all; use fun u e g _ ↦ ⟨g.subst u, have := e ▸ constantCoeff_rescale
    by simp_all [constantCoeff, map, rescale_subst]⟩

end GRHLean
end

section
-- module Solutions.GRHLean.Lib.CM.LocalHeight.IsogenyIntegrality
attribute [-instance] _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.QZChar.instNonarchimedeanGroup _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCoeFunValuationSubringForallValueGroup_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instCompactSpaceSubtypeMemSubgroup_solutions _root_.GRHLean.instContinuousConstSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instContinuousConstSMul_solutions _root_.GRHLean.instContinuousSMulGeneralLinearGroupForall_solutions _root_.GRHLean.instFactIsOpenCoeSubgroup_solutions _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteResidueFieldWithZeroMultiplicativeInt_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasExtensionValueGroupComapAlgebraMapValuation_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsAlgebraicRingOfIntegers_solutions _root_.GRHLean.instIsClosedCoeAddSubgroupSelfAdjoint_solutions _root_.GRHLean.instIsClosedCoeSubgroupOfContinuousMul_solutions _root_.GRHLean.instIsDomainPreTilt_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsPrecompleteOfFinite_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNontrivial𝔸f _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSMulDistribClass_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingResidueField_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.instTopologicalSpaceDiscreteUnits _root_.GRHLean.instUniformContinuousConstSMulPadicIntPadicAlgCl_solutions _root_.GRHLean.instUniqueQuotientSingletonSetOfNatUniv_solutions _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p _root_.GRHLean.wittAction
attribute [-simp] _root_.GRHLean.IsClassFunction _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.mem_OC _root_.GRHLean.mv_constantCoeff_eq _root_.GRHLean.norm_fromBlocks _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.smul_algebraMap_eq_algebraMap_smul _root_.GRHLean.smul_natCast' _root_.GRHLean.sphereDensity _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Supporting lemmas (textbook or folklore).

Part of: Local heights and Tate's trick; integrality of CM theta functions and torsion translates
(known result; see Lib.CM.LocalHeight.IntegralParameter).

Part of: Main theorem of complex multiplication for elliptic curves, soft form (known result; see
Lib.CM.FormalGroup.FormalHeight).

This file: Transport of sections and points to a Galois conjugate curve. Sections bounded by the
local height are integral in the formal parameter. Roots-of-unity filter on power series; iterating
an Artin-Schreier relation. Torsion translates and isogeny pull-backs of the CM theta function are
integral series. -/

open _root_.GRHLean.CMLattice _root_.ComplexConjugate _root_.GRHLean.Finset _root_.Finset _root_.GRHLean.IsAIC _root_.IsLocalRing _root_.MvPolynomial _root_.NormedField _root_.GRHLean.PeriodPair _root_.PeriodPair
  _root_.GRHLean.PowerSeries _root_.PowerSeries _root_.Submodule _root_.Valued.integer

variable {d d' : ℕ} {C : CMLattice d} (σ : ℂ ≃+* ℂ) {C' : CMLattice d'}

variable [PrimeSevenModEight d] (C :
  CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p] [Fact d'.Prime]

lemma congruencePart_eq_sum {m} [M : NeZero m] {ζ : ℂ_[d']} (hζ : IsPrimitiveRoot ζ m) r f :
    congruencePart m r f = (m : ℂ_[d'])⁻¹ • ∑ i ∈ range m, (ζ ^ i)⁻¹ ^ r • rescale (ζ ^ i) f := by
  ext; simp [congruencePart, ← mul_assoc, ← sum_mul, ← inv_pow, pow_right_comm, ← mul_pow,
    ← hζ.eq_orderOf ▸ (hζ.isOfFinOrder M.1).pow_eq_pow_iff_modEq]
  split <;> simp [*, ↓geom_sum_eq, hζ.1, mul_pow, pow_right_comm, field, hζ.ne_zero M.1]

end GRHLean
end

section
-- module Solutions.GRHLean.New.Curve.FormalParameter
attribute [-instance] _root_.GRHLean.Data.instFactPrimeG _root_.GRHLean.HCParam.HasLargeGap.instNormedAddCommGroupSubmoduleElemComplexForallSubtypeGeneralLinearGroupMemSubgroupUSignSmoothUDsModule _root_.GRHLean.Lift.instAlgebraWittFqAinf _root_.GRHLean.PadicTest.algebraGenericRing _root_.GRHLean.PadicTest.instAlgebraOCProdRing _root_.GRHLean.PadicTest.instAlgebraOFlatTiltRing _root_.GRHLean.PadicTest.instIsAICR _root_.GRHLean.PadicTest.instIsScalarTowerOCPadicComplexGenericRing _root_.GRHLean.PadicTest.instNontrivialProdRing _root_.GRHLean.Parameters.instHeegD _root_.GRHLean.Parameters.instSMulΦFinPlaceE _root_.GRHLean.Space.instNeZeroNatCoeMonoidWithZeroHomIdealRingOfIntegersAbsNormDifferentIdealInt _root_.GRHLean.addCommGroupH _root_.GRHLean.adeleAlgebra _root_.GRHLean.fintypeLinearHom _root_.GRHLean.instAlgebraAinfCarrierOFlat _root_.GRHLean.instAlgebraAinfOC _root_.GRHLean.instAlgebraAinfOFlat _root_.GRHLean.instAlgebraPointFn _root_.GRHLean.instAlgebraSubtypeMemSubring_solutions _root_.GRHLean.instAlgebraThickening _root_.GRHLean.instCoeFunFunctorForall_solutions _root_.GRHLean.instCoeFunHomFunctorForallObj_solutions _root_.GRHLean.instCoeFunSubfunctorForallSetObj_solutions _root_.GRHLean.instCommRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instDistribMulActionGForall𝔸 _root_.GRHLean.instFactPrimeRingChar_solutions _root_.GRHLean.instFiniteDualNumber_solutions _root_.GRHLean.instFiniteSemidirectProduct_solutions _root_.GRHLean.instFintypeElemFinsuppNatPreimageCoeAddMonoidHomDegreeSingletonSet_solutions _root_.GRHLean.instFlatFromSpecStalk_solutions _root_.GRHLean.instFlatOfIsDomainOfIsBezoutOfIsTorsionFree_solutions _root_.GRHLean.instGeometricallyReducedOfSmooth_solutions _root_.GRHLean.instHasLimitDiscreteOverScheme_solutions _root_.GRHLean.instIsAddHaarMeasureProdVolume_solutions _root_.GRHLean.instIsIsoSchemeLeftOfOver_solutions _root_.GRHLean.instIsLocalRingTrivSqZeroExtLinearMapId_solutions _root_.GRHLean.instIsProperHomSchemeTensorObjOver_solutions _root_.GRHLean.instIsProperLeftSchemeDiscretePUnitOfIsSeparatedHom_solutions _root_.GRHLean.instIsScalarTowerAinfOFlatCarrier _root_.GRHLean.instIsSchemeTheoreticallyDominantOfEffectiveEpiSchemeOfQuasiCompact_solutions _root_.GRHLean.instLocallyCompactSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instModuleHOfCoeffAction _root_.GRHLean.instMulActionQuotientSubgroupQuotientSubtypeMem_solutions _root_.GRHLean.instNeZeroNatFactorial_solutions _root_.GRHLean.instNeZeroStar_solutions _root_.GRHLean.instNonemptyWeylIndex _root_.GRHLean.instNumberFieldAdjoinRoot_solutions _root_.GRHLean.instPolishSpaceMixedSpaceOfNumberField_solutions _root_.GRHLean.instPolishSpaceSubtypeMemAddSubgroupSkewAdjoint_solutions _root_.GRHLean.instSmoothOfRelativeDimensionSndScheme_solutions _root_.GRHLean.instStarRingLocProd _root_.GRHLean.instStarRingResidueField_solutions _root_.GRHLean.instTopologicalSpaceAddMonoidHom_solutions _root_.GRHLean.instTopologicalSpaceComplexPoint _root_.GRHLean.isClosed_skewAdjoint _root_.GRHLean.isProper_pi _root_.GRHLean.not_isUnit_p
attribute [-simp] _root_.GRHLean.IsClassFunction _root_.GRHLean.TwistingData.one_add_val_sub_one_sub _root_.GRHLean.adicFiltration _root_.GRHLean.aeval_radical_charpoly _root_.GRHLean.algebraMap_pow_card_pred_eq_one _root_.GRHLean.circleChar_inv_apply _root_.GRHLean.entryMask _root_.GRHLean.intDiagonal _root_.GRHLean.inverse_star_unit _root_.GRHLean.lowerMask _root_.GRHLean.norm_fromBlocks _root_.GRHLean.piUnits_val_apply_ne_zero _root_.GRHLean.pow_pred_eq_one_iff _root_.GRHLean.relEval _root_.GRHLean.sphereDensity _root_.GRHLean.trivialHecke _root_.GRHLean.twoPowDiagConj
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace GRHLean
open GRHLean

/-! Normal form of theta series at non-split primes. For p inert or ramified in K, a rescaled
product of CM theta functions is integral wherever the couplings of Frobenius powers of a variable
with its partners vanish modulo the prime, and for inert p it is an integral series times one
exponential with unit couplings; this gives both bounds for jet valuations. Denominators of theta
for one CM curve at inert p, led by degree p+1, are known. Related work: Bannai–Kobayashi, Algebraic
theta functions and Eisenstein–Kronecker numbers (arXiv v1, Thm 4.1), 2006; Bannai–Kobayashi–Yasuda,
Radius of convergence of the p-adic sigma function, 2017; Katz, Divisibilities, congruences, and
Cartier duality, 1981.

This file: Jets of products of torsion translates of theta are integral after scaling. Valuations of
coefficients of log theta: only two degrees keep a denominator. Property: series integral on
substitutions killing the Frobenius couplings. Good formal parameter and three-term normal form of
log theta at non-split primes. -/

section

open _root_.GRHLean.PowerSeries _root_.PowerSeries _root_.Algebra _root_.ComplexConjugate _root_.GRHLean.Finset _root_.Finset _root_.IsUltrametricDist _root_.GRHLean.Nat _root_.Nat _root_.Finset.Nat

attribute [local simp] Subring.smul_def add_mem mul_mem derivative_exp

variable {p e Q} [h : Fact (Prime p)]

lemma exists_norm_eq_inv_pow_bounds x t ε J k (hQ : p ^ e = Q + 1) (H : e ≠ 0 ∧ ε ≤ 1 ∧ x + 1 + Q *
  J = p * t + ε + Q * k := by omega) : ∃ a, ‖(x + 1 : ℂ_[p])‖ = (↑p)⁻¹ ^ a ∧ (1 < a → p < x + 1) ∧
  (a = 0 ∨ k ≡ ε + J [MOD p]) ∧ ∀ n ≤ p, n * (a - e) ≤ k + t := by
  obtain ⟨h1, h2, v, _⟩ := h.1.one_lt, le_of_dvd x.succ_pos pow_padicValNat_dvd, dvd_pow_self p H.1
  exact ⟨_, by grind [norm_natCast_eq_inv_pow_padicValNat], h2.trans_lt' ∘ lt_self_pow₀ h1,
    (em' _).imp padicValNat.eq_zero_of_not_dvd fun ⟨u, _⟩ ↦ modEq_of_dvd ⟨u - t + v * (J - k), by
    zify at *; grind⟩, fun n hn ↦ (le_total _ e).elim (tsub_eq_zero_of_le · ▸ bot_le) (by
    grw [hn, mul_le_pow h1.ne']; nlinarith [le_self_pow H.1 p, p.pow_sub_mul_pow ·])⟩

end

open _root_.GRHLean.PowerSeries _root_.PowerSeries _root_.Complex _root_.IsUltrametricDist _root_.ComplexConjugate _root_.GRHLean.Nat _root_.Nat

attribute [-simp] map_smul

attribute [local simp] coeff_X subst_smul subst_sub subst_pow subst_X coeff_derivative
  congruencePart ite_apply ModEq.rfl NeZero.one_le NeZero.ne norm_p_eq_inv pow_eq_one_iff_of_nonneg
  MulChar.map_zero pow_le_one_iff_of_nonneg

attribute [local simp ←] subst_comp_subst_apply Real.rpow_mul_natCast Real.rpow_add_one

/-- First-order Taylor formula for a substitution tangent to the identity: if Z ≡ X modulo
X^{m+1}, then g(Z) ≡ g + g′(0)(Z − X) modulo X^{m+2}. -/
lemma coeff_subst_tangent {p} [Fact p.Prime] {Z : ℂ_[p]⟦X⟧} {m} (h : X ^ (m + 1) ∣ Z - X) k
    (hk : k ≤ m + 1) g : coeff k (subst Z g) = coeff k g + coeff 1 g * coeff k (Z - X) := by
  obtain ⟨W, ⟨⟩⟩ := h.imp fun _ ↦ eq_add_of_sub_eq
  induction k generalizing g <;> rw [g.eq_X_mul_shift_add_const, subst_add, subst_mul] <;> simp_all
    [add_mul, tsub_eq_zero_of_le, mul_assoc, coeff_X_pow_mul', le_of_succ_le, ← C.eq_def]; grind

/-- Let p ≥ 13 if (p/d) ≠ 1. Some T ∈ 𝔬[[φ]], |ϖ| = p^{−ρ_p}, q = p^e > 1, 1/p ≤ |π| < 1 have
T(ϖX) = ϖS, S integral, S(0) = 0, S − S^q ≡ X mod π. If (p/d) ≠ 1, some integral
ψ ≡ u₀X² + u₁S^{p+1} + u₂S^{p+q} mod π (u₀ = 0, u₁ a unit unless p = d = q) gives, for n prime to p,
a unit N and κ, |κ| = p^{(1−(p/d))/2−1/(p−1)}, with (U_yθ)(ϖX) ∈ (exp(κψ)𝔬[[X]])(NX) whenever
ny ∈ Λ.

Normal form of theta series at non-split primes. -/
lemma CMLattice.exists_formal_parameter_oai {d} [PrimeSevenModEight d] (C : CMLattice d) {p : ℕ} [Fact
  p.Prime] [PadicPlace p] : ∃ e ϖ, ∃ (π : valRingCp p) (S E : (valRingCp p)⟦X⟧), (e ≠ 0 ∧ ‖ϖ‖ =
  p ^ (-nonsplitWeight d p) ∧ (↑p)⁻¹ ≤ ‖π.1‖ ∧ ‖π.1‖ < 1 ∧ (seriesToCp S).constantCoeff = 0 ∧
  S - S ^ p ^ e = X + π • E ∧ ∃ T ∈ C.phiSeriesRing, rescale ϖ T = ϖ • seriesToCp S) ∧
  (chiK d p ≠ 1 → 13 ≤ p → ∃ u₀ u₁ u₂ : valRingCp p, ∃ R ψ, ‖π.1‖ = p ^ ((chiK d p - 1) / 2 : ℝ) ∧
  (e = 1 ∧ p = d ∨ e = 2 ∧ u₀ = 0 ∧ ‖u₁.1‖ = 1) ∧ ψ = seriesToCp (u₀ • X ^ 2 + u₁ • S ^ (p + 1) +
  u₂ • S ^ (p + p ^ e) + π • R) ∧ ψ.constantCoeff = 0 ∧ ∀ n, p.Coprime n → ∃ N κ : ℂ_[p],
  (‖N‖ = 1 ∧ ‖κ‖ = p ^ ((1 - chiK d p) / 2 - 1 / (p - 1) : ℝ)) ∧ ∀ y : ℂ, n * y ∈ C.Λ → ∃ V, rescale
  ϖ (taylorVia ιₚ (C.twistedTranslate 1 y C.θ)) = rescale N (expSubst (κ • ψ) * seriesToCp V)) := by
  let a := ite (p = d) (I * √d) p
  obtain ⟨e, s, ha, hq, hs, hρ, h', t, K, he, hπ⟩ : ∃ e s : ℕ, a ∈ quadInt d ∧ primeNorm d p =
    p ^ e ∧ ‖ιₚ a‖ ^ 2 = (↑p)⁻¹ ^ s ∧ nonsplitWeight d p = s / 2 / (primeNorm d p - 1) ∧
    chiK d p = 1 + s - 2 * e ∧ 1 < p ∧ (e = 1 ∧ a = p ∧ s = 2 ∨ a * conj a = primeNorm d p ∧
    Odd p ∧ 2 < p ∧ e = s ∧ (e = 1 ∧ p = d ∨ e = 2)) ∧ e ≠ 0 ∧ ‖ιₚ a‖ < 1
  obtain ⟨rfl, _⟩ | ⟨_, _ | _⟩ := chiK_cases d p <;> [use 1, 1; use 1, 2; use 2, 2] <;> simp [a,
    nonsplitWeight, ← sq, map_sqrt_neg_sq, mul_pow, ← norm_pow, -map_mul, map_mul conj,
    sqrt_neg_mem_quadInt, *, ← ofReal_pow, inv_lt_one_iff₀,
    ← sq_lt_one_iff₀] <;> grind [QuadField.chiK_two, Fact, prime_def, Prime.odd_iff]
  obtain ⟨m, hm⟩ := exists_eq_add_one.2 (pow_pos t.le e)
  have M : NeZero m := ⟨by aesop⟩
  obtain ⟨⟨L, L₂, L0, L1, hθ, dL, nL, hL⟩, pm, ζ, hζ⟩ := C.exists_log_theta, ((coprime_pow_left_iff
    he.bot_lt p m).1 (by simp [*])).norm_natCast_eq_one ℂ_[p],
    @HasEnoughRootsOfUnity.prim ℂ_[p] _ m _
  obtain ⟨nζ, G, g : @IsSeriesGenerator p _ seriesToCp.range X, tX : @seriesToCp p _ _ X = X, l⟩ :=
    (hζ.isOfFinOrder M.1).norm_eq_one, C.isSeriesGenerator_translatedWpDeriv, by
    simp [IsSeriesGenerator, eq_comm], map_X _, hm ▸ le_self_pow he p
  have hi (i : ℤ) := hL (ζ ^ i, _) (mem_normPairClosure_of_pow_eq _ (by simp [*])
    (by simp [*, pow_succ, ← zpow_natCast, zpow_comm ζ i, hζ.zpow_eq_one]))
  have hT@⟨_, _⟩ := G.of_mem (congr($(congruencePart_eq_sum hζ 1 _) ∈ _).ge (G.smul_mem
    (by simp [*]) (sum_mem fun i _ ↦ G.smul_mem (by simp [*]) (hi i).1))) (by simp) (by simp)
  set T := @congruencePart p _ m 1 _
  obtain ⟨Z, Z0, TZ, ZT, hZ⟩ := hT.exists_subst_inverse
  obtain ⟨sZ : HasSubst Z, Z1⟩ := by simpa, by simpa [*] using congr(coeff 1 $TZ)
  have z i := congr(subst (subst Z $(show ζ ^ i • T = rescale (ζ ^ i) T by
    ext; simp +contextual [T, pow_right_comm ζ i, pow_eq_pow_of_modEq (b := 1) _ hζ.1])) Z)
  simp [*, ← rescale_eq_subst] at z
  have R n := congr(coeff (n + 1) $(z 1))
  simp [hζ.pow_eq_one_iff_dvd, pow_succ, hζ.ne_zero, or_iff_not_imp_left] at R
  have hX : ∀ k < m + 1, coeff k (Z - X) = 0
  rintro (_ | _ | k) <;> simp +contextual [not_dvd_of_pos_of_lt, *]
  obtain ⟨hd, hg, ⟨ϖ, τt⟩, wi⟩ := coeff_subst_tangent (X_pow_dvd_iff.2 hX), hZ.1 (G.rescale_mem
    (hL _ (subset_closure ⟨_, ha, rfl⟩)).1 hT.generator_mem), IsAIC.exists_pow_eq m (-coeff (m + 1)
    Z)⁻¹, (g.exists_mul_eq_one (hZ.1 (C.deriv_mem_phiSeriesRing hT.generator_mem))
    (by simp [← coeff_zero_eq_constantCoeff,
    *])).elim fun _ k ↦ inv_unique k.2 ((derivative_subst sZ).symm.trans (by simp [*])) ▸ k.1
  have cZ k hk := by simpa [hX k hk] using hd k (le_of_lt hk)
  have U k := C.one_le_norm_coeff_translatedWp_nonsplit fun f ↦ (fun i ↦
    norm_lt_one_of_eq_mul_add_mul (i p) (v := -coeff p (Z - X) * p) (i 1)
    (by simp [*]; ring) norm_p_lt_one k) ∘ mem_range_seriesToCp.1 ∘ hZ.1
  replace τt : coeff (m + 1) Z = -(ϖ ^ m)⁻¹ := by simp [τt]
  have cg k := (mem_range_seriesToCp.1 hg (m + 1)).eq_of_not_lt (K.elim k fun K k ↦
    C.exists_unit_coeff_degree_le Z0 Z1 hZ.1 ⟨C.5 ha, by simp [*]⟩ K.2.1.pow hg (by simp [*])
    (by simp [*]) fun n h ↦ (hm ▸ h).eq_or_lt.elim (· ▸ k.ne) (by simp +contextual [← cZ _ · T,
    hπ.ne, -subst_rescale_eq_subst_smul, apply_ite, *]))
  simp [eq_sub_of_add_eq (hd _ .refl T).symm, ← sub_eq_add_neg, ← sub_one_mul, mul_assoc, hπ.ne, *,
    norm_sub_eq_max_of_norm_sub_ne_norm_sub _ (ιₚ 0), pow_succ, -subst_rescale_eq_subst_smul,
    hπ.le] at cg
  have nπ := eq_of_div_eq_one (cg fun h _ _ ↦ by
    simp [h] at hm; simpa [*, field] using mt U (·.2 (by omega)))
  rw [nπ, ← norm_pow] at hs hπ
  have ϖ0 : ϖ ≠ 0 := (by simp [·, eq_comm] at hs)
  have E : (ϖ ^ m)⁻¹ • (X - X ^ (m + 1) - ϖ⁻¹ • rescale ϖ Z) ∈ seriesToCp.range
  rw [mem_range_seriesToCp]
  rintro (_ | k) <;> (try obtain ⟨_ | _ | j, ⟨⟩⟩ | _ := em (m ∣ k)) <;> simp [pow_mul,
    pow_succ' ϖ, mul_assoc, ne_of_apply_ne (m ∣ ·), *]
  obtain ⟨b, nb, c⟩ := exists_norm_eq_inv_pow_bounds (m * (j + 2)) 0 1 0 (j + 2) hm
  grw [← mem_range_seriesToCp.1 wi, coeff_derivative, norm_mul, nb, ← mul_assoc, mul_comm]; gcongr
  rw [← sq_le_sq₀, mul_pow, pow_right_comm, ← norm_pow] <;> simp [*, -norm_pow, field, ← pow_mul,
    ← pow_add, pow_le_pow_iff_right₀]; clear * - K t c; grind [ModEq.eq_of_abs_lt,
    PrimeSevenModEight]
  obtain ⟨S, S0, u, -, i⟩ :=
    (g.of_mem (by simpa [*] using (sub_mem (sub_mem g.generator_mem (pow_mem g.generator_mem
    m.succ)) (g.smul_mem hπ.le E))) (by simp [*]) (by simp [*])).exists_subst_inverse
  choose c hc using fun {g} ↦ (@i g).1; have ZS f := by
    simpa [← u, *, -u] using (rescale_eq_subst ϖ f).symm
  refine have nϖ := by rw [← pow_left_inj₀ (n := m * 2), pow_mul,
      ← norm_pow, hs] <;> simp [*, ← mul_assoc]; bound
    ⟨e, ϖ, ⟨_, hπ.le⟩, c g.generator_mem, c E, ⟨he, nϖ, by rw [← sq_le_sq₀, hs] <;> bound, hπ,
    by simp [*], map_injective _ (valRingCp p).subtype_injective (by simp [map, *]), T,
      hT.generator_mem, by simp [← ZS, *]⟩, fun _ p13 ↦ ?_⟩
  obtain ⟨⟨⟩, -, o, -, ⟨⟩, he⟩ := by simpa [translatedWp] using congr(coeff 0 $dL),
    K.resolve_left (by omega)
  let L₁ := L - coeff 2 L • X ^ 2
  have dL : d⁄dX (d⁄dX L₁) = taylorVia ιₚ C.translatedWp
  simp [L₁, *, sq, smul_eq_C_mul]
  obtain ⟨b, v, r⟩ := norm_coeff_le_of_deriv p13 (by omega) hm hs ϖ0 (derivative_subst sZ ▸ mul_mem
    (hZ.1 (dL ▸ taylorVia_translatedWp_mem_phiSeriesRing _)) wi) wi
    (by simp [↓cZ, ↓coeff_derivative, L₁, *]) R τt (fun k _ ↦ (cZ k
    (by omega) L₁).trans (by interval_cases k <;> simp [L₁, *])) (derivative_subst sZ) rfl
  set κ := ϖ ^ _ / _; set ψ := κ⁻¹ • rescale ϖ (congruencePart m (p + 1) L)
  refine Exists.elim ?_ fun w : ‖_‖ ≤ 1 ↦ (⟨⟨coeff 2 ψ, w⟩, ⟨_, b⟩, ⟨_, v⟩, c r, ψ, ?_, ·, by
    symm; simp only [map_add, seriesToCp_smul, *, ↓congruencePart_eq_sum hζ _ (.subst Z
      _), ↓rescale_subst Z0, ← subst_rescale_eq_subst_smul _ sZ, ← coe_substAlgHom sZ, ← map_sum,
      ← congruencePart_eq_sum hζ, ← map_smul]
    ext; simp [*, coe_substAlgHom, ψ, L₁, -ite_smul]; split <;> simp [*], by
    simp [ψ, *], fun n k ↦ have : n ≠ 0 := (by simp [·, t.ne'] at k)
    ⟨(n * m)⁻¹, -(n * m) ^ 2 * κ, cast (by simp [k.norm_natCast_eq_one, *]; rfl) ?_, fun y hy ↦
      (C.rescale_translate_eq_theta_pow_mul
      (δ := ↑(n * m)) ⟨C.5 (by simp [mul_mem]), by simp_rw [map_natCast]; norm_cast⟩ (by simp [*])
      (by simpa [mul_assoc, mul_comm n] using nsmul_mem hy m)).elim fun _ e ↦ ⟨c (g.rescale_mem
      (by simpa [↓mem_range_seriesToCp, apply_ite] using hπ.le) (hZ.1 (mul_mem (pow_mem
      (prod_mem (t := .range m) fun i _ ↦ G.rescale_mem (hi i).1 (hi (-i)).2.1) (n * m * n)) e.1))),
      by simpa [κ, -inv_div, *, ↓subst_rescale_eq_subst_smul, rescale_subst, ψ, sq, ← mul_assoc,
      ← subst_pow, exp_pow_eq_rescale_exp, ← expSubst_sum,
      ← expSubst_add, ↓congruencePart_eq_sum hζ, rescale_rescale, hζ.ne_zero,
      smul_smul, ← cast_smul_eq_nsmul ℂ_[p], mul_comm ϖ] using congr(rescale ϖ (rescale (n * m :
      ℂ_[p])⁻¹ $(e.2)))⟩⟩⟩) <;> obtain ⟨h, ⟨rfl, rfl⟩ | rfl⟩ := eq_tsub_of_add_eq hm.symm, he <;>
    simp only [ψ, congruencePart, coeff_mk, map_smul, coeff_rescale, Subtype.ext_iff] at b ⊢
  simp [a] at nπ hs
  split; simpa [κ, ← hs, nπ, pow_sub₀, ϖ0, pow_succ, h, field, (mod_cast
    o.coprime_two_right.norm_natCast_eq_one _ : ‖(1 + 1 : ℂ_[p])‖ = 1)] using nL
  simp
  have : p < m := by nlinarith only [hm, t]
  rw [ite_eq_right (absurd ·.symm.le_of_lt_add (by omega)), b.antisymm ((U (by simp [hX, this.le])
    ).1.trans _)] <;> simp [← dL, κ, cZ, this, field, ← cast_succ, -cast_add,
    @Coprime.norm_natCast_eq_one p]
  repeat simp [κ, *, -hm]; congr 1; field [sub_eq_zero, t.ne']

end GRHLean
end

theorem solution : type_of% @GRHLean.CMLattice.exists_formal_parameter_oai := @GRHLean.CMLattice.exists_formal_parameter_oai
