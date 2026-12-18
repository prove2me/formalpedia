-- Prove2me | solution 1 for OAI.NumberTheory.Beal.conjecture_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:57:19.435482+00:00
-- url     : https://prove2.me/submissions/22298a63-8f5b-4661-b3a8-2dfd01cce84c

import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Positive.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.LDL
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.FLT.Three
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Curry
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.Northcott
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
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval
import Definitions.hex_6b.hex_8b.Def_OAIQ852BL009
import Definitions.hex_dd.hex_4e.Def_OAIQ852BL011
import Theorems.hex_be.hex_72.Thm_OAI_NumberTheory_Beal_Cyclic_degreeSix_of_global_q852
import Theorems.hex_bd.hex_46.Thm_OAI_NumberTheory_Beal_Cyclic_degreeTwelve_of_global_q852
import Theorems.hex_28.hex_a6.Thm_OAI_NumberTheory_Beal_Cyclic_global_of_spectral_q852
import Theorems.hex_e7.hex_c8.Thm_OAI_NumberTheory_Beal_Cyclic_rationalBounds_q852
import Theorems.hex_b5.hex_87.Thm_OAI_NumberTheory_Beal_Edwards_exclude345_q852
import Theorems.hex_fe.hex_4f.Thm_OAI_NumberTheory_Beal_Klein_Elimination_verified_q852
import Theorems.hex_91.hex_53.Thm_OAI_NumberTheory_Beal_Klein_Initial_candidateGoal_q852
import Theorems.hex_47.hex_0a.Thm_OAI_NumberTheory_Beal_Klein_IsMap_M_q852
import Theorems.hex_b0.hex_4a.Thm_OAI_NumberTheory_Beal_Klein_IsMap_adj_q852
import Theorems.hex_a5.hex_b6.Thm_OAI_NumberTheory_Beal_Klein_IsMap_cross_q852
import Theorems.hex_4c.hex_fb.Thm_OAI_NumberTheory_Beal_Klein_IsMap_g3_q852
import Theorems.hex_d7.hex_7f.Thm_OAI_NumberTheory_Beal_Klein_IsMap_h_q852
import Theorems.hex_c1.hex_60.Thm_OAI_NumberTheory_Beal_Klein_IsMap_mulVec_q852
import Theorems.hex_00.hex_3f.Thm_OAI_NumberTheory_Beal_Klein_IsMap_partials_q852
import Theorems.hex_ae.hex_91.Thm_OAI_NumberTheory_Beal_Klein_IsMap_q_q852
import Theorems.hex_a2.hex_da.Thm_OAI_NumberTheory_Beal_Klein_IsMap_vec_add_q852
import Theorems.hex_d0.hex_ca.Thm_OAI_NumberTheory_Beal_Klein_IsMap_vec_scale_q852
import Theorems.hex_99.hex_84.Thm_OAI_NumberTheory_Beal_Klein_Mat_adj_mul_self_q852
import Theorems.hex_63.hex_21.Thm_OAI_NumberTheory_Beal_Klein_Mat_adj_scale_q852
import Theorems.hex_af.hex_c9.Thm_OAI_NumberTheory_Beal_Klein_Mat_det_mul_q852
import Theorems.hex_a4.hex_35.Thm_OAI_NumberTheory_Beal_Klein_Mat_det_of_vol_q852
import Theorems.hex_41.hex_f6.Thm_OAI_NumberTheory_Beal_Klein_Mat_det_scale_q852
import Theorems.hex_c8.hex_25.Thm_OAI_NumberTheory_Beal_Klein_Mat_mul_adj_self_q852
import Theorems.hex_f9.hex_4c.Thm_OAI_NumberTheory_Beal_Klein_Mat_scale_mulVec_q852
import Theorems.hex_ab.hex_af.Thm_OAI_NumberTheory_Beal_Klein_Mat_scale_scale_q852
import Theorems.hex_da.hex_c4.Thm_OAI_NumberTheory_Beal_Klein_Sieve_boxGoal_q852
import Theorems.hex_11.hex_54.Thm_OAI_NumberTheory_Beal_Klein_Sieve_siftGoal_q852
import Theorems.hex_57.hex_fa.Thm_OAI_NumberTheory_Beal_Klein_Vec_cross_scale_q852
import Theorems.hex_f9.hex_ec.Thm_OAI_NumberTheory_Beal_Klein_Vec_dot_scale_q852
import Theorems.hex_5e.hex_c1.Thm_OAI_NumberTheory_Beal_Klein_Vec_scale_cross_q852
import Theorems.hex_d2.hex_a3.Thm_OAI_NumberTheory_Beal_Klein_Vec_scale_dot_q852
import Theorems.hex_85.hex_15.Thm_OAI_NumberTheory_Beal_Klein_Vec_scale_scale_q852
import Theorems.hex_83.hex_88.Thm_OAI_NumberTheory_Beal_Klein_physicalTheory_q852
import Theorems.hex_5d.hex_2a.Thm_OAI_NumberTheory_Beal_Mordell_exclusion_q852
import Theorems.hex_4a.hex_66.Thm_OAI_NumberTheory_Beal_Pair_exclude_q852
import Theorems.hex_be.hex_37.Thm_OAI_NumberTheory_Beal_PrimitiveSum_bac_q852
import Theorems.hex_09.hex_6d.Thm_OAI_NumberTheory_Beal_PrimitiveSum_cab_q852
import Theorems.hex_e3.hex_5c.Thm_OAI_NumberTheory_Beal_Spectral_inequality_q852
import Theorems.hex_b0.hex_60.Thm_OAI_NumberTheory_Beal_exclude33k_q852

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Shape
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Basic identities for square and hexagon roots.
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

variable (s : Shape) {K L : Type*} [Field K] [Field L]

lemma n_prime : s.n.Prime := by cases s <;> unfold n <;> decide

lemma n_pos : 0 < s.n := s.n_prime.pos

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Valuation
attribute [-instance] _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Real

variable {p : ℕ} {a b c : ℝ}

variable {K : Type*} [NormedField K] {x y : K}

theorem VBound.zero : VBound p (0 : K) a := by
  rw [VBound, norm_zero]
  positivity

theorem VExact.one : VExact p (1 : K) 0 := by simp [VExact]

theorem VBound.of_norm_le (hx : VBound p x a) (h : ‖y‖ ≤ ‖x‖) : VBound p y a :=
  h.trans hx

theorem VExact.bound (hx : VExact p x a) : VBound p x a := le_of_eq hx

theorem VBound.neg (hx : VBound p x a) : VBound p (-x) a := by
  rwa [VBound, norm_neg]

theorem VExact.neg (hx : VExact p x a) : VExact p (-x) a := by
  rwa [VExact, norm_neg]

theorem VBound.add [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y a) : VBound p (x + y) a :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem VBound.sub [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y a) : VBound p (x - y) a := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

variable [hp : Fact p.Prime]

private theorem p_one : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt

private theorem p_pos : 0 < (p : ℝ) := zero_lt_one.trans p_one

theorem VBound.mono (hx : VBound p x a) (h : b ≤ a) : VBound p x b :=
  le_trans hx ((Real.rpow_le_rpow_left_iff p_one).2 (neg_le_neg h))

theorem VBound.add_min [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y b) : VBound p (x + y) (min a b) :=
  (hx.mono (min_le_left ..)).add (hy.mono (min_le_right ..))

theorem VBound.sub_min [IsUltrametricDist K]
    (hx : VBound p x a) (hy : VBound p y b) : VBound p (x - y) (min a b) :=
  (hx.mono (min_le_left ..)).sub (hy.mono (min_le_right ..))

theorem VExact.bound_iff (hx : VExact p x a) : VBound p x b ↔ b ≤ a := by
  rw [VBound, hx, Real.rpow_le_rpow_left_iff p_one, neg_le_neg_iff]

theorem VExact.unique (hx : VExact p x a) (hx' : VExact p x b) : a = b :=
  le_antisymm (hx'.bound_iff.mp hx.bound) (hx.bound_iff.mp hx'.bound)

theorem VExact.norm_lt (hx : VExact p x a) (hy : VBound p y b) (h : a < b) :
    ‖y‖ < ‖x‖ := by
  rw [hx]
  exact lt_of_le_of_lt hy ((Real.rpow_lt_rpow_left_iff p_one).mpr (neg_lt_neg h))

theorem VExact.add_of_lt [IsUltrametricDist K]
    (hx : VExact p x a) (hy : VBound p y b) (h : a < b) : VExact p (x + y) a := by
  have hlt := hx.norm_lt hy h
  rw [VExact, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
    max_eq_left hlt.le, hx]

theorem VExact.ne (hx : VExact p x a) : x ≠ 0 := by
  rw [← norm_pos_iff, hx]
  exact Real.rpow_pos_of_pos p_pos _

theorem VBound.mul (hx : VBound p x a) (hy : VBound p y b) :
    VBound p (x * y) (a + b) := by
  rw [VBound, norm_mul, neg_add, Real.rpow_add p_pos]
  exact mul_le_mul hx hy (norm_nonneg _) (by positivity)

theorem VExact.mul (hx : VExact p x a) (hy : VExact p y b) :
    VExact p (x * y) (a + b) := by
  rw [VExact, norm_mul, neg_add, Real.rpow_add p_pos, hx, hy]

theorem VExact.inv (hx : VExact p x a) : VExact p x⁻¹ (-a) := by
  rw [VExact, norm_inv, hx, ← Real.rpow_neg p_pos.le]

theorem VBound.div (hx : VBound p x a) (hy : VExact p y b) :
    VBound p (x / y) (a - b) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv.bound

theorem VExact.cancel_left (hx : VExact p x a) (h : VBound p (x * y) (a + b)) :
    VBound p y b := by
  simpa only [mul_div_cancel_left₀ _ hx.ne, add_sub_cancel_left] using h.div hx

theorem VExact.pow (hx : VExact p x a) (n : ℕ) : VExact p (x^n) (n*a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact VExact.one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

theorem VExact.log_eq (hx : VExact p x a) : -log ‖x‖ / log p = a := by
  rw [hx, Real.log_rpow p_pos]
  field_simp [(Real.log_pos p_one).ne']

theorem VExact.of_log (hx : x ≠ 0) : VExact p x (-log ‖x‖ / log p) := by
  rw [VExact, Real.rpow_def_of_pos p_pos, neg_div, neg_neg, mul_div_cancel₀ _
    (Real.log_pos p_one).ne', Real.exp_log (norm_pos_iff.mpr hx)]

theorem VExact.exists (hx : x ≠ 0) : ∃ a, VExact p x a :=
  ⟨_, VExact.of_log hx⟩

theorem VExact.of_pow {n : ℕ} (hx : VExact p (x^n) a) (hn : n ≠ 0) :
    VExact p x (a/n) := by
  obtain ⟨b,hb⟩ := VExact.exists (p:=p) (x:=x)
    (fun h => hx.ne (by rw [h, zero_pow hn]))
  rw [hx.unique (hb.pow n), mul_div_cancel_left₀ _ (by exact_mod_cast hn)]
  exact hb

theorem VBound.coe {x : PadicAlgCl p} (h : VBound p x a) :
    VBound p (x : ℂ_[p]) a := by simpa [VBound] using h

theorem VExact.coe {x : PadicAlgCl p} (h : VExact p x a) :
    VExact p (x : ℂ_[p]) a := by simpa [VExact] using h

theorem VExact.padic {x : ℚ_[p]} (hx : x ≠ 0) :
    VExact p (algebraMap ℚ_[p] (PadicAlgCl p) x) x.valuation := by
  rw [VExact, norm_algebraMap', Padic.norm_eq_zpow_neg_valuation hx,
    ← Int.cast_neg, Real.rpow_intCast]

theorem VExact.natCast {n : ℕ} (hn : n ≠ 0) :
    VExact p (n : PadicAlgCl p) (padicValNat p n) := by
  simpa only [map_natCast, Padic.valuation_natCast, Int.cast_natCast] using
    VExact.padic (x := (n : ℚ_[p])) (by exact_mod_cast hn)

theorem VExact.self : VExact p (p : PadicAlgCl p) 1 := by
  simpa only [padicValNat.self hp.out.one_lt, Nat.cast_one] using
    VExact.natCast (p:=p) hp.out.ne_zero

theorem VExact.prime {q : ℕ} (hq : Nat.Prime q) :
    VExact p (q : PadicAlgCl p) (if p = q then 1 else 0) := by
  split
  next h => subst q; exact VExact.self
  next h =>
    have hv : padicValNat p q = 0 := padicValNat.eq_zero_of_not_dvd
      ((Nat.prime_dvd_prime_iff_eq hp.out hq).not.mpr h)
    simpa only [hv, Nat.cast_zero] using VExact.natCast (p:=p) hq.ne_zero

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Algebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {a b c d e f : ℝ}

/-! ## Fixed jet, linear proxy for the derivative -/

theorem VBound.congr {K : Type*} [Norm K] {x y : K} {p : ℕ}
    (hx : VBound p x a) (h : y = x) : VBound p y a := h.symm ▸ hx

namespace Jet

theorem D_zero (j : Jet p) : j.D 0 = 0 := by
  simpa using j.add 0 0

theorem D_one (j : Jet p) : VBound p (j.D 1) 0 := by
  simpa [VBound, PadicComplex.coe_eq] using j.mul 1 1

theorem add_err (j : Jet p) (hx : VBound p x a) (hy : VBound p y a) :
    VBound p (j.D (x + y) - j.D x - j.D y) a :=
  (j.add x y).trans (max_le hx hy)

theorem mul_err (j : Jet p) (hx : VBound p x a) (hy : VBound p y b) :
    VBound p (j.D (x * y) - x * j.D y - y * j.D x) (a + b) := by
  have h := j.mul x y
  rw [← norm_mul] at h
  exact h.trans (hx.mul hy)

theorem proxy (j : Jet p) (hx : VBound p x a) : j.Proxy x (j.D x) a :=
  ⟨hx, by rw [sub_self]; exact VBound.zero⟩

namespace Proxy

variable {j : Jet p} {dx dy : ℂ_[p]}

theorem mono (hx : j.Proxy x dx a) (h : b ≤ a) : j.Proxy x dx b :=
  ⟨hx.val.mono h, hx.err.mono h⟩

theorem zero : j.Proxy 0 0 a :=
  ⟨VBound.zero, by rw [D_zero, sub_zero]; exact VBound.zero⟩

theorem one : j.Proxy 1 0 0 :=
  ⟨VExact.one.bound, by rw [sub_zero]; exact j.D_one⟩

theorem add (hx : j.Proxy x dx a) (hy : j.Proxy y dy a) :
    j.Proxy (x+y) (dx+dy) a := by
  refine ⟨hx.val.add hy.val, ?_⟩
  apply (((j.add_err hx.val hy.val).add hx.err).add hy.err).congr
  ring

theorem neg (hx : j.Proxy x dx a) : j.Proxy (-x) (-dx) a := by
  refine ⟨hx.val.neg, ?_⟩
  have h := j.add_err hx.val.neg hx.val
  rw [neg_add_cancel, D_zero] at h
  apply ((h.add hx.err).neg).congr
  ring

theorem sub (hx : j.Proxy x dx a) (hy : j.Proxy y dy a) :
    j.Proxy (x-y) (dx-dy) a := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hx.add hy.neg

theorem mul (hx : j.Proxy x dx a) (hy : j.Proxy y dy b) :
    j.Proxy (x*y) (x*dy+y*dx) (a+b) := by
  refine ⟨hx.val.mul hy.val, ?_⟩
  apply (((j.mul_err hx.val hy.val).add (hx.val.coe.mul hy.err)).add
    (hx.err.mul hy.val.coe)).congr
  ring

theorem der_iff (hx : j.Proxy x dx a) (h : b ≤ a) :
    VBound p (j.D x) b ↔ VBound p dx b := by
  constructor
  · intro hD
    simpa using hD.sub (hx.err.mono h)
  · intro hd
    simpa using (hx.err.mono h).add hd

theorem pow (hx : j.Proxy x dx a) (n : ℕ) :
    j.Proxy (x^n) (n * (x : ℂ_[p])^(n-1) * dx) (n*a) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, Nat.cast_zero, zero_mul, zero_mul, zero_mul]; exact one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, Nat.cast_succ, add_mul _ _ a, one_mul a, Nat.add_sub_cancel]
    convert ih.mul hx using 1
    all_goals try with_reducible_and_instances rfl
    simp only [PadicComplex.coe_eq, map_pow]
    cases n with
    | zero => simp
    | succ n => rw [pow_succ, Nat.succ_sub_one]; ring

theorem inv (hx : j.Proxy x dx a) (he : VExact p x a) :
    j.Proxy x⁻¹ (-(x : ℂ_[p])⁻¹^2 * dx) (-a) := by
  have hv := he.inv.bound
  refine ⟨hv, ?_⟩
  have h := hx.mul (j.proxy hv)
  rw [mul_inv_cancel₀ he.ne, add_neg_cancel] at h
  apply he.coe.cancel_left
  rw [add_neg_cancel]
  apply ((h.der_iff le_rfl).mp j.D_one).congr
  simp only [PadicComplex.coe_eq, map_inv₀]
  have hne := he.coe.ne
  rw [PadicComplex.coe_eq] at hne
  field_simp
  ring

end Proxy

end Jet

/-! ## Rules for uniform bounds -/

theorem JExact.bound (hx : JExact x a d) : JBound x a d :=
  ⟨hx.val.bound, hx.der⟩

theorem JBound.exact (hx : JBound x a d) (h : VExact p x b) : JExact x b d :=
  ⟨h, hx.der⟩

theorem JBound.mono (hx : JBound x a d) (h : b ≤ a) (h' : e ≤ d) : JBound x b e :=
  ⟨hx.val.mono h, fun j => (hx.der j).mono h'⟩

theorem JExact.mono (hx : JExact x a d) (h : e ≤ d) : JExact x a e :=
  ⟨hx.val, fun j => (hx.der j).mono h⟩

theorem JBound.der_val (hx : JBound x a d) : VBound p x d := by
  let j : Jet p := {
    D := fun x => (x : ℂ_[p])
    add := by
      intro x y
      simp only [PadicComplex.coe_eq, map_add, add_sub_cancel_left, sub_self, norm_zero]
      positivity
    mul := by
      intro x y
      simp only [PadicComplex.coe_eq, map_mul, sub_self, zero_sub, norm_neg, norm_mul,
        norm_algebraMap']
      exact (mul_comm ..).le
  }
  simpa [VBound, j] using hx.der j

theorem JExact.le (hx : JExact x a d) : d ≤ a :=
  hx.val.bound_iff.mp hx.bound.der_val

theorem JBound.zero : JBound (0 : PadicAlgCl p) a d :=
  ⟨VBound.zero, fun j => by rw [j.D_zero]; exact VBound.zero⟩

theorem JExact.one : JExact (1 : PadicAlgCl p) 0 0 :=
  ⟨VExact.one, Jet.D_one⟩

theorem JBound.add (hx : JBound x a d) (hy : JBound y a d) :
    JBound (x+y) a d := by
  refine ⟨hx.val.add hy.val, fun j => ?_⟩
  have h := (j.proxy hx.der_val).add (j.proxy hy.der_val)
  exact (h.der_iff le_rfl).mpr ((hx.der j).add (hy.der j))

theorem JBound.add_min (hx : JBound x a d) (hy : JBound y b e) :
    JBound (x+y) (min a b) (min d e) :=
  (hx.mono (min_le_left ..) (min_le_left ..)).add
    (hy.mono (min_le_right ..) (min_le_right ..))

theorem JBound.neg (hx : JBound x a d) : JBound (-x) a d :=
  ⟨hx.val.neg, fun j =>
    ((j.proxy hx.der_val).neg.der_iff le_rfl).mpr (hx.der j).neg⟩

theorem JExact.neg (hx : JExact x a d) : JExact (-x) a d :=
  hx.bound.neg.exact hx.val.neg

theorem JBound.sub (hx : JBound x a d) (hy : JBound y a d) :
    JBound (x-y) a d := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem JExact.add_of_lt (hx : JExact x a d) (hy : JBound y b e) (h : a < b) :
    JExact (x+y) a (min d e) :=
  (hx.bound.add_min hy).exact (hx.val.add_of_lt hy.val h)

theorem JBound.mul (hx : JBound x a d) (hy : JBound y b e) :
    JBound (x*y) (a+b) (min (a+e) (b+d)) := by
  refine ⟨hx.val.mul hy.val, fun j => ?_⟩
  have h := (j.proxy hx.val).mul (j.proxy hy.der_val)
  exact (h.der_iff (min_le_left ..)).mpr
    ((hx.val.coe.mul (hy.der j)).add_min (hy.val.coe.mul (hx.der j)))

theorem JExact.mul (hx : JExact x a d) (hy : JExact y b e) :
    JExact (x*y) (a+b) (min (a+e) (b+d)) :=
  (hx.bound.mul hy.bound).exact (hx.val.mul hy.val)

theorem JExact.inv (hx : JExact x a d) : JExact x⁻¹ (-a) (d - 2*a) := by
  refine ⟨hx.val.inv, fun j => ?_⟩
  rw [((j.proxy hx.val.bound).inv hx.val).der_iff (by linarith [hx.le])]
  exact (((hx.val.coe.inv.pow 2).neg.bound).mul (hx.der j)).mono (by push_cast <;> linarith)

theorem JBound.div (hx : JBound x a d) (hy : JExact y b e) :
    JBound (x/y) (a-b) (min (a+(e-2*b)) (-b+d)) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hx.mul hy.inv.bound

theorem JBound.mul_loss (hx : JBound x a (a-d)) (hy : JBound y b (b-d)) :
    JBound (x*y) (a+b) (a+b-d) :=
  (hx.mul hy).mono le_rfl (le_min (by linarith) (by linarith))

theorem JBound.div_loss (hx : JBound x a (a-d)) (hy : JExact y b (b-d)) :
    JBound (x/y) (a-b) (a-b-d) :=
  (hx.div hy).mono le_rfl (le_min (by linarith) (by linarith))

theorem JExact.mul_loss (hx : JExact x a (a-d)) (hy : JExact y b (b-d)) :
    JExact (x*y) (a+b) (a+b-d) :=
  (hx.mul hy).mono (le_min (by linarith) (by linarith))

theorem JExact.pow_loss (hx : JExact x a (a-d)) (n : ℕ) :
    JExact (x^n) (n*a) (n*a-d) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact one.mono (by linarith [hx.le])
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul_loss hx

theorem JExact.of_pow {n : ℕ} (hx : JExact (x^n) a (a-d))
    (hn : VExact p (n : PadicAlgCl p) b) : JExact x (a/n) (a/n-d-b) := by
  have hn0 : n ≠ 0 := by exact_mod_cast hn.ne
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have he := hx.val.of_pow hn0
  refine ⟨he, fun j => ?_⟩
  have hf := hn.coe.mul (he.coe.pow (n-1))
  rw [PadicComplex.coe_eq, map_natCast] at hf
  apply hf.cancel_left
  rw [Nat.cast_sub (by omega), Nat.cast_one, sub_mul, mul_div_cancel₀ _ hnR]
  have hproxy := (j.proxy he.bound).pow n
  rw [mul_div_cancel₀ _ hnR] at hproxy
  exact ((hproxy.der_iff hx.le).mp (hx.der j)).mono (by linarith)

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Cast
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime]

theorem JBound.natCast (n : ℕ) : JBound (n : PadicAlgCl p) 0 0 := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact zero
  | succ n ih =>
    rw [Nat.cast_succ]
    exact ih.add JExact.one.bound

theorem JBound.intCast (n : ℤ) : JBound (n : PadicAlgCl p) 0 0 := by
  cases n with
  | ofNat n => simpa using (natCast (p:=p) n)
  | negSucc n => simpa using (natCast (p:=p) (n+1)).neg

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Peel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime] {x y : PadicAlgCl p} {h m w : ℝ}

/-- Keep full precision by not subtracting 1 after powering but using the
known proximity to 1 at the input. -/
theorem Jet.Proxy.pow_sub_one {j : Jet p} {dx : ℂ_[p]}
    (hx : j.Proxy (x - 1) dx h) (hh : 0 ≤ h) (n : ℕ) :
    j.Proxy (x^n - 1) (n * (x : ℂ_[p])^(n-1) * dx) h := by
  have hx' : j.Proxy x dx 0 := by simpa using (hx.mono hh).add one
  induction n with
  | zero => simpa using (zero (j:=j) (a:=h))
  | succ n ih =>
    have h₁ := ih.mul hx'
    rw [add_zero] at h₁
    convert h₁.add hx using 1
    · ring
    · simp only [PadicComplex.coe_eq, map_sub, map_pow, map_one, Nat.cast_succ, Nat.succ_sub_one]
      cases n with
      | zero => simp
      | succ n => rw [pow_succ, Nat.succ_sub_one]; ring

theorem JBound.peel_one {n : ℕ} (hx : JBound (x^n - 1) m (m-1))
    (hn : VExact p (n : PadicAlgCl p) w) (hw : w ≤ 1)
    (hnear : VBound p (x-1) (m-w)) (hm : w < m) :
    JBound (x-1) (m-w) (m-w-1) := by
  have hunit : VExact p x 0 := by
    simpa using VExact.one.add_of_lt hnear (sub_pos.mpr hm)
  refine ⟨hnear, fun j => ?_⟩
  have hproxy := (j.proxy hnear).pow_sub_one (sub_nonneg.mpr hm.le) n
  have hcoeff := hn.coe.mul (hunit.coe.pow (n-1))
  rw [PadicComplex.coe_eq, map_natCast, mul_zero, add_zero] at hcoeff
  apply hcoeff.cancel_left
  rw [show w + (m-w-1) = m-1 by ring]
  exact (hproxy.der_iff (by linarith)).mp (hx.der j)

theorem JBound.peel {n : ℕ} (hx : JBound (x^n - y^n) m (m-1))
    (hy : JExact y 0 (0-1))
    (hn : VExact p (n : PadicAlgCl p) w) (hw : w ≤ 1)
    (hnear : VBound p (x-y) (m-w)) (hm : w < m) :
    JBound (x-y) (m-w) (m-w-1) := by
  have hne := hy.val.ne
  have hz := hx.div_loss (hy.pow_loss n)
  rw [sub_div, div_self (pow_ne_zero n hne), ← div_pow, mul_zero, sub_zero] at hz
  have hnear' := hnear.div hy.val
  rw [sub_div, div_self hne, sub_zero] at hnear'
  have h := (hz.peel_one hn hw hnear' hm).mul_loss hy.bound
  rwa [sub_mul, div_mul_cancel₀ _ hne, one_mul, add_zero] at h

theorem VExact.two : VExact p (2 : PadicAlgCl p) (if p = 2 then 1 else 0) := by
  simpa only [Nat.cast_ofNat] using VExact.prime (p:=p) Nat.prime_two

theorem VExact.two_le (h : VExact p (2 : PadicAlgCl p) w) : w ≤ 1 := by
  rw [h.unique two]
  split <;> norm_num

theorem JExact.two_of (h : VExact p (2 : PadicAlgCl p) w) :
    JExact (2 : PadicAlgCl p) w (w-1) := by
  have hb := JBound.natCast (p:=p) 2
  rw [Nat.cast_ofNat] at hb
  exact (hb.exact h).mono (sub_nonpos.mpr h.two_le)

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_LocalRoot
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

theorem Jet.proxy_nat {p : ℕ} [Fact p.Prime] (j : Jet p) (n : ℕ) : j.Proxy (n : PadicAlgCl p) 0 0 :=
  ⟨(JBound.natCast n).val, by rw [sub_zero]; exact (JBound.natCast n).der j⟩

namespace Cyclic.Shape

variable (s : Shape) (p : ℕ)

theorem wild_nonneg : 0 ≤ s.wild p := by unfold wild; split <;> norm_num

theorem wild_le : s.wild p ≤ 1 := by unfold wild; split <;> norm_num

theorem vd_nonneg : 0 ≤ s.vd p := by
  have := s.wild_nonneg p
  cases s <;> simp [vd] <;> linarith

theorem vd_le : s.vd p ≤ 1 := by
  have := s.wild_le p
  cases s <;> simp [vd] <;> linarith

theorem vf_le (b : Bool) : s.vf p b ≤ s.vd p := by
  unfold vf
  split_ifs <;> linarith [s.vd_nonneg p]

theorem depth_pos (b : Bool) {m : ℝ} (h : s.vd p < m - s.wild p) :
    0 < s.depth p b m := by unfold depth; linarith [s.vf_le p b]

variable [Fact p.Prime]

theorem val_n : VExact p (s.n : PadicAlgCl p) (s.wild p) :=
  VExact.prime s.n_prime

theorem exact_eps (b : Bool) : JExact (ε b : PadicAlgCl p) 0 0 := by
  cases b
  · exact JExact.one.neg
  · exact JExact.one

theorem row_zero {K : Type*} [Field K] (w z : K) : s.row w z 0 = 1 - z := rfl

theorem row_one {K : Type*} [Field K] (w z : K) :
    s.row w z 1 = w + s.vel w * z := by simp [row, vel] <;> ring

variable {s p} {w : PadicAlgCl p}

theorem Root.padicUnit (hw : s.Root w) : VExact p w 0 := by
  have h : VExact p (w ^ s.n) 0 := by
    cases s <;> simp [n] <;> simp [Root, e] at hw
    · rw [show w^2 = -1 by linear_combination hw]
      exact VExact.one.neg
    · rw [show w^3 = 1 by linear_combination (w-1)*hw]
      exact VExact.one
  simpa using h.of_pow s.n_pos.ne'

theorem Root.val_det (hw : s.Root w) : VExact p (s.det w) (s.vd p) := by
  cases s with
  | square =>
    rw [show square.det w = 2*w by simp [det, vel, e, two_mul]]
    have h := VExact.two.mul hw.padicUnit
    rw [add_zero] at h
    exact h
  | hex =>
    have h : VExact p ((hex.det w)^2) (hex.wild p) := by
      have hs : (hex.det w)^2 = -(hex.n : PadicAlgCl p) := by
        simp [Root, det, vel, e, n] at *
        linear_combination 4*hw
      rw [hs]
      exact (hex.val_n p).neg
    simpa [vd] using h.of_pow (by decide)

theorem Root.jet (hw : s.Root w) : JExact w 0 (-s.vd p) := by
  refine ⟨hw.padicUnit, fun j ↦ ?_⟩
  apply hw.val_det.coe.cancel_left
  rw [add_neg_cancel]
  have h₁ := j.proxy hw.padicUnit.bound
  have h₂ := h₁.pow 2
  have h₃ := (j.proxy_nat s.e).mul h₁
  rw [mul_zero] at h₂
  rw [add_zero] at h₃
  have h := (h₂.add h₃).add Jet.Proxy.one
  unfold Root at hw
  rw [hw] at h
  apply ((h.der_iff le_rfl).mp (by rw [j.D_zero]; exact VBound.zero)).congr
  simp [PadicComplex.coe_eq, det, vel]
  ring

theorem Root.jet_vel (hw : s.Root w) : JBound (s.vel w) 0 (-s.vd p) :=
  hw.jet.bound.add ((JBound.natCast s.e).mono le_rfl (neg_nonpos.mpr (s.vd_nonneg p)))

theorem Root.loss (hw : s.Root w) : JExact w 0 (0-1) :=
  hw.jet.mono (by linarith [s.vd_le p])

theorem Root.jet_det (hw : s.Root w) : JExact (s.det w) (s.vd p) (s.vd p - 1) := by
  cases s with
  | square =>
    rw [show square.det w = 2*w by simp [det, vel, e, two_mul]]
    have h := (JExact.two_of VExact.two).mul_loss hw.loss
    rw [add_zero] at h
    exact h
  | hex =>
    apply ((hw.jet.bound.add hw.jet_vel).exact hw.val_det).mono
    simp only [vd]
    linarith [hex.wild_le p]

end Cyclic.Shape
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_LocalNearest
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Finset

variable {p : ℕ} [Fact p.Prime] {s : Shape} {w z x : PadicAlgCl p} {b : Bool}

theorem Root.rotate_pow (hw : s.Root w) : (w^2) ^ s.n = 1 := by
  cases s <;> simp [n, Root, e] at * <;> grind

private theorem sum_geom (hw : s.Root w) (z x : PadicAlgCl p) :
    ∑ i ∈ range s.n, geom s z (x * (w^2)^i) = s.n * z ^ (s.n - 1) := by
  cases s <;> norm_num [geom, n, sum_range_succ, Root, e] at * <;> grind

theorem exact_target (hx : x ^ s.n = ε b) : JExact x 0 (0 - 1) := by
  have h : JExact (x ^ s.n) 0 (0 - 0) := by
    rw [hx, sub_self]
    exact exact_eps p b
  have h' := h.of_pow (s.val_n p)
  rw [zero_div, sub_zero] at h'
  exact h'.mono (by linarith [s.wild_le p])

theorem nearest (hw : s.Root w) (hx : x ^ s.n = ε b)
    {m : ℝ} (hz : JBound (z ^ s.n - ε b) m (m - 1)) (hm : s.wild p < m) :
    ∃ i : ℕ, JBound (z - x * (w^2)^i) (m - s.wild p) (m - s.wild p - 1) := by
  have ht := (exact_eps p b).val.add_of_lt hz.val ((s.wild_nonneg p).trans_lt hm)
  rw [add_sub_cancel] at ht
  have hunit := ht.of_pow s.n_pos.ne'
  rw [zero_div] at hunit
  have hn : (range s.n).Nonempty := ⟨0, mem_range.mpr s.n_pos⟩
  obtain ⟨i, _, hi⟩ := (le_sup'_iff hn).mp
    (hn.norm_sum_le_sup'_norm (fun j ↦ geom s z (x * (w^2)^j)))
  rw [sum_geom hw] at hi
  have hx' : (x * (w^2)^i) ^ s.n = ε b := by
    rw [mul_pow, hx, pow_right_comm, hw.rotate_pow, one_pow, mul_one]
  rw [← hx'] at hz
  refine ⟨i, hz.peel (exact_target hx') (s.val_n p) (s.wild_le p) ?_ hm⟩
  have hv := (s.val_n p).mul (hunit.pow (s.n - 1))
  rw [mul_zero, add_zero] at hv
  apply hv.cancel_left
  rw [add_sub_cancel]
  apply hz.val.of_norm_le
  rw [norm_mul, ← geom_sum₂_mul, norm_mul (∑ _ ∈ _, _)]
  exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Gain
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

open Real Spectral MeasureTheory Set

variable {q : ℝ}

private theorem integral_exp_neg (x a b : ℝ) :
    (∫ t in a..b, x * exp (-t)) = x * (exp (-a) - exp (-b)) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_neg, integral_exp]

/-- Oriented integral comparison: `g` minorizes `f` up to the crossing,
majorizes it afterwards. -/
private theorem up_to_crossing (a b : ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (h₁ : ∀ t ≤ b, g t ≤ f t) (h₂ : ∀ t ≥ b, f t ≤ g t) :
    (∫ t in a..b, g t) ≤ ∫ t in a..b, f t := by
  rcases le_total a b with h | h
  · exact intervalIntegral.integral_mono_on h (hg.intervalIntegrable ..)
      (hf.intervalIntegrable ..) (fun t ht ↦ h₁ t ht.2)
  · rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm b a,
      neg_le_neg_iff]
    exact intervalIntegral.integral_mono_on h (hf.intervalIntegrable ..)
      (hg.intervalIntegrable ..) (fun t ht ↦ h₂ t ht.1)

private theorem integral_min (a : ℝ) {x w : ℝ} (hx : 0 < x) (hw : 0 < w) :
    (log x - log w - a)*w + w - x ≤ ∫ t in a..0, min w (x * exp (-t)) := by
  let b := log x - log w
  have hcross : x * exp (-b) = w := by
    dsimp [b]
    rw [neg_sub, exp_sub, exp_log hx, exp_log hw, mul_div_cancel₀ _ hx.ne']
  let f := fun t ↦ min w (x * exp (-t))
  have hf : Continuous f := by unfold f; fun_prop
  have h₁ := up_to_crossing a b f (fun _ ↦ w) hf continuous_const
    (fun _ ht ↦ le_min le_rfl (hcross.ge.trans (by gcongr))) (fun _ _ ↦ min_le_left ..)
  have h₂ := up_to_crossing 0 b (fun t ↦ x * exp (-t)) f (by fun_prop) hf
    (fun _ _ ↦ min_le_right ..)
    (fun _ ht ↦ le_min ((by gcongr : _ ≤ x * exp (-b)).trans hcross.le) le_rfl)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₁
  rw [integral_exp_neg, mul_sub, hcross, neg_zero, exp_zero, mul_one] at h₂
  change (b - a)*w + w - x ≤ ∫ t in a..0, f t
  linear_combination h₁ + h₂ -
    intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.intervalIntegrable a 0) (hf.intervalIntegrable 0 b)

theorem Credible.zero {F : Flag} (hq : 1 < q) (σ : ℝ)
    (hw : F.w = 0) (hd : F.d ≤ 0)
    {g : ℝ} (hg : g ≤ F.d) :
    Credible F σ q hq g := by
  have hc := F.c_nonneg
  constructor
  · rw [psi_freq, hw, zero_mul, sub_zero]
    have h (t : ℝ) : min 0 (min (2 * F.c * exp (-t) - 0) (F.d * exp (-t))) =
        F.d * exp (-t) := by
      have hn := mul_nonpos_of_nonpos_of_nonneg hd (exp_pos (-t)).le
      rw [sub_zero, min_eq_right (hn.trans (by positivity)), min_eq_right hn]
    simp_rw [h]
    rw [integral_exp_neg, neg_neg, exp_log (zero_lt_one.trans hq), neg_zero, exp_zero,
      mul_comm F.d]
    exact mul_le_mul_of_nonneg_left hg (by linarith)
  · intro h
    exact (ne_of_gt h hw).elim
  · rw [hw]
    positivity
  · rw [hw, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (hg.trans hd)

theorem chosenW_nonneg (q σ c d : ℝ) : 0 ≤ chosenW q σ c d := by
  unfold chosenW; positivity

theorem Credible.chosen {F : Flag} (hq : 1 < q) {σ : ℝ} (hσ : 0 ≤ σ)
    (hw : F.w = chosenW q σ F.c F.d) (hd : 0 ≤ F.d)
    {g : ℝ} (hg : g ≤ Shape.score q σ F.c F.d) :
    Credible F σ q hq g := by
  have hq' : 0 < q := zero_lt_one.trans hq
  change g ≤ 2 * (chosenW q σ F.c F.d - F.c) / (q - 1) at hg
  rw [← hw, le_div_iff₀' (sub_pos.mpr hq)] at hg
  have hc := F.c_nonneg
  rcases hd.eq_or_lt with hd | hd
  · have hw' : F.w = 0 := by simp [hw, chosenW, ← hd]
    exact Credible.zero hq σ hw' hd.ge (by nlinarith)
  have hd' : 0 < 2 * F.c - F.d := by linarith [F.d_le]
  have hw' : 0 < F.w := by rw [hw]; unfold chosenW; positivity
  have hupper : F.w ≤ sqrt q * exp (-σ / 2) * F.c := by
    rw [hw, chosenW, mul_comm (sqrt q)]
    gcongr
    rw [Real.sqrt_le_left hc]
    nlinarith [sq_nonneg (F.c - F.d)]
  constructor
  · apply hg.trans
    have hlog : log F.w =
        -σ / 2 + log q / 2 + (log F.d + log (2 * F.c - F.d)) / 2 := by
      rw [hw, chosenW, log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_exp, log_sqrt hq'.le,
        log_sqrt (by positivity), log_mul hd.ne' hd'.ne']
    rw [psi_split]
    linear_combination integral_min (-log q) hd hw' + integral_min (-log q) hd' hw' +
      2 * F.w * hlog
  · exact fun _ ↦ hσ
  · exact hupper
  · apply hg.trans
    have hlow : (1 / sqrt q) * F.w ≤ F.c := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      exact hupper.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
        (exp_le_one_iff.mpr (by linarith))) hc)
    linear_combination 2 * hlow

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Score
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real

theorem score_scale (q σ c d : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    score q σ (t*c) (t*d) = t * score q σ c d := by
  unfold score
  rw [show t*d * (2*(t*c)-t*d) = t^2 * (d * (2*c-d)) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  ring

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Spectral_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Basic lemmas on spectral input data (`OAI.NumberTheory.Beal.Spectral`).
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Spectral

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter Function
open scoped Matrix

variable {K : Type} [Field K] [NumberField K]

namespace Flag

variable (F : Flag)

section Coords

variable {R : Type*} [CommRing R] (a b : R)

theorem det_cast :
    (F.α 0 : R) * F.β 1 - F.α 1 * F.β 0 = 1 := by
  have h := F.det
  rw [Matrix.det_fin_two] at h
  simpa using congrArg (fun z : ℤ ↦ (z : R)) h

theorem coords (z : Fin 2 → R) (i : Fin 2) :
    z i = F.pivot z * F.α i + F.cross z * F.β i := by
  rw [pivot, cross]
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · linear_combination -z 0 * F.det_cast (R := R)
  · linear_combination -z 1 * F.det_cast (R := R)

end Coords

end Flag

end OAI.NumberTheory.Beal.Spectral
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_LocalWitness
attribute [-instance] _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real Spectral

variable {p : ℕ} [Fact p.Prime]

theorem log_prime_pos (p : ℕ) [Fact p.Prime] : 0 < log p :=
  log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

/-- Given a pivot-valid flag, the pivot controls the matrix-row norm. -/
private theorem norm_pivot (F : Flag) (z : Fin 2 → PadicAlgCl p)
    (h : ‖F.cross z‖ ≤ ‖F.pivot z‖) :
    max ‖z 0‖ ‖z 1‖ = ‖F.pivot z‖ := by
  have aux (x : PadicAlgCl p) (i : ℤ) : ‖x * i‖ ≤ ‖x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (by simpa [VBound] using (JBound.intCast (p:=p) i).val)
  have hh (i) : ‖z i‖ ≤ ‖F.pivot z‖ := by
    conv_lhs => rw [F.coords z i]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (aux ..) ((aux ..).trans h))
  apply le_antisymm (max_le (hh 0) (hh 1))
  rw [Flag.pivot, sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_neg]
  exact max_le_max (aux ..) (aux ..)

variable {s : Shape} {q : ℝ} {w z : PadicAlgCl p} {g a : ℝ}

theorem corr_eq {t b : ℝ} {F : Flag} (hz : VExact p z t)
    (hp : VExact p (F.pivot (s.row w z)) b)
    (hc : VBound p (F.cross (s.row w z)) b) :
    s.corr w z = (b - min 0 t) * log p := by
  have h := hp.log_eq
  have h' := hz.log_eq
  rw [div_eq_iff (log_prime_pos p).ne'] at h h'
  rw [corr, norm_pivot F _ (hc.trans hp.ge)]
  rcases le_total ‖z‖ 1 with hz' | hz'
  · have ht := hz.bound_iff.mp (by simpa [VBound] using hz' : VBound p z 0)
    rw [max_eq_left hz', min_eq_left ht, log_one]
    linear_combination h
  · have ht := (VExact.one (K := PadicAlgCl p) (p:=p)).bound_iff.mp
      (hz.bound.of_norm_le (by simpa using hz'))
    rw [max_eq_right hz', min_eq_right ht]
    linear_combination h - h'

theorem Witness.zero (hq : 1 < q)
    (hcorr : s.corr w z = a * log p) (ha : a ≤ s.vd p)
    (F : Flag) (hp : F.pivot (s.row w z) ≠ 0)
    (hd : g - 2*a ≤ 0) (hs : JBound (F.slope (s.row w z)) 0 (g - 2*a)) :
    s.Witness hq w z g := by
  have hl := log_prime_pos p
  let F' : Flag := { bare F.mat F.det with
    d := (g - 2*a) * log p
    d_le := mul_nonpos_of_nonpos_of_nonneg hd hl.le }
  refine ⟨by rw [hcorr]; gcongr, F', ⟨hp, ?_⟩, ?_, fun h ↦ (lt_irrefl 0 h).elim, ?_⟩
  · change JBound (F.slope _) (0 / _) ((g - 2*a) * _ / _)
    rwa [zero_div, mul_div_cancel_right₀ _ hl.ne']
  · exact Credible.zero hq _ rfl F'.d_le (by rw [hcorr]; dsimp [F']; exact le_of_eq (by ring))
  · intro hn _ _
    have h : s.vd p = 0 := by cases s <;> simp [vd, wild, hn]
    exact ⟨by linarith, fun hg ↦ ⟨rfl, rfl, mul_eq_zero_of_left (by linarith) _⟩⟩

theorem Witness.mark (hq : 1 < q)
    (hcorr : s.corr w z = a * log p) (ha : a ≤ s.vd p)
    (F : Flag) (hp : F.pivot (s.row w z) ≠ 0)
    (hn : F.cross (s.row w z) ≠ 0) (hσ : 0 ≤ s.penalty F)
    {c d : ℝ} (hd : 0 ≤ d) (hc : d ≤ c)
    (hs : JBound (F.slope (s.row w z)) c d)
    (hg : g ≤ 2*a + score q (s.penalty F) c d)
    (b : Bool) (hclose : ‖z ^ s.n - ε b‖ < 1) :
    s.Witness hq w z g := by
  have hl := log_prime_pos p
  let F' : Flag := { F with
    c := log p * c
    d := log p * d
    w := chosenW q (s.penalty F) (log p * c) (log p * d)
    w_nonneg := chosenW_nonneg ..
    c_nonneg := mul_nonneg hl.le (hd.trans hc)
    d_le := by gcongr }
  refine ⟨by rw [hcorr]; gcongr, F', ⟨hp, ?_⟩, ?_, fun _ ↦ hn, ?_⟩
  · change JBound (F.slope _) (_ * c / _) (_ * d / _)
    rwa [mul_div_cancel_left₀ _ hl.ne', mul_div_cancel_left₀ _ hl.ne']
  · apply Credible.chosen hq hσ rfl (mul_nonneg hl.le hd)
    change _ ≤ score q (s.penalty F) (log p * c) (log p * d)
    rw [hcorr, score_scale _ _ _ _ hl.le]
    linear_combination (log p) * hg
  · intro _ h₁ h₂
    exact (hclose.ne (by cases b <;> simpa [ε])).elim

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_Directions
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real Spectral

variable {p : ℕ} [Fact p.Prime]

theorem Content.of_loss {M : PadicAlgCl p} {r δ : ℝ}
    (h : JExact M r (r - 1)) (hr : r ≤ δ) : Content M r δ := by
  refine ⟨h.mono (by linarith), ?_⟩
  exact_mod_cast h.pow_loss 2

theorem Content.rotate {M w : PadicAlgCl p} {r δ : ℝ}
    (h : Content M r δ) (hw : JExact w 0 (0 - 1)) (hr : r ≤ δ) :
    Content (w*M) r δ := by
  constructor
  · have hm := hw.mul h.jet
    rw [zero_add] at hm
    exact hm.mono (le_min (by linarith) (by linarith))
  · rw [mul_pow]
    simpa only [mul_zero, zero_add] using (hw.pow_loss 2).mul_loss h.sq

variable {s : Shape} {w x : PadicAlgCl p} {b : Bool}

theorem HasTarget.step (h : s.HasTarget w x b) (hw : s.Root w) :
    s.HasTarget w (x * w^2) b := by
  obtain ⟨F, M, h⟩ := h
  let F' := bare (F.mat * !![-(s.e : ℤ), 1; -1, 0]) (by rw [Matrix.det_mul, F.det]; simp [Matrix.det_fin_two])
  have ha : F'.α 0 = F.α 0 * -s.e - F.α 1 := by
    simp [F', Flag.α, bare, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hb : F'.α 1 = F.α 0 := by
    simp [F', Flag.α, bare, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨F', w*M, ?_, ?_, ?_, ?_, h.content.rotate hw.loss (s.vf_le p b)⟩
  · rw [mul_pow, h.pow, hw.rotate_pow, mul_one]
  · rw [← h.penalty]
    simp only [penalty, ha, hb]
    push_cast
    ring_nf
  · rw [ha]
    push_cast
    have hr := h.right
    unfold vel at hr
    unfold Root at hw
    linear_combination hw - w * (s.e : PadicAlgCl p) * h.left - w * hr
  · rw [hb]
    unfold vel
    unfold Root at hw
    linear_combination w * h.left + x*w * hw

theorem HasTarget.rotate (h : s.HasTarget w x b) (hw : s.Root w) (i : ℕ) :
    s.HasTarget w (x * (w^2)^i) b := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ, ← mul_assoc]
    exact ih.step hw

private theorem log_four_eq : log 4 = 2 * log 2 := by
  rw [show (4:ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num), two_mul]

private theorem short (hw : s.Root w) : s.HasTarget w 1 true := by
  refine ⟨bare !![0, 1; -1, 0] (by simp [Matrix.det_fin_two]), s.det w,
    by rw [one_pow]; rfl, ?_, ?_, ?_, Content.of_loss hw.jet_det le_rfl⟩
  · cases s <;> norm_num [penalty, Flag.α, bare, weightLog, delta, e]
    · rw [log_sqrt (by norm_num), log_four_eq]
      ring
    · rw [log_div (by norm_num) (by norm_num), log_four_eq, log_sqrt (by norm_num)]
      ring
  · simp [Flag.α, bare]
  · simp [Flag.α, bare, det]

private theorem long_hex (w : PadicAlgCl p) : hex.HasTarget w (-1) false := by
  refine ⟨bare !![2, -1; 1, 0] (by simp [Matrix.det_fin_two]), 1,
    by norm_num [n, ε], ?_, ?_, ?_,
    Content.of_loss (JExact.one.mono (by show (0:ℝ) - 1 ≤ 0; norm_num)) (hex.vd_nonneg p)⟩
  · norm_num [penalty, Flag.α, bare, weightLog, delta, e]
    rw [show (12:ℝ) = 4*3 by norm_num, log_mul (by norm_num) (by norm_num), log_four_eq,
      log_sqrt (by norm_num)]
    ring
  · norm_num [Flag.α, bare]
  · simp [Flag.α, bare, vel, e]

private theorem long_square (hw : square.Root w) : square.HasTarget w w false := by
  have hh := hw
  simp [Root, e] at hh
  refine ⟨bare !![1, -1; 0, 1] (by simp [Matrix.det_fin_two]), 1 - w,
    by simp [n, ε]; linear_combination hh, ?_, ?_, ?_, ?_⟩
  · norm_num [penalty, Flag.α, bare, weightLog, delta, e]
    rw [log_sqrt (by norm_num), log_four_eq]
    ring
  · simp [Flag.α, bare]
  · simp [Flag.α, bare, vel, e]
    linear_combination hh
  · have hs : JExact ((1-w)^2) (square.vd p) (square.vd p - 1) := by
      have hi : (1-w)^2 = -(square.det w) := by
        simp [det, vel, e]; linear_combination hh
      rw [hi]
      exact hw.jet_det.neg
    change Content _ (square.vd p / 2) _
    constructor
    · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), sub_self]
      apply (((JExact.one.mono (by norm_num)).bound).sub hw.loss.bound).exact
      simpa using hs.val.of_pow (by decide)
    · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact hs

theorem exists_target (hw : s.Root w) (b : Bool) : ∃ x, s.HasTarget w x b := by
  cases b
  · cases s
    · exact ⟨_, long_square hw⟩
    · exact ⟨_, long_hex w⟩
  · exact ⟨_, short hw⟩

theorem exists_near_target {z : PadicAlgCl p} (hw : s.Root w)
    {m : ℝ} (hz : JBound (z ^ s.n - ε b) m (m - 1)) (hm : s.wild p < m) :
    ∃ x F M, s.TargetRow w x b F M ∧
      JBound (z - x) (m - s.wild p) (m - s.wild p - 1) := by
  obtain ⟨x, hx⟩ := exists_target hw b
  have hp : x ^ s.n = ε b := by obtain ⟨_, _, ht⟩ := hx; exact ht.pow
  obtain ⟨i, hi⟩ := nearest hw hp hz hm
  obtain ⟨F, M, ht⟩ := hx.rotate hw i
  exact ⟨_, F, M, ht, hi⟩

theorem weightLog_nonneg (s : Shape) (b : Bool) : 0 ≤ s.weightLog b := by
  cases s <;> cases b <;> simp only [weightLog] <;>
    first | exact le_rfl | exact div_nonneg (log_nonneg (by norm_num)) (by norm_num)

end OAI.NumberTheory.Beal.Cyclic.Shape
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_LocalInactive
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Beal

variable {p : ℕ} [Fact p.Prime]

/-- Slope estimate from the jet Wronskian. -/
theorem JBound.of_wronskian {x y : PadicAlgCl p} {b d : ℝ}
    (hx : VExact p x b) (hy : VBound p y b)
    (hd : d ≤ 0)
    (h : ∀ j : Jet p, VBound p (x * j.D y - y * j.D x) (2*b+d)) :
    JBound (y / x) 0 d := by
  rw [div_eq_mul_inv]
  refine ⟨by simpa using hy.mul hx.inv.bound, fun j ↦ ?_⟩
  have hh := (j.proxy hy).mul ((j.proxy hx.bound).inv hx)
  rw [add_neg_cancel] at hh
  rw [hh.der_iff hd]
  have hf := (hx.coe.inv.pow 2).bound.mul (h j)
  rw [Nat.cast_ofNat, mul_neg, neg_add_cancel_left] at hf
  apply hf.congr
  simp only [PadicComplex.coe_eq, map_inv₀]
  have hne := hx.coe.ne
  rw [PadicComplex.coe_eq] at hne
  field_simp
  ring

namespace Cyclic.Shape

open Spectral

variable {s : Shape} {w z : PadicAlgCl p} {t D g : ℝ}

private theorem wronskian (hw : s.Root w)
    (hz : JExact z t (t - D))
    (hg : g ≤ -s.vd p) (hg' : g ≤ s.vd p - D + |t|)
    (j : Jet p) :
    VBound p (s.row w z 0 * j.D (s.row w z 1) -
      s.row w z 1 * j.D (s.row w z 0)) (2 * min 0 t + g) := by
  rw [row_zero, row_one]
  have hn := s.vd_nonneg p
  have hmin := min_le_left 0 t
  have hmin' := min_le_right 0 t
  have hwlock : j.Proxy w 0 (-s.vd p) :=
    ⟨hw.jet.bound.der_val, by rw [sub_zero]; exact hw.jet.der j⟩
  have hvlock : j.Proxy (s.vel w) 0 (-s.vd p) :=
    ⟨hw.jet_vel.der_val, by rw [sub_zero]; exact hw.jet_vel.der j⟩
  have hz' := j.proxy hz.val.bound
  have hx := (Jet.Proxy.one.mono hmin).sub (hz'.mono hmin')
  have hy := (hwlock.mono (show -s.vd p + min 0 t ≤ _ by linarith)).add
    (hvlock.mul (hz'.mono hmin'))
  have herr := (hx.val.coe.mul hy.err).sub_min (hy.val.coe.mul hx.err)
  have hmain := hw.val_det.coe.bound.mul (hz.der j)
  apply ((herr.mono (show 2 * min 0 t + g ≤ _ from le_min (by linarith) (by linarith))).add
    (hmain.mono ?_)).congr
  · simp only [det, PadicComplex.coe_eq, map_sub, map_add, map_mul, map_one]
    ring
  · rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at hg'
      linarith
    · rw [abs_of_nonpos h] at hg'
      linarith

private theorem row_depth (hw : s.Root w) (hz : VExact p z t) (hne : z ^ s.n ≠ 1) :
    ∃ b : ℝ, min 0 t ≤ b ∧ b - min 0 t ≤ s.vd p ∧
      VBound p (s.row w z 0) b ∧ VBound p (s.row w z 1) b ∧
      (VExact p (s.row w z 0) b ∨ VExact p (s.row w z 1) b) := by
  rw [row_zero, row_one]
  have hw' := hw.jet.val.bound
  have hv := hw.jet_vel.val
  have h₀ := VExact.one.bound.sub_min hz.bound
  have h₁ := hw'.add_min (hv.mul hz.bound)
  rw [zero_add] at h₁
  have hx : 1 - z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hne)
  obtain ⟨b, hb, hb₀, hb₁, he⟩ : ∃ b, min 0 t ≤ b ∧
      VBound p (1-z) b ∧ VBound p (w + s.vel w * z) b ∧
      (VExact p (1-z) b ∨ VExact p (w + s.vel w * z) b) := by
    rcases le_total ‖w + s.vel w * z‖ ‖1-z‖ with h | h
    · obtain ⟨b, hb⟩ := VExact.exists (p:=p) hx
      exact ⟨b, hb.bound_iff.mp h₀, hb.bound, hb.bound.of_norm_le h, Or.inl hb⟩
    · obtain ⟨b, hb⟩ := VExact.exists (p:=p)
        (norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_le h))
      exact ⟨b, hb.bound_iff.mp h₁, hb.bound.of_norm_le h, hb.bound, Or.inr hb⟩
  refine ⟨b, hb, ?_, hb₀, hb₁, he⟩
  rw [sub_le_iff_le_add, add_min, add_zero, le_min_iff]
  constructor
  · rw [← hw.val_det.bound_iff]
    have h := hv.mul hb₀
    rw [zero_add] at h
    exact (hb₁.add h).congr (by unfold det; ring)
  · rw [← (hw.val_det.mul hz).bound_iff]
    have h := hw'.mul hb₀
    rw [zero_add] at h
    exact (hb₁.sub h).congr (by unfold det; ring)

private theorem inactive_aux {q : ℝ} (hq : 1 < q) (hw : s.Root w)
    (hz : JExact z t (t - D)) (hne : z ^ s.n ≠ 1)
    (hg : g ≤ -s.vd p) (hg' : g ≤ s.vd p - D + |t|) :
    s.Witness hq w z g := by
  obtain ⟨b, blo, bhi, hx, hy, he⟩ := row_depth hw hz.val hne
  have hd : g - 2*(b - min 0 t) ≤ 0 := by linarith [s.vd_nonneg p]
  have h (j : Jet p) := (wronskian hw hz hg hg' j).mono
    (show 2*b + (g - 2*(b - min 0 t)) ≤ _ by linarith)
  rcases he with he | he
  · let F := bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
    have hp : F.pivot (s.row w z) = s.row w z 0 := by simp [F, bare, Flag.pivot, Flag.β]
    have hc : F.cross (s.row w z) = s.row w z 1 := by simp [F, bare, Flag.cross, Flag.α]
    have he' : VExact p (F.pivot (s.row w z)) b := by rwa [hp]
    apply Witness.zero hq (corr_eq hz.val he' (by rwa [hc])) bhi F he'.ne hd
    rw [Flag.slope, hc, hp]
    exact JBound.of_wronskian he hy hd h
  · let F := bare !![0, 1; -1, 0] (by simp [Matrix.det_fin_two])
    have hp : F.pivot (s.row w z) = s.row w z 1 := by simp [F, bare, Flag.pivot, Flag.β]
    have hc : F.cross (s.row w z) = -(s.row w z 0) := by simp [F, bare, Flag.cross, Flag.α]
    have he' : VExact p (F.pivot (s.row w z)) b := by rwa [hp]
    apply Witness.zero hq (corr_eq hz.val he' (by rw [hc]; exact hx.neg)) bhi F he'.ne hd
    rw [Flag.slope, hc, hp, neg_div]
    exact (JBound.of_wronskian he hx hd (fun j ↦ by simpa using (h j).neg)).neg

theorem witness_inactive {q m : ℝ} (hq : 1 < q) (hw : s.Root w) (hne : z ^ s.n ≠ 1)
    (hz : JExact (z ^ s.n) m (m - D))
    (hg : g ≤ min (-s.vd p) (s.vd p - s.wild p - D + |m| / s.n)) :
    s.Witness hq w z g := by
  have h := hz.of_pow (s.val_n p)
  rw [sub_sub] at h
  obtain ⟨hg, hg'⟩ := le_min_iff.mp hg
  apply inactive_aux hq hw h hne hg
  rw [abs_div, Nat.abs_cast]
  linarith

end Cyclic.Shape
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cyclic_LocalEstimate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

namespace Shape

open Real Spectral

variable {p : ℕ} [Fact p.Prime] {s : Shape} {b : Bool}
  {w x z M : PadicAlgCl p} {F : Flag}

namespace TargetRow

theorem cross_eq (h : s.TargetRow w x b F M) (z : PadicAlgCl p) :
    M * F.cross (s.row w z) = s.det w * (z - x) := by
  rw [Flag.cross, row_zero, row_one, det, mul_sub, ← mul_assoc, ← mul_assoc M,
    ← h.left, ← h.right]
  ring

theorem pivot_err (h : s.TargetRow w x b F M) (hw : s.Root w)
    {t : ℝ} (hz : JBound (z - x) t (t - 1)) :
    JBound (F.pivot (s.row w z) - M) t (t - 1) := by
  have he : F.pivot (s.row w z) - M =
      (z - x) * (-(F.β 1 : PadicAlgCl p) - s.vel w * F.β 0) := by
    rw [Flag.pivot, row_zero, row_one]
    linear_combination (F.β 1 : PadicAlgCl p)*h.left - (F.β 0 : PadicAlgCl p)*h.right +
      M * F.det_cast (R := PadicAlgCl p)
  have hi (i) : JBound (F.β i : PadicAlgCl p) 0 (0 - 1) :=
    (JBound.intCast _).mono le_rfl (by norm_num)
  have hv : JBound (s.vel w) 0 (0 - 1) :=
    hw.jet_vel.mono le_rfl (by linarith [s.vd_le p])
  have hr := hv.mul_loss (hi 0)
  rw [add_zero] at hr
  rw [he]
  simpa only [add_zero] using hz.mul_loss ((hi 1).neg.sub hr)

private theorem denom {P : PadicAlgCl p} {t r δ : ℝ}
    (h : Content M r δ) (he : JBound (P - M) t (t - 1)) (hr : r ≤ δ) (ht : δ < t) :
    JExact (M * P) (2*r) (2*r - 1) := by
  rw [show M * P = M^2 + M * (P - M) by ring]
  exact (h.sq.add_of_lt (h.jet.bound.mul he) (by linarith)).mono
    (le_min le_rfl (le_min (by linarith) (by linarith)))

theorem slope (h : s.TargetRow w x b F M) (hw : s.Root w)
    {m : ℝ} (hz : JBound (z - x) (m - s.wild p) (m - s.wild p - 1))
    (ht : s.vd p < m - s.wild p) :
    JBound (F.slope (s.row w z)) (s.depth p b m) (s.depth p b m - 1) := by
  have hd := denom h.content (h.pivot_err hw hz) (s.vf_le p b) ht
  rw [Flag.slope, ← mul_div_mul_left _ _ h.content.jet.val.ne, h.cross_eq, mul_comm (s.det w)]
  exact (hz.mul_loss hw.jet_det.bound).div_loss hd

end TargetRow

private theorem active_slope (hw : s.Root w)
    {m : ℝ} (hz : JBound (z ^ s.n - ε b) m (m - 1))
    (ht : s.vd p < m - s.wild p) (hne : z ^ s.n ≠ ε b) :
    s.corr w z = s.vf p b * log p ∧ ‖z ^ s.n - ε b‖ < 1 ∧
    ∃ F : Flag, s.penalty F = s.weightLog b ∧
      F.pivot (s.row w z) ≠ 0 ∧ F.cross (s.row w z) ≠ 0 ∧
      JBound (F.slope (s.row w z)) (s.depth p b m) (s.depth p b m - 1) := by
  have ht' := (s.vd_nonneg p).trans_lt ht
  obtain ⟨x', F', M', h, hx⟩ := exists_near_target hw hz (sub_pos.mp ht')
  have hs := h.slope hw hx ht
  have hp := h.content.jet.val.add_of_lt (h.pivot_err hw hx).val ((s.vf_le p b).trans_lt ht)
  have hu := (exact_target h.pow).val.add_of_lt hx.val ht'
  rw [add_sub_cancel] at hp hu
  refine ⟨?_, ?_, F', h.penalty, hp.ne, ?_, hs⟩
  · have hc := (hs.val.mono (s.depth_pos p b ht).le).mul hp.bound
    rw [Flag.slope, div_mul_cancel₀ _ hp.ne, zero_add] at hc
    simpa using corr_eq hu hp hc
  · simpa using VExact.one.norm_lt hz.val (by linarith [s.wild_nonneg p])
  · intro he
    have he' := h.cross_eq z
    rw [he, mul_zero] at he'
    exact (mul_ne_zero hw.val_det.ne (sub_ne_zero.mpr (by rintro rfl; exact hne h.pow))) he'.symm

end Shape

open Shape

theorem localBridge : LocalBridge := by
  intro s p q hq w z t g hw he _ h₁ h₂ h
  subst t
  change s.Witness hq w z g
  have hn (b : Bool) : z ^ s.n ≠ ε b := by cases b <;> assumption
  cases h with
  | inactive hz _ hg => exact witness_inactive hq hw h₁ hz hg
  | active b c d hz ht hc hd hd₀ hdc hg =>
    obtain ⟨hcorr, hcl, F, hσ, hp, hne, hs⟩ := active_slope hw hz ht (hn b)
    rw [← hσ] at hg
    exact Witness.mark hq hcorr (s.vf_le p.val b) F hp hne
      (hσ.ge.trans' (s.weightLog_nonneg b)) hd₀ hdc (hs.mono hc hd) hg b hcl
  | light b hz ht hg =>
    obtain ⟨hcorr, _, F, _, hp, _, hs⟩ := active_slope hw hz ht (hn b)
    rw [← sub_le_iff_le_add', le_min_iff] at hg
    exact Witness.zero hq hcorr (s.vf_le p.val b) F hp hg.1
      (hs.mono (s.depth_pos p.val b ht).le hg.2)

end OAI.NumberTheory.Beal.Cyclic
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Eisenstein_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Eisenstein integers

Realized as `QuadraticAlgebra ℤ (-1) (-1)`, for elementary descents.
We supply a Euclidean domain structure (in particular PID, UFD)
and describe the units. Compare the Gaussian instance and the more general
number field PID results in Mathlib.
-/

section

namespace OAI.NumberTheory.Beal

namespace Eisenstein

open QuadraticAlgebra

variable {z : Eisenstein}

theorem sqrtm3_norm : sqrtm3.norm = 3 := by decide
theorem omega_cube : (ω : Eisenstein) ^ 3 = 1 := by decide

theorem isUnit_iff : IsUnit z ↔ z.norm = 1 := by
  rw [isUnit_iff_norm_isUnit, Int.isUnit_iff]
  have := norm_nonneg z
  omega

theorem unit_cases (hz : IsUnit z) :
    z = 1 ∨ z = -1 ∨ z = ω ∨ z = -ω ∨ z = ω ^ 2 ∨ z = -ω ^ 2 := by
  rcases z with ⟨x,y⟩
  rw [isUnit_iff, norm_def] at hz
  change x*x + -1*x*y - -1*y*y = 1 at hz
  have hx : -1 ≤ x ∧ x ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (x-y), sq_nonneg y, sq_nonneg x]
  have hy : -1 ≤ y ∧ y ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (x-y), sq_nonneg y, sq_nonneg x]
  obtain ⟨lx, ux⟩ := hx
  obtain ⟨ly, uy⟩ := hy
  interval_cases x <;> interval_cases y <;> revert hz <;> decide

theorem unit_cube (hz : IsUnit z) : z ^ 3 = 1 ∨ z ^ 3 = -1 := by
  rcases unit_cases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end Eisenstein
end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Beal_Eisenstein_Descent334
attribute [-instance] _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An elementary descent for the (3,3,4) case

The trick (for `3 ∣ z` in `x^3+y^3=z^4`) is to descend on primitive pairs `X,Y`
whose sum is a square and product has shape `±4^k * 243 * b^8`.

* Orient so `3 ∤ X`. Then `X = 4^j * a^8`, sign fixed by squares mod 3.
* Looking mod 32 forces the sum odd and `8 ∤ X`. Hence `j ≤ 1`.
* Factor `-Y` as `(r+w)(r-w)` where `r^2 = X` and `w^2 = X+Y`.
  Divide both factors by 2 if both even.
  This produces a new primitive pair with square sum and **strictly**
  smaller absolute product of the same shape.
-/

namespace OAI.NumberTheory.Beal.Eisenstein.Descent334

private theorem two : Prime (2:ℤ) := Int.prime_ofNat_iff.mpr Nat.prime_two
private theorem three : Prime (3:ℤ) := Int.prime_ofNat_iff.mpr Nat.prime_three

variable {x y c : ℤ}

private theorem cop_other {p : ℤ} (hp : Prime p) (hc : IsCoprime x y)
    (hn : ¬IsCoprime p x) : IsCoprime p y := by
  rw [hp.coprime_iff_not_dvd, not_not] at hn
  exact hc.of_isCoprime_of_dvd_left hn

private theorem Shape.dvd (h : Shape c x) : c ∣ x := by
  obtain ⟨_,_,h⟩ := h
  exact h.dvd_iff_dvd_right.mpr (dvd_mul_of_dvd_right (dvd_mul_right ..) _)

private theorem Shape.neg (h : Shape c x) : Shape c (-x) := by
  obtain ⟨k,t,h⟩ := h
  exact ⟨k,t,(Int.associated_iff_natAbs.mpr (Int.natAbs_neg _)).trans h⟩

private theorem Shape.divFour (h : Shape 243 (4*x)) : Shape 243 x := by
  obtain ⟨_|k,t,h⟩ := h
  · rw [pow_zero, one_mul] at h
    have hd : (2:ℤ) ∣ 243 * t^8 := h.dvd_iff_dvd_right.mp (by omega)
    obtain ⟨b,rfl⟩ := two.dvd_of_dvd_pow ((two.dvd_or_dvd hd).resolve_left (by decide))
    rw [show 243 * (2*b)^8 = 4*(4^3 * (243*b^8)) by ring] at h
    exact ⟨3,b,h.of_mul_left (Associated.refl _) (by decide)⟩
  · rw [pow_succ', mul_assoc] at h
    exact ⟨k,t,h.of_mul_left (Associated.refl _) (by decide)⟩

private theorem Shape.mul_const (h : Shape 1 y) : Shape c (c*y) := by
  obtain ⟨k,t,h⟩ := h
  refine ⟨k,t,?_⟩
  rw [mul_left_comm]
  rw [one_mul] at h
  exact h.mul_left _

private theorem Shape.splitRight (hc : IsCoprime x y) (ho : IsCoprime 2 x)
    {k : ℕ} {t : ℤ} (h : Associated (x*y) (4^k * t^8)) :
    Shape 1 x ∧ Shape 1 y := by
  have hc' : IsCoprime (4^k) x := by
    rw [show (4:ℤ) = 2^2 by decide]
    exact ho.pow_left.pow_left
  obtain ⟨b,rfl⟩ := hc'.dvd_of_dvd_mul_left (h.dvd_iff_dvd_right.mpr (dvd_mul_right ..))
  rw [mul_left_comm] at h
  have hs := (h.of_mul_left (Associated.refl _) (pow_ne_zero _ (by decide))).symm
  have hc'' := hc.of_mul_right_right
  obtain ⟨s,hsx⟩ := exists_associated_pow_of_associated_pow_mul hc'' hs
  rw [mul_comm x] at hs
  obtain ⟨v,hvb⟩ := exists_associated_pow_of_associated_pow_mul hc''.symm hs
  exact ⟨⟨0,s,by simpa using hsx.symm⟩, ⟨k,v,by rw [one_mul]; exact hvb.symm.mul_left _⟩⟩

private theorem Shape.split (hc : IsCoprime x y) (hx : IsCoprime 3 x)
    (h : Shape 243 (x*y)) : Shape 1 x ∧ Shape 243 y := by
  have hx' : IsCoprime 243 x := by
    rw [show (243:ℤ) = 3^5 by decide]
    exact hx.pow_left
  obtain ⟨b,rfl⟩ := hx'.dvd_of_dvd_mul_left h.dvd
  obtain ⟨k,t,h⟩ := h
  rw [mul_left_comm, mul_left_comm (4^k)] at h
  have h' := h.of_mul_left (Associated.refl _) (by decide)
  have hc' := hc.of_mul_right_right
  obtain ⟨h1,h2⟩ : Shape 1 x ∧ Shape 1 b := by
    by_cases ho : IsCoprime 2 x
    · exact Shape.splitRight hc' ho h'
    rw [mul_comm x] at h'
    exact (Shape.splitRight hc'.symm (cop_other two hc' ho) h').symm
  exact ⟨h1,h2.mul_const⟩

private theorem Shape.small (h : Shape c x) (h8 : ¬8 ∣ x) :
    ∃ d t : ℤ, t%2 = 1 ∧ (d=1 ∨ d=4) ∧ Associated x (d * (c * t^8)) := by
  obtain ⟨k,t,h⟩ := h
  rw [h.dvd_iff_dvd_right] at h8
  refine ⟨_,t,?_,?_,h⟩
  · by_contra hn
    obtain ⟨u,rfl⟩ : 2 ∣ t := by omega
    exact h8 ⟨4^k*(c*(32*u^8)), by ring⟩
  · match k with
    | 0 | 1 => decide
    | k+2 => exact (h8 ⟨2*4^k*(c*t^8), by ring⟩).elim

private theorem powMod (x m : ℤ) (n : ℕ) : x^n % m = (x%m)^n % m :=
  Int.ModEq.pow n (Int.emod_emod x m).symm

private theorem odd_eighth (ho : x%2 = 1) : x^8%32 = 1 := by
  rw [powMod]
  have h0 := Int.emod_nonneg x (by decide : (32:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 32)
  have hh : x%32%2 = 1 := by omega
  generalize x%32 = r at h0 h1 hh ⊢
  interval_cases r <;> revert hh <;> decide

private theorem Shape.mod32 (h : Shape c x) (ho : x%2 = 1) :
    x%32 = c%32 ∨ x%32 = (-c)%32 := by
  obtain ⟨_,t,ht,rfl|rfl,h⟩ := h.small (by omega)
  · rw [one_mul, Int.associated_iff_natAbs, Int.natAbs_eq_natAbs_iff] at h
    rcases h with rfl|rfl
    · left; rw [Int.mul_emod,odd_eighth ht,mul_one,Int.emod_emod]
    · right; rw [← neg_mul,Int.mul_emod,odd_eighth ht,mul_one,Int.emod_emod]
  · have : 4 ∣ x := h.dvd_iff_dvd_right.mpr (dvd_mul_right ..)
    omega

variable {w : ℤ}

private theorem not_both_odd (hx : Shape 1 x) (hy : Shape 243 y) (hs : x+y = w^2)
    (hxo : x%2 = 1) (hyo : y%2 = 1) : False := by
  have h := congrArg (·%32) hs
  rw [Int.add_emod, powMod] at h
  have check : ∀ r : Fin 32,
      let s := (r.val : ℤ)^2%32
      20 ≠ s ∧ 14 ≠ s ∧ 18 ≠ s ∧ 12 ≠ s := by decide
  let r : Fin 32 := ⟨(w%32).toNat, by omega⟩
  specialize check r
  have hr : (r.val : ℤ) = w%32 := Int.toNat_of_nonneg (by omega)
  rw [hr] at check
  rcases hx.mod32 hxo with h1 | h1 <;> rcases hy.mod32 hyo with h2|h2 <;>
    rw [h1,h2] at h
  · exact check.1 h
  · exact check.2.1 h
  · exact check.2.2.1 h
  · exact check.2.2.2 h

private theorem odd_or (hc : IsCoprime x y) : x%2 = 1 ∨ y%2 = 1 := by
  by_cases hd : IsCoprime 2 x
  · rw [two.coprime_iff_not_dvd] at hd; omega
  · have hd' := cop_other two hc hd
    rw [two.coprime_iff_not_dvd] at hd'; omega

theorem sq_three (w : ℤ) : w^2%3 = 0 ∨ w^2%3 = 1 := by
  rw [powMod]
  have h0 := Int.emod_nonneg w (by decide : (3:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos w (by decide : (0:ℤ) < 3)
  generalize w%3 = r at h0 h1 ⊢
  interval_cases r <;> decide

private theorem sq_eight (w : ℤ) : w^2%8 = 0 ∨ w^2%8 = 1 ∨ w^2%8 = 4 := by
  rw [powMod]
  have h0 := Int.emod_nonneg w (by decide : (8:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos w (by decide : (0:ℤ) < 8)
  generalize w%8 = r at h0 h1 ⊢
  interval_cases r <;> decide

private theorem classify (hc : IsCoprime x y) (hs : x+y = w^2)
    (hx3 : IsCoprime 3 x) (hx : Shape 1 x) (hy : Shape 243 y) :
    w%2 = 1 ∧ ∃ t : ℤ, t%2 = 1 ∧ (x = t^8 ∨ x = 4 * t^8) := by
  have ho := odd_or hc
  constructor
  · have hn := not_both_odd hx hy hs
    have hw : ¬ 2 ∣ w^2 := by
      intro hd
      exact hn (by omega) (by omega)
    rw [two.dvd_pow_iff_dvd (by decide)] at hw
    omega
  have h8 : ¬8 ∣ x := by
    intro hd
    have hy' := hy.mod32 (by omega)
    have hw := sq_eight w
    omega
  obtain ⟨d,t,ht,hd,ha⟩ := hx.small h8
  rw [one_mul, Int.associated_iff_natAbs, Int.natAbs_eq_natAbs_iff] at ha
  refine ⟨t,ht,?_⟩
  have hx' : x%3 = 1 := by
    rw [three.coprime_iff_not_dvd] at hx3
    have hd' : 3 ∣ y := dvd_trans (by decide) hy.dvd
    have hw := sq_three w
    omega
  have h4 := sq_three (t^4)
  rw [← pow_mul] at h4
  change t^8%3 = 0 ∨ t^8%3 = 1 at h4
  rcases hd with rfl|rfl <;> omega

private theorem Pair.swap (h : Pair x y) : Pair y x := by
  constructor
  · rw [mul_comm]; exact h.ne
  · rw [add_comm,mul_comm]; exact h.cop
  · rw [mul_comm]; exact h.shape
  · simpa [add_comm] using h.sum_sq

private theorem Pair.coprime (h : Pair x y) : IsCoprime x y := by
  have h' : IsCoprime x (y+x*1) := by simpa [add_comm] using h.cop.of_mul_right_left.symm
  exact h'.of_add_mul_left_right

private theorem smaller_oriented (h : Pair x y) (h3 : IsCoprime 3 x) :
    ∃ a b : ℤ, (a*b).natAbs < (x*y).natAbs ∧ Pair a b := by
  obtain ⟨w,hs⟩ := h.sum_sq
  have hc := h.coprime
  have hx0 := left_ne_zero_of_mul h.ne
  have hy0 := right_ne_zero_of_mul h.ne
  obtain ⟨hx,hy⟩ := Shape.split hc h3 h.shape
  obtain ⟨hw,t,ht,hx'|hx'⟩ := classify hc hs h3 hx hy
  · have ho : t^4%2 = 1 := by rw [powMod,ht]; decide
    obtain ⟨a,ha⟩ : 2 ∣ t^4 + w := by omega
    obtain ⟨b,hb⟩ : 2 ∣ t^4 - w := by omega
    have hab : -y = 4*(a*b) := by
      calc
        _ = (t^4+w)*(t^4-w) := by rw [hx'] at hs; linear_combination -hs
        _ = _ := by rw [ha,hb]; ring
    have hs' : a+b = t^4 := by omega
    have hyabs : y.natAbs = 4*(a*b).natAbs := by rw [← Int.natAbs_neg y,hab,Int.natAbs_mul]; rfl
    refine ⟨a,b,lt_of_lt_of_le (b := y.natAbs) (by omega) ?_, ⟨by omega, ?_, ?_, ?_⟩⟩
    · rw [Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (by omega)
    · have hd : a+b ∣ x := ⟨t^4, by rw [hs',hx']; ring⟩
      have hcp := (hc.of_isCoprime_of_dvd_left hd).neg_right
      rw [hab] at hcp
      exact hcp.of_mul_right_right
    · exact Shape.divFour (hab ▸ hy.neg)
    · exact ⟨t^2, by rw [hs']; ring⟩
  · let a := 2*t^4 + w
    let b := 2*t^4 - w
    have hab : a*b = -y := by
      dsimp [a,b]
      rw [hx'] at hs
      linear_combination hs
    have hd : a+b ∣ x := ⟨t^4, by rw [hx']; dsimp [a,b] <;> ring⟩
    refine ⟨a,b,?_,⟨?_, ?_, ?_, 2*t^2, by dsimp [a,b] <;> ring⟩⟩
    · rw [hab, Int.natAbs_neg, Int.natAbs_mul, lt_mul_iff_one_lt_left (by omega)]
      omega
    · rwa [hab, neg_ne_zero]
    · rw [hab]; exact (hc.of_isCoprime_of_dvd_left hd).neg_right
    · rw [hab]; exact hy.neg

private theorem impossible (h : Pair x y) : False := by
  induction hm : (x*y).natAbs using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    obtain ⟨a,b,lt,hab⟩ : ∃ a b : ℤ, (a*b).natAbs < (x*y).natAbs ∧ Pair a b := by
      by_cases h3 : IsCoprime 3 x
      · exact smaller_oriented h h3
      rw [mul_comm x]
      exact smaller_oriented h.swap (cop_other three h.coprime h3)
    rw [hm] at lt
    exact ih _ lt hab rfl

private theorem two_mod_four {d : ℤ} (h : d^2%8 = 4) : d%4 = 2 := by
  rw [powMod] at h
  rw [show d%4 = d%8%4 by omega]
  have h0 := Int.emod_nonneg d (by decide : (8:ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos d (by decide : (0:ℤ) < 8)
  generalize d%8 = r at h0 h1 h ⊢
  interval_cases r <;> revert h <;> decide

/-- An impossibility used for the second case of `x^3+y^3=z^4`. -/
theorem no_second {t s d : ℤ} (hs : s ≠ 0)
    (hc : IsCoprime t (243*s^8)) (he : d^2 + 243*s^8 = 4*t^4) :
    False := by
  have hp : Shape 243 (243*s^8) := ⟨0,s,by rw [pow_zero,one_mul]⟩
  have hn : 243*s^8 ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ hs)
  have hf : (2*t^2+d)*(2*t^2-d) = 243*s^8 := by linear_combination -he
  by_cases ho : IsCoprime 2 (243*s^8)
  · apply impossible (x := 2*t^2+d) (y := 2*t^2-d)
    have ha : 2*t^2+d + (2*t^2-d) = (2*t)^2 := by ring
    exact ⟨hf.symm ▸ hn, by rw [ha,hf]; exact (ho.mul_left hc).pow_left,
      hf.symm ▸ hp, _, ha⟩
  have ht : t%2 = 1 := by
    have ht' := two.coprime_iff_not_dvd.mp (cop_other two hc.symm ho)
    omega
  have h2 : t^2%2 = 1 := by rw [powMod,ht]; decide
  have hd : d%4 = 2 := by
    rw [two.coprime_iff_not_dvd, not_not] at ho
    have h4 : t^4%2 = 1 := by rw [powMod,ht]; decide
    obtain ⟨s',hs'⟩ := two.dvd_of_dvd_pow ((two.dvd_or_dvd ho).resolve_left (by decide))
    have h8 : 8 ∣ s^8 := ⟨32*s'^8, by rw [hs']; ring⟩
    exact two_mod_four (by omega)
  obtain ⟨x,hx⟩ : 4 ∣ 2*t^2+d := by omega
  obtain ⟨y,hy⟩ : 4 ∣ 2*t^2-d := by omega
  have ha : x+y = t^2 := by omega
  rw [hx,hy] at hf
  have hm : 243*s^8 = 4*(4*(x*y)) := by rw [← hf]; ring
  rw [hm] at hp hn hc
  exact impossible (x := x) (y := y)
    ⟨by omega, by rw [ha]; exact hc.of_mul_right_right.of_mul_right_right.pow_left,
      hp.divFour.divFour, t, ha⟩

end OAI.NumberTheory.Beal.Eisenstein.Descent334
end

section
-- module Solutions.OAIQ852BL.Beal_Eisenstein_TwoCube
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Beal.Eisenstein
open QuadraticAlgebra

theorem coprime_coord {α : Eisenstein} (h : IsCoprime α (star α)) :
    IsCoprime α.re α.im := by
  obtain ⟨a,b,h⟩ := h
  refine ⟨a.re + b.re, -a.im - b.re + b.im, ?_⟩
  have h' := congrArg re h
  simp only [re_add, re_mul, re_star, im_star, re_one] at h'
  linear_combination h'

variable {x y z : ℤ} {n : ℕ}

private theorem p3 : Prime (3:ℤ) := Int.prime_ofNat_iff.mpr Nat.prime_three

/-- The cube pair gives an Eisenstein integer α, after removing possible
common factor `sqrtm3`. We place ω on both sides of the pair to simplify trace. -/
theorem pair (hc : IsCoprime x y) :
    ∃ e : ℕ, ∃ α : Eisenstein, e ≤ 1 ∧ (e = 1 ↔ 3 ∣ x+y) ∧
      ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = sqrtm3^e * α ∧
      IsCoprime α.norm (x+y) ∧ IsCoprime α.norm 3 := by
  have hx : IsCoprime x (x+y) := by simpa [add_comm] using hc.add_mul_left_right 1
  have hy : IsCoprime y (x+y) := by simpa using hc.symm.add_mul_left_right 1
  by_cases hd : 3 ∣ x+y
  · obtain ⟨k,hk⟩ := hd
    obtain rfl : x = 3*k-y := by omega
    let α : Eisenstein := ⟨2*k-y,k⟩
    have hα : IsCoprime α.norm (3*k-y+y) := by
      rw [show α.norm = -((3*k-y)*y) + (3*k-y+y)*k by simp only [α,norm_def]; ring]
      exact (hx.mul_left hy).neg_left.add_mul_left_left k
    refine ⟨1,α,le_rfl,by simp [hk], ?_, hα, hα.of_isCoprime_of_dvd_right ⟨k,hk⟩⟩
    ext <;> simp [sqrtm3, sq, α] <;> ring
  refine ⟨0,ω * (x : Eisenstein) + ω^2 * (y : Eisenstein),by decide, by simp [hd], by simp, ?_⟩
  have hc3 := p3.coprime_iff_not_dvd.mpr hd
  have he : (ω * (x : Eisenstein) + ω^2 * (y : Eisenstein)).norm =
      -(3*(x*y)) + (x+y)*(x+y) := by simp [norm_def,sq] <;> ring
  rw [he]
  refine ⟨(hc3.mul_left (hx.mul_left hy)).neg_left.add_mul_left_left _, ?_⟩
  rw [add_comm, ← mul_neg]
  exact (hc3.symm.mul_left hc3.symm).add_mul_left_left _

private theorem unit_absorb (hn : ¬3 ∣ n) {u : Eisenstein} (hu : IsUnit u) :
    ∃ v : Eisenstein, u = v ^ n ∨ u = -(v ^ n) := by
  have hsq : (n*n)%3 = 1 := by
    rw [Nat.mul_mod]
    rcases (show n%3 = 1 ∨ n%3 = 2 by omega) with h|h <;> rw [h]
  refine ⟨u^n, ?_⟩
  obtain ⟨k,hk⟩ : ∃ k, n*n = 1 + 3*k := ⟨n*n/3, by omega⟩
  rw [← pow_mul, hk, pow_add, pow_one, pow_mul]
  rcases unit_cube hu with h|h
  · simp [h]
  rcases Nat.even_or_odd k with he|ho
  · simp [h, he.neg_one_pow]
  · simp [h, ho.neg_one_pow]

theorem absorb (hn : ¬3 ∣ n) {u α : Eisenstein}
    (h : Associated (u ^ n) α) :
    ∃ β : Eisenstein, α = β ^ n ∨ (¬Odd n ∧ α = -(β ^ n)) := by
  obtain ⟨w, rfl⟩ := h
  obtain ⟨v,hv|hv⟩ := unit_absorb hn w.isUnit
  · exact ⟨u*v, Or.inl (by rw [mul_pow,hv])⟩
  rw [hv, mul_neg, ← mul_pow]
  by_cases ho : Odd n
  · exact ⟨-(u*v), Or.inl (by rw [ho.neg_pow])⟩
  · exact ⟨u*v, Or.inr ⟨ho,rfl⟩⟩

/-- Coprimality against the conjugate follows by testing the trace. -/
theorem pair_coprime {d α : Eisenstein}
    (he : ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = d * α)
    (hc : IsCoprime α.norm (x+y)) : IsCoprime α (star α) := by
  have hc' : IsCoprime (α.norm : Eisenstein) ((x+y : ℤ) : Eisenstein) :=
    hc.map (Int.castRingHom Eisenstein)
  have ht : star d * star α + d * α = -((x+y : ℤ) : Eisenstein) := by
    rw [← star_mul', ← he]
    ext <;> simp [sq] <;> ring
  rw [cast_norm] at hc'
  have hn := hc'.of_mul_left_left.neg_right
  rw [← ht] at hn
  exact hn.of_add_mul_right_right.of_mul_right_right

private theorem splitElem {α : Eisenstein} {t : ℤ}
    (hc : IsCoprime α (star α)) (ht : IsCoprime α.norm t)
    (hn : ¬3 ∣ n) (he : α.norm * t = z ^ n) :
    ∃ β : Eisenstein,
      (α = β^n ∨ (¬Odd n ∧ α = -(β^n))) ∧
      IsCoprime β (star β) := by
  have he' := congrArg (Int.cast (R := Eisenstein)) he
  rw [Int.cast_mul, Int.cast_pow, cast_norm, mul_assoc] at he'
  have ht' : IsCoprime (α.norm : Eisenstein) (t : Eisenstein) :=
    ht.map (Int.castRingHom Eisenstein)
  rw [cast_norm] at ht'
  obtain ⟨u,hu⟩ := exists_associated_pow_of_mul_eq_pow'
    (hc.mul_right ht'.of_mul_left_left) he'
  obtain ⟨β,hβ⟩ := absorb hn hu
  obtain ⟨k,rfl⟩ : β ∣ α := by
    have hd : β ∣ β^n := dvd_pow_self _ (by omega)
    rcases hβ with rfl | ⟨_,rfl⟩
    · exact hd
    · exact dvd_neg.mpr hd
  rw [star_mul'] at hc
  exact ⟨β,hβ,hc.of_mul_left_left.of_mul_right_left⟩

private theorem splitRest {w : ℤ} {e : ℕ}
    (hn : n ≠ 0) (hz : 0 < z) (hw : 0 ≤ w)
    (he : e ≤ 1) (h : w ^ n * (3^e * (x+y)) = z ^ n) :
    0 < w ∧ ∃ s : ℤ, 0 < s ∧ z = 3^e * s * w ∧
      x+y = 3^(e*(n-1))*s^n := by
  obtain ⟨k,rfl⟩ : w ∣ z := (Int.pow_dvd_pow_iff hn).mp ⟨_,h.symm⟩
  have hk : 0 < k := pos_of_mul_pos_right hz hw
  have hw' : 0 < w := pos_of_mul_pos_left hz hk.le
  rw [mul_pow] at h
  have h' := mul_left_cancel₀ (pow_ne_zero n hw'.ne') h
  obtain ⟨s,rfl⟩ : (3:ℤ)^e ∣ k := by
    rcases (show e = 0 ∨ e = 1 by omega) with rfl|rfl
    · simp
    · rw [pow_one] at h' ⊢
      exact p3.dvd_of_dvd_pow ⟨_, h'.symm⟩
  have hp : 0 < (3:ℤ)^e := pow_pos (by decide) _
  refine ⟨hw',s,pos_of_mul_pos_right hk hp.le, mul_comm .., ?_⟩
  apply mul_left_cancel₀ hp.ne'
  rw [h',mul_pow,pow_mul, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]

private theorem three_z (hn : n ≠ 0) (he : x^3+y^3 = z^n) :
    3 ∣ x+y ↔ 3 ∣ z := by
  have h : (x+y)^3 = z^n + 3*(x*y*(x+y)) := by rw [← he]; ring
  rw [← p3.dvd_pow_iff_dvd hn (a := z),
    ← p3.dvd_pow_iff_dvd (by decide : 3 ≠ 0), h, dvd_add_left (dvd_mul_right ..)]

/-- Eisenstein power factorization for a primitive two-cube solution, up to sign. -/
theorem split_pm (hn : ¬3 ∣ n) (hc : IsCoprime x y) (hz : 0 < z)
    (he : x^3+y^3 = z^n) :
    ∃ e s β, SplitData x y z n e s β ∧
      (ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = sqrtm3^e * β^n ∨
        (¬Odd n ∧ ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = -(sqrtm3^e * β^n))) := by
  obtain ⟨e,α,he1,hes,hα,hs,h3⟩ := pair hc
  have hq : x^2 - x*y + y^2 = 3^e * α.norm := by
    calc
      _ = (ω * (x : Eisenstein) + ω^2 * (y : Eisenstein)).norm := by
        simp [norm_def,sq] <;> ring
      _ = _ := by rw [hα,map_mul,map_pow,sqrtm3_norm]
  have hp : α.norm * (3^e * (x+y)) = z^n := by
    rw [← he, ← mul_assoc, mul_comm α.norm, ← hq]; ring
  obtain ⟨β,hβ,hcβ⟩ :=
    splitElem (pair_coprime hα hs) (h3.pow_right.mul_right hs) hn hp
  have hn0 : n ≠ 0 := by omega
  have ht : α.norm = β.norm ^ n := by
    rcases hβ with rfl | ⟨_,rfl⟩ <;> simp
  rw [ht] at hq hp hs h3
  obtain ⟨hw,s,hsp,hze,hse⟩ := splitRest hn0 hz (norm_nonneg _) he1 hp
  refine ⟨e,s,β,⟨he1,hes,hes.trans (three_z hn0 he),hse,hq,hze,hsp,hw,hcβ,
    h3.of_isCoprime_of_dvd_left (dvd_pow_self _ hn0),
    hs.of_isCoprime_of_dvd_left (dvd_pow_self _ hn0)⟩, ?_⟩
  rcases hβ with rfl | ⟨hno,rfl⟩
  · exact Or.inl hα
  · exact Or.inr ⟨hno, hα.trans (mul_neg ..)⟩

end OAI.NumberTheory.Beal.Eisenstein
end

section
-- module Solutions.OAIQ852BL.Beal_Eisenstein_Case334
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Beal.Eisenstein

open QuadraticAlgebra Descent334

private theorem fermat_two {r s v : ℤ} (hs : s ≠ 0)
    (he : r^4 = s^4 + 2*v^2) : v = 0 := by
  by_contra hv
  have hr : r ≠ 0 := by
    intro h; rw [h] at he
    nlinarith [sq_nonneg (s^2), sq_pos_of_ne_zero hv]
  exact not_fermat_42 (mul_ne_zero hr hs) hv (c := s^4+v^2) (by rw [mul_pow,he]; ring)

private theorem tr_pow (z : Eisenstein) :
    tr (z^4) = 2*((tr z)^2 - z.norm)^2 - (tr z)^4 := by
  simp [tr, pow_succ, norm_def] <;> ring

private theorem first {x y s : ℤ} {β : Eisenstein} (hx : x ≠ 0) (hy : y ≠ 0)
    (hd : ¬3 ∣ x+y)
    (hs : x+y = s^4) (ht : x^2-x*y+y^2 = β.norm^4)
    (he : ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = β^4 ∨
          ω * (x : Eisenstein) + ω^2 * (y : Eisenstein) = -(β^4)) :
    False := by
  have htr : tr (ω * (x : Eisenstein) + ω^2 * (y : Eisenstein)) = -(s^4) := by
    rw [← hs]; simp [tr,sq] <;> ring
  rw [hs] at hd
  rcases he with he|he
  · rw [he,tr_pow] at htr
    have hs0 : s ≠ 0 := by rintro rfl; simp at hd
    have hf : (tr β)^4 = s^4 + 2*((tr β)^2 - β.norm)^2 := by omega
    have hv := fermat_two hs0 hf
    have hb : β.norm^2 = x+y := by
      rw [hv] at hf
      rw [← sub_eq_zero.mp hv, ← pow_mul, hs]
      simpa using hf
    rw [show β.norm^4 = (x+y)^2 by rw [← hb]; ring] at ht
    exact mul_ne_zero hx hy (by linarith)
  · have hneg (z : Eisenstein) : tr (-z) = -tr z := by simp [tr] <;> ring
    rw [he,hneg,tr_pow] at htr
    have hv : 3 ∣ (tr β)^2 - β.norm :=
      ⟨β.re^2 - β.re*β.im, by simp only [tr,norm_def] <;> ring⟩
    have hv2 : 3 ∣ ((tr β)^2 - β.norm)^2 := dvd_pow hv (by decide)
    have hrs (r : ℤ) : r^4%3 = 0 ∨ r^4%3 = 1 := by
      rw [show r^4 = (r^2)^2 by ring]; exact sq_three _
    have hr := hrs (tr β)
    have hs' := hrs s
    omega

/-- Exclusion of two signed cubes equalling a fourth power. -/
theorem no_334 {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : IsCoprime x y) (hz : 0 < z) :
    x^3+y^3 ≠ z^4 := by
  intro he
  obtain ⟨e,s,β,h,he'⟩ := split_pm (by decide) hc hz he
  have he1 := h.e_le
  rcases (show e=0 ∨ e=1 by omega) with rfl | rfl
  · refine first hx hy (by rw [← h.e_sum]; decide)
      (s := s) (by simpa using h.sum_eq) (β := β) (by simpa using h.norm_eq) ?_
    simpa [show Even (4:ℕ) from ⟨2,rfl⟩] using he'
  · have hs : x+y = 27*s^4 := h.sum_eq
    have ht : x^2-x*y+y^2 = 3*β.norm^4 := by simpa using h.norm_eq
    have hr : (x+y)^2 = 243*s^8*3 := by rw [hs]; ring
    refine no_second h.s_pos.ne' (t := β.norm) ?_ (d := x-y) ?_
    · exact h.coprime_sum.pow_right.of_isCoprime_of_dvd_right ⟨_,hr⟩
    · linarith

end OAI.NumberTheory.Beal.Eisenstein
end

section
-- module Solutions.OAIQ852BL.Beal_IntegerDifference
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Raw signed integers for kernel checkers

Represent an integer as a pair of naturals, denoting the difference. Arithmetic
is expressed as circuits of primitive operations (see also `OAI.NumberTheory.Beal.Tactic.InlineNat`).

Shared by the Edwards and Klein arguments.
-/

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

namespace Diff

lemma val_nat (n : ℕ) : (nat n).val = n := by simp [nat, val]

lemma pos_eq (a : Diff) : a.pos = a.val.toNat := by unfold pos val; omega

lemma neg_eq (a : Diff) : a.neg = (-a.val).toNat := by unfold neg val; omega

lemma mag_eq (a : Diff) : a.mag = a.val.natAbs := by rw [mag,pos_eq,neg_eq]; omega

lemma val_pow (a : Diff) (k : ℕ) : (a^k).val = a.val ^ k := by
  change ((a.mag^k : ℕ):ℤ) - ((2*(k%2) * a.neg^k : ℕ):ℤ) = _
  rw [mag_eq, neg_eq, Nat.cast_pow, Int.natCast_natAbs]
  rcases Nat.even_or_odd k with h | h
  · simp [Nat.even_iff.mp h, h.pow_abs]
  · rw [Nat.odd_iff.mp h, mul_one, Nat.cast_mul, Nat.cast_pow]
    rcases le_total 0 a.val with ha | ha
    · simp [abs_of_nonneg ha, Int.toNat_of_nonpos (neg_nonpos.mpr ha), show k ≠ 0 by have := Nat.odd_iff.mp h; omega]
    · rw [abs_of_nonpos ha, Int.toNat_of_nonneg (neg_nonneg.mpr ha), h.neg_pow]
      push_cast
      ring

lemma val_zero : val 0 = 0 := rfl
lemma val_one : val 1 = 1 := rfl
lemma val_natCast (n : ℕ) : val n = n := val_nat n

lemma val_intCast (x : ℤ) : val x = x := by
  change (x.toNat : ℤ) - (-x).toNat = x
  omega

lemma val_neg (x : Diff) : (-x).val = -x.val := by
  change val ⟨x.n,x.p⟩ = _
  simp [val]

lemma val_add (x y : Diff) : (x+y).val = x.val + y.val := by
  change val ⟨x.p+y.p,x.n+y.n⟩ = _
  simp only [val,Nat.cast_add]
  omega

lemma val_sub (x y : Diff) : (x-y).val = x.val - y.val := by
  change (x + -y).val = _
  rw [val_add,val_neg,sub_eq_add_neg]

lemma val_mul (x y : Diff) : (x*y).val = x.val * y.val := by
  change val ⟨x.p*y.p+x.n*y.n,x.p*y.n+x.n*y.p⟩ = _
  simp only [val,Nat.cast_add,Nat.cast_mul]
  ring

lemma equal_iff (a b : Diff) : a.equal b = true ↔ a.val = b.val := by
  rw [equal, beq_iff_eq, val, val]
  omega

end Diff

end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_Linear
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Elementary identities in 3-space

Part of the finite exclusion of (3,4,7).

Scalar and cross product identities are also in Mathlib, for its
own data types (see `Mathlib.LinearAlgebra.CrossProduct`).
We prove them directly for our raw formulas.
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein
set_option autoImplicit false
open scoped Classical

variable {R S : Type}

namespace Vec

variable [CommRing R]

lemma scale_add (r : R) (u v : Vec R) : (u + v).scale r = u.scale r + v.scale r := by
  ext <;> simp [mul_add]

lemma neg_scale (r : R) (v : Vec R) : v.scale (-r) = -(v.scale r) := by ext <;> simp

lemma dot_comm (u v : Vec R) : u.dot v = v.dot u := by unfold dot; ring

lemma dot_add (u v w : Vec R) : w.dot (u + v) = w.dot u + w.dot v := by
  simp [dot]
  ring

lemma add_cross (u v w : Vec R) : (u + v).cross w = u.cross w + v.cross w := by
  ext <;> simp [cross] <;> ring

lemma cross_add (u v w : Vec R) : w.cross (u + v) = w.cross u + w.cross v := by
  ext <;> simp [cross] <;> ring

lemma cross_neg (u w : Vec R) : w.cross (-u) = -(w.cross u) := by
  ext <;> simp [cross] <;> ring

lemma cross_anticomm (u v : Vec R) : -(u.cross v) = v.cross u := by
  ext <;> simp [cross] <;> ring

lemma dot_cross_rotate (u v w : Vec R) : u.dot (v.cross w) = v.dot (w.cross u) := by
  simp only [dot, cross]
  ring

@[simp] lemma dot_self_cross (u v : Vec R) : u.dot (u.cross v) = 0 := by
  rw [dot_cross_rotate, dot_cross_rotate, cross_self, dot_zero]

@[simp] lemma dot_cross_self (u v : Vec R) : v.dot (u.cross v) = 0 := by
  rw [dot_cross_rotate, cross_self, dot_zero]

lemma cross_cross (u v w : Vec R) :
    u.cross (v.cross w) = v.scale (u.dot w) - w.scale (u.dot v) := by
  ext <;> simp [dot, cross] <;> ring

lemma sq_scale (r : R) (v : Vec R) : (v.scale r).sq = r^2 * v.sq := by
  unfold sq
  rw [scale_dot_q852, dot_scale_q852]
  ring

lemma sq_cross (u v : Vec R) : (u.cross v).sq = u.sq * v.sq - (u.dot v)^2 := by
  simp only [sq, dot, cross]
  ring

end Vec

namespace Mat

variable [CommRing R]

lemma transpose_mulVec (A : Mat R) (v : Vec R) :
    A.transpose.mulVec v = ⟨A.a.dot v, A.b.dot v, A.c.dot v⟩ := by
  ext <;> simp [Vec.dot, mulVec, transpose, mul_comm]

end Mat

end OAI.NumberTheory.Beal.Klein
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_Lattice
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Basic volumes and lattices

Part of the finite exclusion of (3,4,7).
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein
set_option autoImplicit false
open scoped Classical

lemma delta_pos : 0 < delta := Real.sqrt_pos_of_pos (by norm_num)
lemma delta_sq : delta^2 = 108 := Real.sq_sqrt (by norm_num)

namespace Mat

lemma vol_mul (X Y : Mat ℝ) : (X * Y).vol = X.vol * Y.det := by
  rw [vol, det_mul_q852, vol]
  ring

lemma vol_scale (s : ℝ) (X : Mat ℝ) : (X.scale s).vol = s^3 * X.vol := by
  rw [vol, det_scale_q852, vol]
  ring

lemma vol_mul_delta (X : Mat ℝ) : X.vol * delta = X.det :=
  div_mul_cancel₀ _ delta_pos.ne'

end Mat

open Vec Mat
variable {L X : Mat ℝ} {u v : Vec ℝ}

lemma InL.inQ (hu : InL L u) : InQ L u :=
  ⟨1, one_ne_zero, by simpa using hu⟩

lemma InL.a (L : Mat ℝ) : InL L L.a :=
  ⟨.e1, by simpa [Vec.cast, Vec.map, e1] using mulVec_e1 L⟩

lemma InL.b (L : Mat ℝ) : InL L L.b :=
  ⟨.e2, by simpa [Vec.cast, Vec.map, e2] using mulVec_e2 L⟩

lemma InL.c (L : Mat ℝ) : InL L L.c :=
  ⟨.e3, by simpa [Vec.cast, Vec.map, e3] using mulVec_e3 L⟩

lemma InL.add (hu : InL L u) (hv : InL L v) : InL L (u + v) := by
  obtain ⟨x,rfl⟩ := hu
  obtain ⟨y,rfl⟩ := hv
  rw [← mulVec_add]
  exact ⟨x+y, congrArg L.mulVec (by ext <;> simp)⟩

lemma InL.scale (hu : InL L u) (n : ℤ) : InL L (u.scale (n:ℝ)) := by
  obtain ⟨x,rfl⟩ := hu
  rw [← mulVec_scale]
  exact ⟨x.scale n, congrArg L.mulVec (by ext <;> simp)⟩

lemma InQ.of_scale {n : ℤ} (h : InQ L (u.scale (n:ℝ))) (hn : n ≠ 0) : InQ L u := by
  obtain ⟨m, hm, h⟩ := h
  rw [Vec.scale_scale_q852, ← Int.cast_mul] at h
  exact ⟨m * n, mul_ne_zero hm hn, h⟩

lemma InQ.scale (hu : InQ L u) (n : ℤ) : InQ L (u.scale (n:ℝ)) := by
  obtain ⟨m, hm, hu⟩ := hu
  refine ⟨m, hm, ?_⟩
  rw [Vec.scale_scale_q852, mul_comm, ← Vec.scale_scale_q852]
  exact hu.scale n

lemma InQ.scale_inv (hu : InQ L u) {n : ℤ} (hn : n ≠ 0) :
    InQ L (u.scale (n:ℝ)⁻¹) := by
  refine InQ.of_scale ?_ hn
  rwa [Vec.scale_scale_q852, mul_inv_cancel₀ (by exact_mod_cast hn), Vec.one_scale]

lemma InQ.add (hu : InQ L u) (hv : InQ L v) : InQ L (u + v) := by
  obtain ⟨m, hm, hu⟩ := hu
  obtain ⟨n, hn, hv⟩ := hv
  refine ⟨m*n, mul_ne_zero hm hn, ?_⟩
  rw [Int.cast_mul, Vec.scale_add]
  apply InL.add
  · rw [mul_comm, ← Vec.scale_scale_q852]
    exact hu.scale n
  · rw [← Vec.scale_scale_q852]
    exact hv.scale m

lemma InQ.mulVec (h : X.Cols (InQ L)) (v : Vec ℤ) : InQ L (X.mulVec v.cast) :=
  ((h.1.scale v.x).add (h.2.1.scale v.y)).add (h.2.2.scale v.z)

/-- Cast convenience for volumes. -/
lemma Mat.vol_mul_int (X : Mat ℝ) (U : Mat ℤ) :
    (X * U.cast).vol = X.vol * U.det := by
  rw [vol_mul]
  simp [det, Vec.dot, cross]

lemma InQ.vol (h : X.Cols (InQ L)) (hvol : L.vol = 1) :
    ∃ n d : ℤ, d ≠ 0 ∧ X.vol * (d:ℝ) = n := by
  obtain ⟨⟨m, hm, x, hx⟩, ⟨n, hn, y, hy⟩, p, hp, z, hz⟩ := h
  let U : Mat ℤ := ⟨x,y,z⟩
  refine ⟨U.det, m*n*p, mul_ne_zero (mul_ne_zero hm hn) hp, ?_⟩
  have he : L * U.cast = ⟨X.a.scale (m:ℝ), X.b.scale (n:ℝ), X.c.scale (p:ℝ)⟩ :=
    Mat.ext hx hy hz
  have ht := vol_mul_int L U
  rw [he, hvol, one_mul] at ht
  rw [← ht]
  simp [Mat.vol, det, scale_cross_q852, cross_scale_q852, scale_dot_q852, dot_scale_q852]
  ring

end OAI.NumberTheory.Beal.Klein
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_Map
attribute [-instance] _root_.OAI.NumberTheory.Beal.Klein.Mat.instMonoid _root_.OAI.NumberTheory.Beal.Klein.Vec.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ring operation preservation for shared Klein formulas

Since formulas work at the raw operation level, we can use these results also with
representations (not quotiented), for efficiency in checkers.
-/

section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein

variable {R S : Type}

variable [Zero R] [One R] [Add R] [Neg R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]
variable [Zero S] [One S] [Add S] [Neg S] [Sub S] [Mul S] [Pow S ℕ] [NatCast S]

namespace IsMap

variable {f : R → S} (H : IsMap f)
include H

lemma dot (x y : Vec R) : f (x.dot y) = (x.map f).dot (y.map f) := by
  simp only [Vec.dot, Vec.map, H.add, H.mul]

lemma mat_add (x y : Mat R) : (x+y).map f = x.map f + y.map f :=
  Mat.ext (H.vec_add_q852 _ _) (H.vec_add_q852 _ _) (H.vec_add_q852 _ _)

lemma mat_scale (a : R) (x : Mat R) : (x.scale a).map f = (x.map f).scale (f a) :=
  Mat.ext (H.vec_scale_q852 _ _) (H.vec_scale_q852 _ _) (H.vec_scale_q852 _ _)

lemma det (x : Mat R) : f x.det = (x.map f).det := by
  simp only [Mat.det,H.dot,H.cross_q852,Mat.map]

lemma form_scale (a : R) (A : Form R) : (A.scale a).map f = (A.map f).scale (f a) := by
  ext <;> exact H.mul _ _

lemma pair (A : Form R) (v w : Vec R) :
    (A.pair v w).map f = (A.map f).pair (v.map f) (w.map f) := by
  simp only [Form.pair, H.mat_add, H.mat_scale, ← H.partials_q852]
  rfl

lemma eval (A : Form R) (u v w x : Vec R) :
    f (A.eval u v w x) = (A.map f).eval (u.map f) (v.map f) (w.map f) (x.map f) := by
  rw [Form.eval, H.dot, H.mulVec_q852, H.pair, Form.eval]

lemma pull (A : Form R) (m : Mat R) :
    (A.pull m).map f = (A.map f).pull (m.map f) := by
  ext <;> first | exact H.eval _ _ _ _ _ | exact H.q_q852 _ _

lemma t9 (A : Form R) (v : Vec R) : f (A.t9 v) = (A.map f).t9 (v.map f) := by
  simp only [Form.t9, H.dot, H.mulVec_q852, H.g3_q852, H.adj_q852, H.M_q852]

lemma m (d : InvData R) : f d.m = (d.map f).m := by
  simp only [InvData.m, InvData.map, H.add, H.mul, H.pow, H.ofNat]

lemma n (d : InvData R) : f d.n = (d.map f).n := by
  simp only [InvData.n, InvData.map, H.neg, H.add, H.mul, H.pow, H.ofNat]

open InvData

lemma sideForm (d : InvData R) : d.sideForm.map f = (d.map f).sideForm := by
  simp only [InvData.sideForm, Form.map, InvData.map,
    f0000, f0003, f0022, f0023, f0033, f0222, f0223, f0233, f0333, f2222, f2223,
    f2233, f2333, f3333,
    H.zero, H.add, H.mul, H.neg, H.sub, H.pow, H.ofNat]

end IsMap

end OAI.NumberTheory.Beal.Klein
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_RealGeometry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## The Euclidean lattice step

Part of the finite exclusion of (3,4,7).
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein
set_option autoImplicit false
open scoped Classical

open Vec Mat

lemma Vec.sq_nonneg' (v : Vec ℝ) : 0 ≤ v.sq := by
  unfold sq dot
  nlinarith

lemma Vec.dot_bound (u v : Vec ℝ) : (u.dot v)^2 ≤ u.sq * v.sq := by
  have := (u.cross v).sq_nonneg'
  rwa [sq_cross, sub_nonneg] at this

lemma Mat.det_bound (A : Mat ℝ) :
    A.det^2 ≤ A.a.sq * (A.b.sq * A.c.sq) := by
  apply (Vec.dot_bound _ _).trans
  rw [Vec.sq_cross]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) A.a.sq_nonneg'

/-- Hadamard bound for coordinates relative to the columns. -/
lemma Mat.coord_bound (A : Mat ℝ) (u : Vec ℝ) :
    let s := (A.mulVec u).sq
    A.det^2 * u.x^2 ≤ s * (A.b.sq * A.c.sq) ∧
    A.det^2 * u.y^2 ≤ s * (A.c.sq * A.a.sq) ∧
    A.det^2 * u.z^2 ≤ s * (A.a.sq * A.b.sq) := by
  have h (v w : Vec ℝ) : ((v.cross w).dot (A.mulVec u))^2 ≤
      (A.mulVec u).sq * (v.sq * w.sq) := by
    rw [Vec.dot_comm]
    exact det_bound ⟨_,v,w⟩
  have e : u.scale A.det = A.adj.mulVec (A.mulVec u) := by
    rw [mulVec_mulVec, adj_mul_self_q852, scale_mulVec_q852, one_mulVec]
  rw [adj, transpose_mulVec] at e
  dsimp only
  simp only [← mul_pow, ← scale_x, ← scale_y, ← scale_z, e]
  exact ⟨h .., h .., h ..⟩

private lemma finiteHeight (A : Mat ℝ) (hA : A.det ^ 2 = 108) :
    Northcott (fun v => (phys A v).sq) := by
  constructor
  intro B
  let S (u v : Vec ℝ) := {n : ℤ | (108:ℝ) * (n:ℝ)^2 ≤ B * (u.sq * v.sq)}
  have fin (u v : Vec ℝ) : (S u v).Finite := by
    obtain ⟨N, hN⟩ := exists_nat_gt (B * (u.sq * v.sq) + 1)
    apply (Set.finite_Icc (-(N:ℤ)) N).subset
    intro n hn
    change 108 * (n:ℝ)^2 ≤ _ at hn
    have : -(N:ℝ) ≤ (n:ℝ) ∧ (n:ℝ) ≤ (N:ℝ) := by
      constructor <;> linarith [sq_nonneg ((n:ℝ) + 1), sq_nonneg ((n:ℝ) - 1), sq_nonneg (n:ℝ)]
    change -(N:ℤ) ≤ n ∧ n ≤ (N:ℤ)
    exact_mod_cast this
  apply (((fin A.b A.c).prod ((fin A.c A.a).prod (fin A.a A.b))).image
    (fun p => (⟨p.1, p.2.1, p.2.2⟩ : Vec ℤ))).subset
  intro v hv
  have h := coord_bound A v.cast
  dsimp only at h
  rw [hA] at h
  refine ⟨(v.x, v.y, v.z), ⟨h.1.trans ?_, h.2.1.trans ?_, h.2.2.trans ?_⟩, rfl⟩
  all_goals exact mul_le_mul_of_nonneg_right hv (mul_nonneg (sq_nonneg' _) (sq_nonneg' _))

/-- Minimize first and then second length among oriented bases. -/
private lemma shortest (A : Mat ℝ) (hA : A.det ^ 2 = 108) :
    ∃ B : Mat ℤ, B.det = 1 ∧ (phys A B.a).sq ≤ (phys A B.b).sq ∧
      ∀ v w, det ⟨B.a, v, w⟩ = 1 → (phys A B.b).sq ≤ (phys A v).sq := by
  have := finiteHeight A hA
  obtain ⟨u, ⟨v, w, h⟩, hu⟩ := Northcott.exists_min_image (fun v => (phys A v).sq)
    {u | ∃ v w, det ⟨u, v, w⟩ = 1}
    ⟨.e1, .e2, .e3, (det_one (R := ℤ))⟩
  obtain ⟨v', ⟨w', h'⟩, hv⟩ := Northcott.exists_min_image (fun v => (phys A v).sq)
    {v | ∃ w, det ⟨u, v, w⟩ = 1} ⟨v, w, h⟩
  exact ⟨⟨u,v',w'⟩, h', hu _ ⟨w', u, (dot_cross_rotate u v' w').symm.trans h'⟩,
    fun v w e => hv _ ⟨w, e⟩⟩

private lemma phys_add_scale (A : Mat ℝ) (v u : Vec ℤ) (n : ℤ) :
    phys A (v + u.scale n) = phys A v + (phys A u).scale (n:ℝ) := by
  unfold phys
  rw [← mulVec_scale, ← mulVec_add]
  congr 1
  ext <;> simp

private lemma phys_vol (A : Mat ℝ) {u v w : Vec ℤ} (h : det ⟨u,v,w⟩ = 1) :
    (phys A u).dot ((phys A v).cross (phys A w)) = A.det := by
  have hc := congrArg (fun z : ℤ => (z : ℝ)) h
  have hc' : det (⟨u.cast,v.cast,w.cast⟩ : Mat ℝ) = 1 := by
    simpa [det, Vec.dot, cross] using hc
  exact (det_mul_q852 A ⟨u.cast,v.cast,w.cast⟩).trans (by rw [hc', mul_one])

private lemma shift (u v : Vec ℝ) (hu : 0 < u.sq) :
    ∃ n : ℤ, (u.dot (v + u.scale (n:ℝ)))^2 ≤ u.sq^2 / 4 := by
  refine ⟨-round (u.dot v / u.sq), ?_⟩
  have hb := mul_le_mul_of_nonneg_right (abs_sub_round (u.dot v / u.sq)) hu.le
  have he (x : ℝ) : |x| * u.sq = |x * u.sq| := by rw [abs_mul, abs_of_pos hu]
  rw [he, sub_mul, div_mul_cancel₀ _ hu.ne'] at hb
  rw [dot_add, dot_scale_q852, ← Vec.sq, Int.cast_neg, neg_mul, ← sub_eq_add_neg]
  exact (sq_le_sq.mpr (hb.trans (le_abs_self _))).trans_eq (by ring)

/-- Cross-product squared length lower bound, by shifting along u. -/
private lemma areaLower (A : Mat ℝ) (u : Vec ℤ) (hu : 0 < (phys A u).sq) (b : ℝ)
    (hmin : ∀ v w, det ⟨u,v,w⟩ = 1 → b ≤ (phys A v).sq)
    (v w : Vec ℤ) (h : det ⟨u,v,w⟩ = 1) :
    (phys A u).sq * (b - (phys A u).sq/4) ≤ ((phys A u).cross (phys A v)).sq := by
  obtain ⟨n, hn⟩ := shift _ (phys A v) hu
  have hv := hmin (v + u.scale n) w (by simpa [det, add_cross, scale_cross_q852, dot_add, dot_scale_q852] using h)
  rw [phys_add_scale] at hv
  have hs := sq_cross (phys A u) (phys A v + (phys A u).scale (n:ℝ))
  rw [cross_add, cross_scale_q852, cross_self, scale_zero, add_zero] at hs
  rw [hs]
  linarith only [mul_le_mul_of_nonneg_left hv hu.le, hn]

private lemma areaArea (u v w : Vec ℝ) :
    (u.cross v).sq * (u.cross w).sq - ((u.cross v).dot (u.cross w))^2 =
      (u.dot (v.cross w))^2 * u.sq := by
  rw [← sq_cross, cross_cross, Vec.dot_comm _ u, dot_self_cross, zero_scale, sub_zero,
    sq_scale, Vec.dot_comm _ w, dot_cross_rotate]

private lemma areaCalc {a b c e f : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hc : a * (b-a/4) ≤ c) (hc' : c ≤ a*b)
    (he : a * (b-a/4) ≤ e) (hf : f ≤ c^2 / 4)
    (hvol : c*e - f = 108*a) :
    a * (b-a/4)^2 ≤ 144 := by
  have hcp : 0 < c := (mul_pos ha (by linarith : 0 < b-a/4)).trans_le hc
  have hc3 : c ≤ 3 * (a * (b-a/4)) := by
    linarith [mul_le_mul_of_nonneg_left hab ha.le, sq_nonneg a]
  apply le_of_mul_le_mul_left _ ha
  linarith only [hf, hvol, mul_le_mul_of_nonneg_left he hcp.le,
    mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hc3)]

private lemma sizeCalc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : a * (b-a/4)^2 ≤ 144) :
    a ≤ 7.72 ∧ (1 ≤ 0.114 * a ^ 2 → b ≤ 7.72) := by
  have ha7 : a ≤ 7.72 := by
    by_contra! hn
    have : (7.72 : ℝ) * 5^2 ≤ a * (b-a/4)^2 :=
      mul_le_mul hn.le (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by norm_num) ha.le
    linarith
  refine ⟨ha7, fun hlo => ?_⟩
  by_contra! hn
  have ha2 : 2.96 ≤ a := by
    apply (sq_le_sq₀ (by norm_num) ha.le).mp
    linarith
  have h' : a * (7.72 - a/4)^2 ≤ 144 :=
    le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (by linarith) _) ha.le) h
  have hp : 0 ≤ 7.72^2 - 7.72/2*(a+2.96) + (a^2 + a*2.96 + 2.96^2)/16 := by
    linarith [sq_nonneg a]
  linarith only [h', mul_nonneg (sub_nonneg.mpr ha2) hp]

/-- Find a short vector and (unless this one is very short) a second.
They form part of a unimodular basis.

Choose the first two basis vectors u,v minimizing squared lengths a,b
lexicographically. The squared length c of u × v satisfies
`a*(b-a/4) ≤ c ≤ a*b`, since shifting v by multiples of u cannot
improve it. The same lower bound holds for u × w, with any choice of
last basis vector w. Adjust w by multiples of v so inner product
of these two cross products is at most c/2 in absolute value.
Thus the Gram determinant of the two (equal to `108*a`) is at
least `3/4 * (a*(b-a/4))^2`. -/
theorem hermite (A : Mat ℝ) (hA : A.det ^ 2 = 108) :
    ∃ B : Mat ℤ, B.det = 1 ∧ (A.mulVec B.a.cast).sq ≤ 7.72 ∧
      (1 ≤ 0.114 * (A.mulVec B.a.cast).sq ^ 2 → (A.mulVec B.b.cast).sq ≤ 7.72) := by
  obtain ⟨B, hB, hab, hmin⟩ := shortest A hA
  refine ⟨B, hB, ?_⟩
  have ha : 0 < (phys A B.a).sq := by
    have hx := det_bound ⟨phys A B.a, phys A B.b, phys A B.c⟩
    dsimp only [det] at hx
    rw [phys_vol A (show det ⟨B.a, B.b, B.c⟩ = 1 from hB), hA] at hx
    exact pos_of_mul_pos_left ((by norm_num : (0:ℝ) < 108).trans_le hx)
      (mul_nonneg (sq_nonneg' _) (sq_nonneg' _))
  apply sizeCalc ha hab
  have hc := areaLower A B.a ha _ hmin B.b B.c hB
  have hcp := (mul_pos ha (by linarith)).trans_le hc
  obtain ⟨n, hn⟩ := shift _ ((phys A B.a).cross (phys A B.c)) hcp
  let w := B.c + B.b.scale n
  have hw : det ⟨B.a, B.b, w⟩ = 1 := by
    simpa [det, w, cross_add, cross_scale_q852] using hB
  have hw' : det ⟨B.a, w, -B.b⟩ = 1 := by
    dsimp only [det]
    rw [cross_neg, cross_anticomm]
    exact hw
  have hvol := areaArea (phys A B.a) (phys A B.b) (phys A w)
  rw [phys_vol A hw, hA] at hvol
  refine areaCalc ha hab hc ?_ (areaLower A B.a ha _ hmin _ _ hw') ?_ hvol
  · rw [sq_cross]
    exact sub_le_self _ (sq_nonneg _)
  · rwa [phys_add_scale, cross_add, cross_scale_q852]

end OAI.NumberTheory.Beal.Klein
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_Box
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size of boxes for the final searches

Suppose we have a triple in Gamma giving the model specified by one of our boxes
and blocked at 2 and 3. The saturation result then gives integral coordinates for
the lift of the solution. This file shows that their size is ≤ 100, so we are within
the search region for that model. We use lower bounds for invariants to control each
of the three column lengths; Hadamard then does it.
-/

namespace OAI.NumberTheory.Beal.Klein.Box

set_option autoImplicit false
open Phys

/-! Small check, on the list of boxes. -/

set_option maxHeartbeats 5000000 in
private theorem all_ok : boxes.all ok = true := by decide +kernel

variable {b : Box} {Y : Mat ℝ}

/-- Evaluation in a box model. We exploit `g = d` in our list. -/
private lemma eval [PhysicalTheory] (vol : Y.vol * b.d = 1)
    (m : Model Y b.d b.A.cast) (u : Vec ℤ) :
    let v := Y.mulVec u.cast
    (b.A.q u : ℝ) = b.d * q v ∧
    (b.A.h u : ℝ) = b.d * h v ∧
    (b.A.t9 u : ℝ) = 9 * (b.d : ℝ)^2 * t v := by
  have vy : Y.vol ≠ 0 := left_ne_zero_of_mul_eq_one vol
  have e₂ : (b.d : ℝ)^3 * Y.vol^2 = b.d := by
    calc
      _ = (Y.vol * b.d)^2 * b.d := by ring
      _ = _ := by rw [vol, one_pow, one_mul]
  have e₆ : 9 * (b.d : ℝ)^8 * Y.vol^6 = 9 * (b.d : ℝ)^2 := by
    calc
      _ = (Y.vol * b.d)^6 * (9 * (b.d : ℝ)^2) := by ring
      _ = _ := by rw [vol, one_pow, one_mul]
  have H := PhysicalTheory.eval vy m u.cast
  rw [e₂, e₆] at H
  dsimp only
  rw [(IsMap.intCast ℝ).q_q852, (IsMap.intCast ℝ).h_q852, (IsMap.intCast ℝ).t9]
  exact H

private lemma weight_bound [PhysicalTheory] (vol : Y.vol * b.d = 1)
    (m : Model Y b.d b.A.cast) (hd : (0 : ℝ) ≤ b.d) (u : Vec ℤ) :
    ((b.d : ℝ) * (Y.mulVec u.cast).sq)^42 ≤ weight b u := by
  obtain ⟨Q, H, T⟩ := eval vol m u
  unfold weight
  push_cast
  rw [Q, H, T]
  clear Q H T vol m
  generalize Y.mulVec u.cast = v
  generalize (b.d : ℝ) = d at *
  have aux {k n : ℕ} {t s : ℝ} (kn : k*n = 42)
      (hk : v.sq^k ≤ t) (hs : d^k * t ≤ s) : (d * v.sq)^42 ≤ s^n := by
    rw [← kn, pow_mul]
    refine pow_le_pow_left₀ (pow_nonneg (mul_nonneg hd v.sq_nonneg') _) ?_ _
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hk (pow_nonneg hd _)).trans hs
  rcases PhysicalTheory.lower v with hk|hk|hk
  · refine le_max_of_le_left (aux rfl hk ?_)
    rw [abs_mul, abs_of_nonneg hd]
    exact le_of_eq (by ring)
  · refine le_max_of_le_right (le_max_of_le_left (aux rfl hk ?_))
    rw [abs_mul, abs_of_nonneg hd]
    exact le_of_eq (by ring)
  · refine le_max_of_le_right (le_max_of_le_right (aux rfl hk ?_))
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 9 * d^2)]
    linarith only [show 0 ≤ d^7 * |t v| by positivity]

/-- Combine bounds for a single coordinate. `s` and `t` are weight bounds
for the *other* columns. -/
private lemma coordinate {d : ℝ} (vol : Y.vol * d = 1)
    {m : ℝ} (hm : m ≤ 78^2) {u v : Vec ℝ} {s t : ℤ}
    (hs : (d * u.sq)^42 ≤ s) (ht : (d * v.sq)^42 ≤ t)
    (bound : (78^2)^42 * (s*t) ≤ (108 * 100^2)^42)
    {k : ℤ} (had : Y.det^2 * (k : ℝ)^2 ≤ m * (u.sq * v.sq)) :
    k.natAbs ≤ 100 := by
  have hu := u.sq_nonneg'
  have hv := v.sq_nonneg'
  have power : (108 * (k : ℝ)^2)^42 ≤ (108 * 100^2)^42 := by
    calc
      _ ≤ (78^2 * ((d * u.sq) * (d * v.sq)))^42 := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        calc
          108 * (k : ℝ)^2 = d^2 * (Y.det^2 * (k : ℝ)^2) := by
            have e : d * Y.det = delta := by
              rw [mul_comm, ← Y.vol_mul_delta, mul_right_comm, vol, one_mul]
            rw [← mul_assoc, ← mul_pow, e, delta_sq]
          _ ≤ d^2 * (78^2 * (u.sq * v.sq)) :=
            mul_le_mul_of_nonneg_left
              (had.trans (mul_le_mul_of_nonneg_right hm (mul_nonneg hu hv))) (sq_nonneg _)
          _ = _ := by ring
      _ ≤ (78^2)^42 * ((s : ℝ) * t) := by
        rw [mul_pow, mul_pow]
        have s0 : (0 : ℝ) ≤ s := le_trans (by positivity) hs
        exact mul_le_mul_of_nonneg_left (mul_le_mul hs ht (by positivity) s0) (by positivity)
      _ ≤ _ := by exact_mod_cast bound
  have h := le_of_pow_le_pow_left₀ (by decide) (by positivity) power
  have h := sq_le_sq.mp (le_of_mul_le_mul_left h (by norm_num))
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)] at h
  have h' : ((k.natAbs : ℤ) : ℝ) ≤ 100 := by simpa using h
  exact_mod_cast h'

/-- Closing a box. -/
theorem exclude [PhysicalTheory] [GeometryTheory] (search : BoxGoal)
    {s : Solution} {L : Mat ℝ} (ready : Ready L) (lifted : Lifted s L.a)
    (hb : b ∈ boxes) (basis : Y.Cols (Gamma L))
    (b2 : Blocked Y 2) (b3 : Blocked Y 3)
    (vol : Y.vol * b.d = 1) (m : Model Y b.g b.A.cast) : False := by
  have ok_b := List.all_eq_true.mp all_ok b hb
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at ok_b
  obtain ⟨⟨⟨⟨hg, hd⟩, bx⟩, by'⟩, bz⟩ := ok_b
  rw [hg] at m
  obtain ⟨u, hu, hc⟩ := GeometryTheory.coords ready basis vol b2 b3
  have e₁ : ((Vec.e1 : Vec ℤ).cast : Vec ℝ) = .e1 := by ext <;> simp
  have e₂ : ((Vec.e2 : Vec ℤ).cast : Vec ℝ) = .e2 := by ext <;> simp
  have e₃ : ((Vec.e3 : Vec ℤ).cast : Vec ℝ) = .e3 := by ext <;> simp
  have W := weight_bound vol m (by exact_mod_cast hd.le)
  have wx := W .e1
  have wy := W .e2
  have wz := W .e3
  rw [e₁, Mat.mulVec_e1] at wx
  rw [e₂, Mat.mulVec_e2] at wy
  rw [e₃, Mat.mulVec_e3] at wz
  obtain ⟨hx, hy, hz⟩ := Y.coord_bound u.cast
  have lifted' : Lifted s (Y.mulVec u.cast) := hu.symm ▸ lifted
  have value := lifted'.1
  simp only [invs, InvData.mk.injEq] at value
  obtain ⟨Q, H, T⟩ := eval vol m u
  rw [value.1, mul_zero] at Q
  rw [value.2.1] at H
  rw [value.2.2.1] at T
  apply search b hb s u
    (coordinate vol lifted'.2 wy wz bx hx)
    (coordinate vol lifted'.2 wz wx by' hy)
    (coordinate vol lifted'.2 wx wy bz hz) hc
  · exact_mod_cast Q
  · rw [hg]
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [H]
    ring
  · rw [hg]
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [T]
    ring

end OAI.NumberTheory.Beal.Klein.Box
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_Certificate
attribute [-instance] _root_.OAI.NumberTheory.Beal.Klein.Mat.instMonoid _root_.OAI.NumberTheory.Beal.Klein.Vec.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Certificates eliminating candidate invariant tuples

This file gives the checker only. For its mathematical justification see
`Conclude`, and for the data and actual checks see `Verify`.

We use `inline_nat` on a few hot functions for kernel efficiency, with associated
(definitional) equality proofs.
-/

section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Elimination

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem mainForm_eq : mainForm = InvData.mainForm := by delta Add.add HAdd.hAdd HMod.hMod HMul.hMul HPow.hPow HSub.hSub Mod.mod Mul.mul NPow.npow NPow.ofPow NPow.toPow Nat.cast Nat.instMod NatCast.natCast NatPow.pow Neg.neg OAI.NumberTheory.Beal.Diff.instAdd OAI.NumberTheory.Beal.Diff.instMul OAI.NumberTheory.Beal.Diff.instNatCast OAI.NumberTheory.Beal.Diff.instNeg OAI.NumberTheory.Beal.Diff.instPowNat OAI.NumberTheory.Beal.Diff.instSub OAI.NumberTheory.Beal.Diff.mag OAI.NumberTheory.Beal.Diff.n OAI.NumberTheory.Beal.Diff.nat OAI.NumberTheory.Beal.Diff.neg OAI.NumberTheory.Beal.Diff.p OAI.NumberTheory.Beal.Diff.pos OAI.NumberTheory.Beal.Klein.Elimination.mainForm OAI.NumberTheory.Beal.Klein.InvData.f0000 OAI.NumberTheory.Beal.Klein.InvData.f0001 OAI.NumberTheory.Beal.Klein.InvData.f0003 OAI.NumberTheory.Beal.Klein.InvData.f0011 OAI.NumberTheory.Beal.Klein.InvData.f0013 OAI.NumberTheory.Beal.Klein.InvData.f0022 OAI.NumberTheory.Beal.Klein.InvData.f0023 OAI.NumberTheory.Beal.Klein.InvData.f0033 OAI.NumberTheory.Beal.Klein.InvData.f0111 OAI.NumberTheory.Beal.Klein.InvData.f0112 OAI.NumberTheory.Beal.Klein.InvData.f0113 OAI.NumberTheory.Beal.Klein.InvData.f0122 OAI.NumberTheory.Beal.Klein.InvData.f0123 OAI.NumberTheory.Beal.Klein.InvData.f0133 OAI.NumberTheory.Beal.Klein.InvData.f0222 OAI.NumberTheory.Beal.Klein.InvData.f0223 OAI.NumberTheory.Beal.Klein.InvData.f0233 OAI.NumberTheory.Beal.Klein.InvData.f0333 OAI.NumberTheory.Beal.Klein.InvData.f1111 OAI.NumberTheory.Beal.Klein.InvData.f1112 OAI.NumberTheory.Beal.Klein.InvData.f1113 OAI.NumberTheory.Beal.Klein.InvData.f1122 OAI.NumberTheory.Beal.Klein.InvData.f1123 OAI.NumberTheory.Beal.Klein.InvData.f1133 OAI.NumberTheory.Beal.Klein.InvData.f1222 OAI.NumberTheory.Beal.Klein.InvData.f1223 OAI.NumberTheory.Beal.Klein.InvData.f1233 OAI.NumberTheory.Beal.Klein.InvData.f1333 OAI.NumberTheory.Beal.Klein.InvData.f2222 OAI.NumberTheory.Beal.Klein.InvData.f2223 OAI.NumberTheory.Beal.Klein.InvData.f2233 OAI.NumberTheory.Beal.Klein.InvData.f2333 OAI.NumberTheory.Beal.Klein.InvData.f3333 OAI.NumberTheory.Beal.Klein.InvData.h OAI.NumberTheory.Beal.Klein.InvData.j OAI.NumberTheory.Beal.Klein.InvData.mainForm OAI.NumberTheory.Beal.Klein.InvData.q OAI.NumberTheory.Beal.Klein.InvData.t OfNat.ofNat Pow.pow Sub.sub instAddNat instHAdd instHMod instHMul instHPow instHSub instMulNat instNatPowNat instOfNatAtLeastTwo instOfNatNat instPowNat instSubNat; (try dsimp only); try rfl

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem test_eq : test = testSpec := by delta Add.add BEq.beq Bool.casesOn Decidable.casesOn Decidable.decide HAdd.hAdd HMod.hMod HMul.hMul HPow.hPow HSub.hSub Mod.mod Mul.mul NPow.npow NPow.ofPow NPow.toPow Nat.cast Nat.decEq Nat.decEq.match_1 Nat.instMod NatCast.natCast NatPow.pow Neg.neg Not OAI.NumberTheory.Beal.Diff.instAdd OAI.NumberTheory.Beal.Diff.instMul OAI.NumberTheory.Beal.Diff.instNatCast OAI.NumberTheory.Beal.Diff.instNeg OAI.NumberTheory.Beal.Diff.instPowNat OAI.NumberTheory.Beal.Diff.instSub OAI.NumberTheory.Beal.Diff.mag OAI.NumberTheory.Beal.Diff.n OAI.NumberTheory.Beal.Diff.nat OAI.NumberTheory.Beal.Diff.neg OAI.NumberTheory.Beal.Diff.p OAI.NumberTheory.Beal.Diff.pos OAI.NumberTheory.Beal.Klein.Elimination.Chart.A OAI.NumberTheory.Beal.Klein.Elimination.Chart.d OAI.NumberTheory.Beal.Klein.Elimination.divides OAI.NumberTheory.Beal.Klein.Elimination.test OAI.NumberTheory.Beal.Klein.Elimination.testSpec OAI.NumberTheory.Beal.Klein.Form.M OAI.NumberTheory.Beal.Klein.Form.g3 OAI.NumberTheory.Beal.Klein.Form.h OAI.NumberTheory.Beal.Klein.Form.pair OAI.NumberTheory.Beal.Klein.Form.partials OAI.NumberTheory.Beal.Klein.Form.q OAI.NumberTheory.Beal.Klein.Form.t9 OAI.NumberTheory.Beal.Klein.Form.xxxx OAI.NumberTheory.Beal.Klein.Form.xxxy OAI.NumberTheory.Beal.Klein.Form.xxxz OAI.NumberTheory.Beal.Klein.Form.xxyy OAI.NumberTheory.Beal.Klein.Form.xxyz OAI.NumberTheory.Beal.Klein.Form.xxzz OAI.NumberTheory.Beal.Klein.Form.xyyy OAI.NumberTheory.Beal.Klein.Form.xyyz OAI.NumberTheory.Beal.Klein.Form.xyzz OAI.NumberTheory.Beal.Klein.Form.xzzz OAI.NumberTheory.Beal.Klein.Form.yyyy OAI.NumberTheory.Beal.Klein.Form.yyyz OAI.NumberTheory.Beal.Klein.Form.yyzz OAI.NumberTheory.Beal.Klein.Form.yzzz OAI.NumberTheory.Beal.Klein.Form.zzzz OAI.NumberTheory.Beal.Klein.Mat.a OAI.NumberTheory.Beal.Klein.Mat.adj OAI.NumberTheory.Beal.Klein.Mat.b OAI.NumberTheory.Beal.Klein.Mat.c OAI.NumberTheory.Beal.Klein.Mat.det OAI.NumberTheory.Beal.Klein.Mat.dot OAI.NumberTheory.Beal.Klein.Mat.instAdd OAI.NumberTheory.Beal.Klein.Mat.map OAI.NumberTheory.Beal.Klein.Mat.mulVec OAI.NumberTheory.Beal.Klein.Mat.ofSymm OAI.NumberTheory.Beal.Klein.Mat.scale OAI.NumberTheory.Beal.Klein.Mat.transpose OAI.NumberTheory.Beal.Klein.Vec.cross OAI.NumberTheory.Beal.Klein.Vec.dot OAI.NumberTheory.Beal.Klein.Vec.instAdd OAI.NumberTheory.Beal.Klein.Vec.map OAI.NumberTheory.Beal.Klein.Vec.scale OAI.NumberTheory.Beal.Klein.Vec.x OAI.NumberTheory.Beal.Klein.Vec.y OAI.NumberTheory.Beal.Klein.Vec.z OfNat.ofNat Pow.pow Sub.sub instAddNat instBEqOfDecidableEq instDecidableEqNat instHAdd instHMod instHMul instHPow instHSub instMulNat instNatPowNat instOfNatAtLeastTwo instOfNatNat instPowNat instSubNat; (try dsimp only); try rfl

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem mulVec_eq : mulVec = Mat.mulVec := by delta Add.add HAdd.hAdd HMul.hMul Mul.mul OAI.NumberTheory.Beal.Diff.instAdd OAI.NumberTheory.Beal.Diff.instMul OAI.NumberTheory.Beal.Diff.n OAI.NumberTheory.Beal.Diff.p OAI.NumberTheory.Beal.Klein.Elimination.mulVec OAI.NumberTheory.Beal.Klein.Mat.a OAI.NumberTheory.Beal.Klein.Mat.b OAI.NumberTheory.Beal.Klein.Mat.c OAI.NumberTheory.Beal.Klein.Mat.mulVec OAI.NumberTheory.Beal.Klein.Vec.instAdd OAI.NumberTheory.Beal.Klein.Vec.map OAI.NumberTheory.Beal.Klein.Vec.scale OAI.NumberTheory.Beal.Klein.Vec.x OAI.NumberTheory.Beal.Klein.Vec.y OAI.NumberTheory.Beal.Klein.Vec.z instAddNat instHAdd instHMul instMulNat; (try dsimp only); try rfl

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem pull_eq : pull = Form.pull := by delta Add.add HAdd.hAdd HMul.hMul Mul.mul Nat.cast NatCast.natCast OAI.NumberTheory.Beal.Diff.instAdd OAI.NumberTheory.Beal.Diff.instMul OAI.NumberTheory.Beal.Diff.instNatCast OAI.NumberTheory.Beal.Diff.n OAI.NumberTheory.Beal.Diff.nat OAI.NumberTheory.Beal.Diff.p OAI.NumberTheory.Beal.Klein.Elimination.pull OAI.NumberTheory.Beal.Klein.Form.eval OAI.NumberTheory.Beal.Klein.Form.pair OAI.NumberTheory.Beal.Klein.Form.partials OAI.NumberTheory.Beal.Klein.Form.pull OAI.NumberTheory.Beal.Klein.Form.q OAI.NumberTheory.Beal.Klein.Form.xxxx OAI.NumberTheory.Beal.Klein.Form.xxxy OAI.NumberTheory.Beal.Klein.Form.xxxz OAI.NumberTheory.Beal.Klein.Form.xxyy OAI.NumberTheory.Beal.Klein.Form.xxyz OAI.NumberTheory.Beal.Klein.Form.xxzz OAI.NumberTheory.Beal.Klein.Form.xyyy OAI.NumberTheory.Beal.Klein.Form.xyyz OAI.NumberTheory.Beal.Klein.Form.xyzz OAI.NumberTheory.Beal.Klein.Form.xzzz OAI.NumberTheory.Beal.Klein.Form.yyyy OAI.NumberTheory.Beal.Klein.Form.yyyz OAI.NumberTheory.Beal.Klein.Form.yyzz OAI.NumberTheory.Beal.Klein.Form.yzzz OAI.NumberTheory.Beal.Klein.Form.zzzz OAI.NumberTheory.Beal.Klein.Mat.a OAI.NumberTheory.Beal.Klein.Mat.b OAI.NumberTheory.Beal.Klein.Mat.c OAI.NumberTheory.Beal.Klein.Mat.instAdd OAI.NumberTheory.Beal.Klein.Mat.map OAI.NumberTheory.Beal.Klein.Mat.mulVec OAI.NumberTheory.Beal.Klein.Mat.ofSymm OAI.NumberTheory.Beal.Klein.Mat.scale OAI.NumberTheory.Beal.Klein.Vec.dot OAI.NumberTheory.Beal.Klein.Vec.instAdd OAI.NumberTheory.Beal.Klein.Vec.map OAI.NumberTheory.Beal.Klein.Vec.scale OAI.NumberTheory.Beal.Klein.Vec.x OAI.NumberTheory.Beal.Klein.Vec.y OAI.NumberTheory.Beal.Klein.Vec.z OfNat.ofNat instAddNat instHAdd instHMul instMulNat instOfNatAtLeastTwo instOfNatNat; (try dsimp only); try rfl

end OAI.NumberTheory.Beal.Klein.Elimination
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_Conclude
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Soundness of elimination certificates

Given a solution realizing a candidate, we get a realization of the chart by a
matrix `X`. Thus we can identify the meaning of all the `test` calls (see
`Realizes.test_iff`). After that:

* Good-prime certificates: apply the good prime criterion at `X z`.
* Triple certificates: the columns specified by the certificate, namely `X P / r`,
  are in Gamma. We know their volume and can verify p-blocking. Thus:
  * obstruction: contradict p-divisibility of the volume;
  * box: reduce to the box search via `Box.exclude`, having also checked the
    quartic tensor.

This is combined in `conclude`, ruling out solutions given the established theories,
sieve goals and verification.
-/

noncomputable section
namespace OAI.NumberTheory.Beal.Klein.Elimination
set_option autoImplicit false

open Phys

/-! ### Number checks -/

private lemma prime_ok {p : ℕ} (h : prime p = true) : p.Prime := by
  simp only [prime, decide_eq_true_eq] at h
  generalize min (p-1) 400 = k at h
  obtain ⟨hp, bound, cop⟩ := h
  have lt := (Nat.coprime_factorial_iff (by omega)).mp cop
  by_contra bad
  exact (Nat.minFac_sq_le_self (by omega) bad).not_gt
    (bound.trans_le (Nat.pow_le_pow_left lt _))

private lemma isMap : IsMap re := by
  constructor <;> simp [re, Diff.val_add, Diff.val_mul, Diff.val_neg, Diff.val_pow,
    Diff.val_zero, Diff.val_one, Diff.val_sub, Diff.val_natCast]

private lemma re_intCast (x : ℤ) : re x = x := by simp [re, Diff.val_intCast]

private lemma re_one_ne : re 1 ≠ 0 := by rw [isMap.one]; exact one_ne_zero

private lemma equal_iff (a b : Diff) : a.equal b = true ↔ re a = re b := by
  simp [re, Diff.equal_iff]

private lemma nonzero_iff (a : Diff) : nonzero a = true ↔ re a ≠ 0 := by
  simp only [nonzero, Bool.not_eq_true', ← Bool.not_eq_true, equal_iff, isMap.zero]

private lemma formEq_iff (A B : Form Diff) : formEq A B = true ↔ A.map re = B.map re := by
  simp [formEq, equal_iff, Form.map, and_assoc]

private lemma divides_iff {a b : Diff} {x : ℝ} (ha : re a ≠ 0) (eq : re b = re a * x) :
    divides a b = true ↔ IsZ x := by
  rw [divides, beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero, a.mag_eq, b.mag_eq,
      Int.natAbs_dvd_natAbs]
  unfold re at *
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, mul_left_cancel₀ ha ?_⟩
    rw [← eq, hz, Int.cast_mul]
  · rintro ⟨z, rfl⟩
    exact ⟨z, by exact_mod_cast eq⟩

/-! ### Realize the selected chart -/

variable {L X : Mat ℝ} {c : Chart}

private lemma realizes_select [PhysicalTheory]
    {A : Form ℤ} {v : Vec ℝ}
    (vol : L.vol = 1) (m : Model L 1 A.cast) (hv : InL L v)
    {a : InvData Diff} (ha : a.map re = invs v)
    (nz : nonzero (select a).d = true) :
    ∃ X, Realizes L X (select a) := by
  obtain ⟨hk, hw, hl⟩ := PhysicalTheory.frameQ vol m hv
  rw [nonzero_iff] at nz
  revert nz
  unfold select
  rw [mainForm_eq]
  have hj : re a.j = j v := congrArg InvData.j ha
  simp only [Bool.cond_eq_ite]
  split
  · intro nz
    refine ⟨mainBasis v 1 0, nz, ?_, ?_, hv.inQ, hk, ?_⟩
    · simp [PhysicalTheory.mainVol, isMap.m, ha]
    · simp only [isMap.mainForm, isMap.one, isMap.zero, ha]
      exact PhysicalTheory.mainModel ..
    · simpa [mainBasis] using hw
  split
  · intro nz
    refine ⟨mainBasis v 0 1, nz, ?_, ?_, hv.inQ, hk, ?_⟩
    · simp [PhysicalTheory.mainVol, hj]
    · simp only [isMap.mainForm, isMap.one, isMap.zero, ha]
      exact PhysicalTheory.mainModel ..
    · simpa [mainBasis] using hl
  · intro nz
    refine ⟨sideBasis v, nz, ?_, ?_, hv.inQ, hw, hl⟩
    · simp [PhysicalTheory.sideVol, isMap.n, ha]
    · simp only [isMap.sideForm, ha]
      exact PhysicalTheory.sideModel ..

/-! ### Test on vectors -/

namespace Realizes

variable (R : Realizes L X c)
include R

private lemma point_rat (z : Vec Diff) {r : Diff} (hr : re r ≠ 0) :
    InQ L (point X z r) :=
  (InQ.mulVec R.rat (z.map Diff.val)).scale_inv (n := r.val) (by simpa [re] using hr)

variable [PhysicalTheory]

private lemma test_iff (z : Vec Diff) {r s : Diff} (hr : re r ≠ 0) (hs : re s ≠ 0) :
    let v := point X z r
    test c z r s = true ↔
    IsZ (K v / re s) ∧ IsZ (h v / re s) ∧ IsZ (T v / re s) := by
  intro v
  have hd := R.nz
  have hx : X.vol ≠ 0 := by rwa [R.vol]
  have eq : X.mulVec (z.map re) = v.scale (re r) := by
    simp [v, point, Vec.scale_scale_q852, hr]
  have e := PhysicalTheory.eval hx R.model (z.map re)
  rw [R.vol, eq] at e
  have hom := PhysicalTheory.hom (re r) v
  simp only [invs, InvData.mk.injEq] at hom
  rw [hom.1, hom.2.1, hom.2.2.1] at e
  obtain ⟨Q, H, T'⟩ := e
  rw [test_eq]
  simp only [testSpec, Bool.and_eq_true, and_assoc]
  refine and_congr (divides_iff ?_ ?_) (and_congr (divides_iff ?_ ?_) (divides_iff ?_ ?_))
  all_goals
    simp only [isMap.neg, isMap.mul, isMap.pow, isMap.ofNat, isMap.q_q852, isMap.h_q852,
      isMap.t9, Q, H, T', q, t, mul_assoc _ (re s), mul_div_cancel₀ _ hs]
    first | positivity | ring

private lemma test_one (z : Vec Diff) {r : Diff} (hr : re r ≠ 0) :
    test c z r 1 = true ↔ Test (point X z r) := by
  simpa [isMap.one, Test] using R.test_iff z hr re_one_ne

/-! ### Good-prime step -/

private lemma no_good [GeometryTheory] (ready : Ready L)
    {p : ℕ} {z : Vec Diff} (h : good c p z = true) : False := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    ← Bool.not_eq_true] at h
  obtain ⟨⟨⟨hp, hp5, hp7⟩, t₁⟩, t₂⟩ := h
  have pn : re p ≠ 0 := by rw [isMap.natCast]; positivity
  have h₁ := (R.test_iff z re_one_ne pn).mp t₁
  rw [isMap.natCast] at h₁
  have h₂ := GeometryTheory.good (prime_ok hp) hp5 hp7 ready (R.point_rat z re_one_ne) h₁
  refine t₂ ((R.test_one z pn).mpr ?_)
  simpa [point, isMap.one, isMap.natCast] using h₂

/-! ### Triple steps -/

variable {T : Triple}

omit R [PhysicalTheory] in
private lemma relation (hr : re T.r ≠ 0) :
    X * T.P.map re = (matrix X T).scale (re T.r) := by
  rw [matrix, Mat.scale_scale_q852, mul_inv_cancel₀ hr, Mat.one_scale]

private lemma of_basis {n d : Diff} (h : basis c T n d = true) :
    re T.r ≠ 0 ∧
    (matrix X T).Cols (Gamma L) ∧
    (matrix X T).vol * re d = re n := by
  simp only [basis, Bool.and_eq_true, nonzero_iff, equal_iff] at h
  obtain ⟨⟨⟨⟨hr, eq⟩, a⟩, b⟩, c'⟩ := h
  refine ⟨hr, ?_, ?_⟩
  · have aux (z : Vec Diff) (hz : test c z T.r 1 = true) : Gamma L (point X z T.r) :=
      ⟨R.point_rat z hr, (R.test_one z hr).mp hz⟩
    exact ⟨aux _ a, aux _ b, aux _ c'⟩
  · simp only [isMap.mul, isMap.pow, isMap.det, ← R.vol] at eq
    rw [← Mat.vol_mul, relation hr, Mat.vol_scale, mul_assoc] at eq
    exact mul_left_cancel₀ (pow_ne_zero _ hr) eq

private lemma of_blocked (hr : re T.r ≠ 0) {p : ℕ} (hp : p ≠ 0)
    (h : blocked c T p = true) : Blocked (matrix X T) p := by
  intro x y z hx hy hz test_pt
  simp only [blocked, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, and_assoc, Bool.not_eq_true', ← Bool.not_eq_true] at h
  rcases h x hx y hy z hz with h0 | fail
  · exact h0
  · exfalso
    have hn : re (T.r * p) ≠ 0 := by
      rw [isMap.mul, isMap.natCast]
      exact mul_ne_zero hr (by exact_mod_cast hp)
    apply fail
    apply (R.test_one _ hn).mpr
    rw [point, mulVec_eq, isMap.mulVec_q852, Mat.mulVec_mulVec, isMap.mul]
    simp only [Vec.map, isMap.natCast]
    simpa only [matrix, Mat.scale_mulVec_q852, Vec.scale_scale_q852, mul_inv_rev] using test_pt

private lemma no_obstruction [GeometryTheory] (ready : Ready L)
    {p : ℕ} {n d : ℤ} (h : obstruction c T p n d = true) : False := by
  simp only [obstruction, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, hn, pn, pd⟩, test_B⟩, block⟩ := h
  obtain ⟨hr, cols, vol⟩ := R.of_basis test_B
  rw [re_intCast, re_intCast] at vol
  have pp := prime_ok hp
  exact GeometryTheory.obstruction ready cols pp (R.of_blocked hr pp.ne_zero block)
    vol hn pn pd

private lemma no_box [GeometryTheory] (search : BoxGoal) (ready : Ready L)
    {s : Solution} (lifted : Lifted s L.a)
    {b : Box} (hb : b ∈ boxes) (h : box c T b = true) : False := by
  simp only [box, Bool.and_eq_true, formEq_iff] at h
  obtain ⟨⟨⟨test_B, b₂⟩, b₃⟩, form⟩ := h
  obtain ⟨hr, cols, vol⟩ := R.of_basis test_B
  rw [re_intCast, isMap.one] at vol
  apply Box.exclude search ready lifted hb cols
    (R.of_blocked hr (by decide) b₂) (R.of_blocked hr (by decide) b₃) vol
  apply PhysicalTheory.changeModel hr (relation hr) R.model
  have eq : b.A.cast.map re = b.A.cast := by simp [Form.cast, Form.map, re_intCast]
  simpa only [pull_eq, isMap.form_scale, isMap.pull, isMap.pow, eq, re_intCast] using form

private lemma eliminate [GeometryTheory] (search : BoxGoal) (ready : Ready L)
    {s : Solution} (lifted : Lifted s L.a)
    {cert : Cert} (h : method c cert = true) : False := by
  cases cert with
  | good => exact R.no_good ready h
  | obstruction => exact R.no_obstruction ready h
  | box =>
    rw [method, Option.any_eq_true] at h
    obtain ⟨b, hb, h⟩ := h
    exact R.no_box search ready lifted (List.mem_of_getElem? hb) h

end Realizes

/-- Close the argument given theory, sieves and verification. -/
theorem conclude [PhysicalTheory] [GeometryTheory]
    (search : BoxGoal) (candidate : CandidateGoal) (done : Verified)
    (s : Solution) : False := by
  obtain ⟨L', A, v, a, ready, lifted, model, hv, mem, eq⟩ := candidate s
  obtain ⟨cert, check⟩ := done a mem
  simp only [verify, Bool.and_eq_true] at check
  have ha : a.cast.map re = invs v := by
    simp [eq, InvData.cast, InvData.map, re_intCast]
  obtain ⟨_, R⟩ := realizes_select ready.vol model hv ha check.1
  exact R.eliminate search ready lifted check.2

end OAI.NumberTheory.Beal.Klein.Elimination
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_GeometryChart
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Chart expansions

Part of the finite exclusion of (3,4,7).

The vector `(1,bz³,z)` and `e = 1+b+b³z⁷` work both in lifting the
putative solution to physical space and in the local arguments for
the canonical lattice `Gamma`.

Our treatment at 7 is uniform with the other primes: rescale here,
over any ring with a cube root P of 7. The rescaled polynomials have
a unit Bézout identity along E = 0.
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open Phys
variable {R : Type} [CommRing R]

lemma K_chart (b z : R) : K ⟨1,b*z^3,z⟩ = z^3 * (1+b+b^3*z^7) := by
  unfold K
  dsimp
  ring

lemma h_chart (b z : R) :
    b^2 * h ⟨1,b*z^3,z⟩ = -z * H b (1+b+b^3*z^7) := by
  unfold h H
  dsimp
  ring

set_option maxHeartbeats 1000000 in
lemma T_chart (b z : R) :
    b^6 * T ⟨1,b*z^3,z⟩ = S b (1+b+b^3*z^7) := by
  simp [T, C, G, Vec.dot, Mat.adj, Mat.ofSymm, Vec.cross, Mat.transpose, Mat.mulVec, S]
  ring

set_option maxHeartbeats 1000000 in
lemma J_sq (b : R) :
    J b ^ 2 = 12^3 * b * (b+1) * H b 0 ^ 7 - S b 0 ^ 3 := by
  unfold J H S
  ring

lemma H_rescale (P r E : R) (hp : P^3 = 7) :
    H (2+P^2*r) (P^4*E) = P^6 * Hbar P r E := by
  unfold H Hbar cubic
  grind only

set_option maxHeartbeats 1000000 in
lemma S_rescale (P r E : R) (hp : P^3 = 7) :
    S (2+P^2*r) (P^4*E) = P^14 * Sbar P r E := by
  unfold S Sbar
  grind only

set_option maxHeartbeats 1000000 in
lemma bezout (P r : R) (hp : P^3 = 7) :
    ∃ a b, a * Hbar P r 0 + b * Sbar P r 0 = 1 := by
  refine ⟨bezH P r, bezS P r, ?_⟩
  unfold bezH bezS Hbar cubic Sbar
  grind only

end OAI.NumberTheory.Beal.Klein.Geo
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_GeometryLift
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Real lifting

Part of the finite exclusion of (3,4,7).

Choose b by IVT applied to J minus a target, then z algebraically
with the required seventh power. The polynomial identities give
the desired invariants up to a common scaling.
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open Phys

private lemma seventh (x : ℝ) : ∃ z : ℝ, z^7 = x := by
  rcases le_total 0 x with hx | hx
  · exact ⟨_, Real.rpow_inv_natCast_pow hx (by decide)⟩
  · refine ⟨-((-x)^((↑(7:ℕ):ℝ))⁻¹), ?_⟩
    rw [Odd.neg_pow (by decide), Real.rpow_inv_natCast_pow (neg_nonneg.mpr hx) (by decide), neg_neg]

private lemma arc_pos {b : ℝ} (hb : -1.06 ≤ b) (hb' : b ≤ -0.997) : 0 < H b 0 := by
  have h₃ : (-1.06:ℝ)^3 ≤ b^3 := (Odd.strictMono_pow (by decide)).monotone hb
  have h₂ : (0.997:ℝ)^2 ≤ b^2 := by nlinarith
  unfold H
  linarith

/-- Choose an arc either side of b=-1 according to the sign of Z. -/
private lemma chooseB (Z U : ℝ) (hZ : Z ≠ 0) :
    ∃ b : ℝ, b < 0 ∧ 0 < b*(b+1)*H b 0^7 / Z^7 ∧
      J b^2 = 12^3 * (b*(b+1)*H b 0^7 / Z^7) * U^4 := by
  let r (b : ℝ) := b*(b+1)*H b 0^7 / Z^7
  let f (b : ℝ) := J b - Real.sqrt (12^3 * r b * U^4)
  have cf : Continuous f := by
    unfold f r J H
    fun_prop
  have hf : 0 < f (-1) := by norm_num [f, J, r]
  obtain ⟨b, hb, hr, he⟩ : ∃ b : ℝ, b < 0 ∧ 0 < r b ∧ f b = 0 := by
    rcases hZ.lt_or_gt with hZ | hZ
    · have endpoint : f (-0.997) ≤ 0 :=
        sub_nonpos.mpr ((by norm_num [J] : J (-0.997:ℝ) ≤ 0).trans (Real.sqrt_nonneg _))
      obtain ⟨b, ⟨h₁,h₂⟩, e⟩ :=
        intermediate_value_Icc' (by norm_num) cf.continuousOn ⟨endpoint, hf.le⟩
      have hn : -1 ≠ b := fun h => hf.ne' (h ▸ e)
      have hb : b < 0 := by linarith
      have hh := arc_pos (by linarith) h₂
      exact ⟨b, hb, div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos hb (by linarith [lt_of_le_of_ne h₁ hn]))
        (pow_pos hh _)) (Odd.pow_neg (by decide) hZ), e⟩
    · have endpoint : f (-1.06) ≤ 0 :=
        sub_nonpos.mpr ((by norm_num [J] : J (-1.06:ℝ) ≤ 0).trans (Real.sqrt_nonneg _))
      obtain ⟨b, ⟨h₁,h₂⟩, e⟩ :=
        intermediate_value_Icc (by norm_num) cf.continuousOn ⟨endpoint, hf.le⟩
      have hn : b ≠ -1 := fun h => hf.ne' (h ▸ e)
      have hb : b < 0 := by linarith
      have hh := arc_pos h₁ (by linarith)
      exact ⟨b, hb, div_pos (mul_pos
        (mul_pos_of_neg_of_neg hb (by linarith [lt_of_le_of_ne h₂ hn]))
        (pow_pos hh _)) (pow_pos hZ _), e⟩
  refine ⟨b, hb, hr, ?_⟩
  have hj : J b = Real.sqrt (12^3 * r b * U^4) := sub_eq_zero.mp he
  rw [hj, Real.sq_sqrt (by positivity)]

private lemma arc_lift (Z U : ℝ) (hZ : Z ≠ 0) :
    ∃ v : Vec ℝ, q v = 0 ∧ 0 < h v / Z ∧
      t v ^ 3 = (h v / Z)^7 * (Z^7 - U^4) := by
  obtain ⟨b, hb, hr, hj⟩ := chooseB Z U hZ
  have hb0 := hb.ne
  obtain ⟨z, hz⟩ := seventh (-(b+1) / b^3)
  have he : 1+b+b^3*z^7 = 0 := by
    rw [hz, mul_div_cancel₀ _ (pow_ne_zero _ hb0)]
    ring
  let v : Vec ℝ := ⟨1,b*z^3,z⟩
  have hh : b^18 * h v^7 = b*(b+1)*H b 0^7 := calc
    _ = b^4 * (b^2 * h v)^7 := by ring
    _ = -(b^4 * z^7) * H b 0^7 := by
      rw [show b^2 * h v = _ from h_chart b z, he]
      ring
    _ = _ := by linear_combination -(b * H b 0 ^ 7) * he
  have he' : b^18 * (h v / Z)^7 = b*(b+1)*H b 0^7 / Z^7 := by
    rw [div_pow, ← mul_div_assoc, hh]
  have hv : 0 < h v / Z := Odd.pow_pos_iff (n := 7) (by decide) |>.mp <|
    pos_of_mul_pos_right (he'.symm ▸ hr) (by positivity)
  refine ⟨v, ?_, hv, ?_⟩
  · simp [q, v, K_chart, he]
  have ht : 12^3 * b^18 * t v^3 = S b 0^3 := by
    have hT : b^6 * T v = S b 0 := by simpa only [he] using T_chart b z
    rw [← hT]
    unfold t
    ring
  apply mul_left_cancel₀ (show 12^3 * b^18 ≠ 0 by positivity)
  rw [ht, mul_assoc (12^3) (b^18), ← mul_assoc (b^18), he']
  have hj' := J_sq b
  rw [hj] at hj'
  have hx := div_mul_cancel₀ (b*(b+1)*H b 0^7) (pow_ne_zero 7 hZ)
  linear_combination hj' - 12^3*hx

variable [PhysicalTheory]

private lemma scaled_lift (Z U V : ℝ) (hZ : Z ≠ 0) (he : U^4 + V^3 = Z^7) :
    ∃ v : Vec ℝ, invs v = ⟨0, Z, V, U^2⟩ := by
  obtain ⟨w,hq,hpos,ht⟩ := arc_lift Z U hZ
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a^6 = (h w / Z)⁻¹ :=
    ⟨_, Real.rpow_inv_natCast_pow (inv_pos.mpr hpos).le (by decide)⟩
  have hah : a^6 * (h w / Z) = 1 := by rw [ha, inv_mul_cancel₀ hpos.ne']
  have hh : a^6 * h w = Z := by
    rw [← mul_div_assoc, div_eq_one_iff_eq hZ] at hah
    exact hah
  have hatt : a^14 * t w = V := by
    apply (Odd.strictMono_pow (n := 3) (by decide)).injective
    change (a^14 * t w)^3 = V^3
    rw [mul_pow, ht, ← pow_mul, show (14:ℕ)*3 = 6*7 by decide, pow_mul, ← mul_assoc,
      ← mul_pow, hah, one_pow, one_mul]
    exact sub_eq_of_eq_add' he.symm
  let v := w.scale a
  have hi : invs v = ⟨0, Z, V, a^21*j w⟩ := by
    rw [PhysicalTheory.hom, hq, mul_zero, hh, hatt]
  have hqv : q v = 0 := congrArg InvData.q hi
  have hhv : h v = Z := congrArg InvData.h hi
  have htv : t v = V := congrArg InvData.t hi
  have hj : j v ^ 2 = (U^2)^2 := by
    rw [PhysicalTheory.syzygy, hqv, hhv, htv]
    unfold InvData.rhs
    linear_combination -he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hj with hj | hj
  · exact ⟨v, by simp only [invs, hqv, hhv, htv, hj]⟩
  · refine ⟨v.scale (-1), ?_⟩
    rw [PhysicalTheory.hom, hqv, hhv, htv, hj]
    norm_num

theorem lift (s : Solution) : ∃ v, Lifted s v := by
  obtain ⟨v,hv⟩ := scaled_lift s.z s.u s.v (by exact_mod_cast s.z0) (by exact_mod_cast s.eqn)
  refine ⟨v, hv, ?_⟩
  rcases PhysicalTheory.lower v with hq | hh | ht
  · rw [show q v = 0 from congrArg InvData.q hv] at hq
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    exact hq.trans (by norm_num)
  · rw [show h v = s.z from congrArg InvData.h hv] at hh
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    apply hh.trans
    apply le_of_pow_le_pow_left₀ (n := 7) (by decide) (by positivity)
    have hz : |(s.z:ℝ)^7| ≤ 2^240 := by
      have hh' := (Nat.cast_le (α := ℝ)).mpr s.zb
      rw [Nat.cast_pow] at hh'
      simpa using hh'
    rw [mul_pow, ← abs_pow]
    exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans (by norm_num)
  · rw [show t v = s.v from congrArg InvData.t hv] at ht
    apply le_of_pow_le_pow_left₀ (n := 7) (by decide) (by positivity)
    apply ht.trans
    apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
    have hv' : |(s.v:ℝ)^3| ≤ 2^240 := by
      have hh' := (Nat.cast_le (α := ℝ)).mpr s.vb
      rw [Nat.cast_pow] at hh'
      simpa using hh'
    rw [mul_pow, ← abs_pow]
    exact (mul_le_mul_of_nonneg_left hv' (by positivity)).trans (by norm_num)

end OAI.NumberTheory.Beal.Klein.Geo
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_GeometryFibre
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Reduction identities

Part of the finite exclusion of (3,4,7).
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open Phys Vec Mat

section
variable {R R' : Type} [CommRing R] [CommRing R']

lemma K_scale (s : R) (v : Vec R) : K (v.scale s) = s^4 * K v := by
  simp [K]
  ring

lemma h_scale (s : R) (v : Vec R) : h (v.scale s) = s^6 * h v := by
  simp [h]
  ring

lemma T_scale (s : R) (v : Vec R) : T (v.scale s) = s^14 * T v := by
  have hC : C (v.scale s) = (C v).scale (s^2) := by
    ext <;> simp [C, ofSymm] <;> ring
  have hG : G (v.scale s) = (G v).scale (s^5) := by
    ext <;> simp [G] <;> ring
  simp only [T, hC, hG, adj_scale_q852, scale_mulVec_q852, mulVec_scale, scale_dot_q852, dot_scale_q852]
  ring

attribute [local simp] map_ofNat

lemma map_data (f : R →+* R') (v : Vec R) : (data v).map f = data (v.map f) := by
  simp [data, K, h, T, G, C, adj, transpose, ofSymm, Vec.dot, mulVec, cross, Vec.map]

lemma map_det (f : R →+* R') (A : Mat R) : f A.det = (A.map f).det := by
  simp [det, Vec.dot, cross]

lemma map_Hbar (f : R →+* R') (P r E : R) :
    f (Hbar P r E) = Hbar (f P) (f r) (f E) := by
  simp [Hbar, cubic]

lemma map_Sbar (f : R →+* R') (P r E : R) :
    f (Sbar P r E) = Sbar (f P) (f r) (f E) := by
  simp [Sbar]

end

/-- Vanishing at a point with a zero coordinate forces the zero vector. -/
lemma nonzero_coords {R : Type} [Field R] {v : Vec R} (hv : data v = 0) (hne : v ≠ 0) :
    v.x ≠ 0 ∧ v.y ≠ 0 ∧ v.z ≠ 0 := by
  have hK : K v = 0 := congrArg Vec.x hv
  have hT : T v = 0 := congrArg Vec.z hv
  rcases v with ⟨x,y,z⟩
  clear hv
  change x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0
  by_contra hc
  have h : (y=0 ∧ z=0) ∨ (x=0 ∧ z=0) ∨ (x=0 ∧ y=0) := by
    simp only [K] at hK
    by_cases hx : x=0 <;> by_cases hy : y=0 <;>
      simp_all
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [T, G, C, ofSymm, adj, transpose, mulVec, Vec.dot, cross] at hT <;>
    apply hne <;> ext <;> simp_all

/-- In characteristic 7 any common zero has z = 4x. -/
lemma line {R : Type} [Field R] (hc : (7:R) = 0) {v : Vec R}
    (hv : data v = 0) : v.z = 4 * v.x := by
  by_cases hne : v = 0
  · simp [hne]
  have ⟨hx,_,hz⟩ := nonzero_coords hv hne
  let z := v.x⁻¹ * v.z
  let b := (v.x⁻¹ * v.y)/z^3
  have hz0 : z ≠ 0 := mul_ne_zero (inv_ne_zero hx) hz
  have hv' : v.scale v.x⁻¹ = ⟨1,b*z^3,z⟩ := by
    ext <;> simp [b, hx, hz0]
    rfl
  have hk : K v = 0 := congrArg Vec.x hv
  have hh : h v = 0 := congrArg Vec.y hv
  have hs := K_scale v.x⁻¹ v
  rw [hk, mul_zero, hv', K_chart] at hs
  have he := (mul_eq_zero.mp hs).resolve_left (pow_ne_zero 3 hz0)
  have hc' := h_chart b z
  rw [he, ← hv', h_scale, hh, mul_zero, mul_zero] at hc'
  have hH := (mul_eq_zero.mp hc'.symm).resolve_left (neg_ne_zero.mpr hz0)
  have hb : b = 2 := by
    have : (b-2)^3 = 0 := by
      unfold H at hH
      linear_combination hH - (2*b^2-b+1)*hc
    exact sub_eq_zero.mp (by simpa using this)
  have hz4 : z = 4 := by
    rw [hb] at he
    have : (z-4)^7 = 0 := by
      clear * - hc he
      grind only
    exact sub_eq_zero.mp (by simpa using this)
  rwa [show z = v.z / v.x by simp [z, div_eq_mul_inv, mul_comm], div_eq_iff hx] at hz4

end OAI.NumberTheory.Beal.Klein.Geo
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_GeometryVal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Reduction at a valuation

Part of the finite exclusion of (3,4,7).
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open IsLocalRing

variable (V : ValuationSubring ℝ)
local notation "ν" => V.valuation

lemma valCast (n : ℤ) : ν (n:ℝ) ≤ 1 :=
  (V.valuation_le_one_iff _).mpr (intCast_mem V n)

lemma size_le {x : Vec ℝ} {s : V.ValueGroup} :
    size V x ≤ s ↔ ν x.x ≤ s ∧ ν x.y ≤ s ∧ ν x.z ≤ s := by
  simp [size]

lemma size_lt {x : Vec ℝ} {s : V.ValueGroup} :
    size V x < s ↔ ν x.x < s ∧ ν x.y < s ∧ ν x.z < s := by
  simp [size]

lemma size_scale (s : ℝ) (x : Vec ℝ) : size V (x.scale s) = ν s * size V x := by
  simp [size, mul_max]

lemma size_data_scale {s : ℝ} (hs : ν s ≤ 1) (x : Vec ℝ) :
    size V (data (x.scale s)) ≤ ν s * size V (data x) := by
  simp only [size, data, K_scale, h_scale, T_scale, map_mul, map_pow, mul_max]
  refine max_le_max ?_ (max_le_max ?_ ?_)
  all_goals
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one zero_le hs (by decide)) zero_le

lemma size_add {x y : Vec ℝ} (hx : size V x ≤ 1) (hy : size V y ≤ 1) :
    size V (x+y) ≤ 1 := by
  rw [size_le] at *
  exact ⟨(V.valuation.map_add ..).trans (max_le hx.1 hy.1),
    (V.valuation.map_add ..).trans (max_le hx.2.1 hy.2.1),
    (V.valuation.map_add ..).trans (max_le hx.2.2 hy.2.2)⟩

lemma res_zero (a : V) :
    IsLocalRing.residue V a = 0 ↔ ν (V.subtype a) < 1 :=
  (residue_eq_zero_iff a).trans (V.valuation_lt_one_iff a)

lemma size_in {x : Vec ℝ} :
    size V x ≤ 1 ↔ ∃ x' : Vec V, x'.map V.subtype = x := by
  rw [size_le]
  constructor
  · rintro ⟨hx,hy,hz⟩
    exact ⟨⟨⟨_, (V.valuation_le_one_iff _).mp hx⟩,
      ⟨_, (V.valuation_le_one_iff _).mp hy⟩,
      ⟨_, (V.valuation_le_one_iff _).mp hz⟩⟩, rfl⟩
  · rintro ⟨x',rfl⟩
    exact ⟨V.valuation_le_one x'.x, V.valuation_le_one x'.y, V.valuation_le_one x'.z⟩

lemma size_res (x : Vec V) :
    x.map (IsLocalRing.residue V) = 0 ↔ size V (x.map V.subtype) < 1 := by
  simp only [Vec.ext_iff, Vec.map_x, Vec.map_y, Vec.map_z, Vec.zero_x, Vec.zero_y, Vec.zero_z,
    size_lt, res_zero]

lemma size_data {x : Vec ℝ} (hx : size V x ≤ 1) : size V (data x) ≤ 1 := by
  obtain ⟨x',rfl⟩ := (size_in V).mp hx
  rw [← map_data]
  exact (size_in V).mpr ⟨data x', rfl⟩

lemma res_data (x : Vec V) :
    data (x.map (IsLocalRing.residue V)) = 0 ↔ size V (data (x.map V.subtype)) < 1 := by
  rw [← map_data, size_res, map_data]

lemma unit_coords {x : Vec ℝ} (hx : size V x = 1) (hd : size V (data x) < 1) :
    ν x.x = 1 ∧ ν x.y = 1 ∧ ν x.z = 1 := by
  obtain ⟨x',rfl⟩ := (size_in V).mp hx.le
  have hn := nonzero_coords ((res_data V x').mpr hd)
    (mt (size_res V x').mp (not_lt.mpr hx.ge))
  have eq (a : V) (ha : IsLocalRing.residue V a ≠ 0) : ν (V.subtype a) = 1 :=
    le_antisymm (V.valuation_le_one a) (le_of_not_gt (mt (res_zero V a).mpr ha))
  exact ⟨eq _ hn.1, eq _ hn.2.1, eq _ hn.2.2⟩

lemma val_cubic {a b c r : ℝ} (ha : ν a ≤ 1) (hb : ν b ≤ 1) (hc : ν c ≤ 1)
    (h : ν (cubic a b c r) ≤ 1) : ν r ≤ 1 := by
  by_contra! hn
  have h3 : 1 < ν r ^ 3 := one_lt_pow₀ hn (by decide)
  have h1 : ν (a*r^2) < ν r ^ 3 := by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' ha).trans_lt (pow_lt_pow_right₀ hn (by decide))
  have h2 : ν (b*r) < ν r ^ 3 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' hb).trans_lt
      (by simpa only [pow_one] using pow_lt_pow_right₀ hn (by decide : 1 < 3))
  rw [cubic, add_assoc, add_assoc, V.valuation.map_add_eq_of_lt_left, map_pow] at h
  · exact h3.not_ge h
  · rw [map_pow]
    exact (V.valuation.map_add ..).trans_lt (max_lt h1
      ((V.valuation.map_add ..).trans_lt (max_lt h2 (hc.trans_lt h3))))

lemma val_P {P : ℝ} (hP : P^3 = 7) : ν P ≤ 1 := by
  by_contra! hn
  have h := one_lt_pow₀ hn (by decide : 3 ≠ 0)
  rw [← map_pow, hP] at h
  exact h.not_ge (by simp)

lemma res_bezout {P E r : ℝ} (hP : P^3 = 7) (hE : ν E < 1)
    (hH : ν (Hbar P r E) < 1) (hS : ν (Sbar P r E) < 1) : False := by
  have hp := val_P V hP
  have hp' : P ∈ V := (V.valuation_le_one_iff _).mp hp
  have he' : E ∈ V := (V.valuation_le_one_iff _).mp hE.le
  have hr : ν r ≤ 1 := by
    unfold Hbar at hH
    refine val_cubic V ?_ ?_ ?_ hH.le
    all_goals
      rw [V.valuation_le_one_iff]
      repeat' first
        | assumption
        | apply sub_mem
        | apply add_mem
        | apply mul_mem
        | apply pow_mem
        | exact one_mem _
        | exact ofNat_mem _ _
  let p : V := ⟨P, hp'⟩
  let e : V := ⟨E, he'⟩
  let r' : V := ⟨r, (V.valuation_le_one_iff _).mp hr⟩
  let f := IsLocalRing.residue V
  have hp3 : p^3 = 7 := V.subtype_injective (by rwa [map_pow, map_ofNat])
  have he : f e = 0 := (res_zero V _).mpr hE
  obtain ⟨a, b, hab⟩ := bezout (f p) (f r') (by rw [← map_pow, hp3, map_ofNat])
  have hh : f (Hbar p r' e) = 0 :=
    (res_zero V _).mpr (by rw [map_Hbar]; exact hH)
  have hs : f (Sbar p r' e) = 0 :=
    (res_zero V _).mpr (by rw [map_Sbar]; exact hS)
  rw [map_Hbar, he] at hh
  rw [map_Sbar, he] at hs
  simp [hh, hs] at hab

end OAI.NumberTheory.Beal.Klein.Geo
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_GeometryLocalBound
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Local bound for physical coordinates

Part of the finite exclusion of (3,4,7).

Let P³ = 7. Integral data (K,h,T) implies integrality of P
times the coordinates. Indeed otherwise taking a rescaled vector
we can assume coordinates integral and primitive, with data
after scaling the vector by 1/P reducing to zero. Thus data
itself reduces to zero, forcing unit coordinates. Normalize the
first to one and use the chart. Then E and both Hbar and Sbar
have to be small; impossible by Bézout.

This works at all valuations: P is a unit or small.
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open Phys Vec Mat

private lemma root_cube : root ^ 3 = 7 :=
  Real.rpow_inv_natCast_pow (by norm_num) (by decide)

private lemma root_ne : root ≠ 0 := by unfold root; positivity

variable (V : ValuationSubring ℝ)
local notation "ν" => V.valuation

private lemma chart_impossible (b z : ℝ) (hb : ν b = 1) (hz : ν z = 1)
    (hd : size V (data ((⟨1,b*z^3,z⟩ : Vec ℝ).scale root⁻¹)) < 1) : False := by
  obtain ⟨hk,hh,ht⟩ := (size_lt V).mp hd
  dsimp only [data] at hk hh ht
  obtain ⟨E, hE⟩ : ∃ E, 1+b+b^3*z^7 = root^4*E :=
    ⟨_, (mul_div_cancel₀ _ (pow_ne_zero _ root_ne)).symm⟩
  obtain ⟨r, hr⟩ : ∃ r, b = 2+root^2*r := by
    refine ⟨(b-2)/root^2, ?_⟩
    rw [mul_div_cancel₀ _ (pow_ne_zero _ root_ne)]
    ring
  apply res_bezout V (E := E) (r := r) root_cube
  · rw [K_scale, K_chart, hE, mul_left_comm, inv_pow,
      inv_mul_cancel_left₀ (pow_ne_zero _ root_ne), map_mul, map_pow, hz, one_pow, one_mul] at hk
    exact hk
  · have hu : ∀ x : ℝ, ν (b^2*x) = ν x := by intro x; rw [map_mul, map_pow, hb, one_pow, one_mul]
    rw [h_scale, ← hu, mul_left_comm, h_chart, hE, hr, H_rescale _ _ _ root_cube,
      mul_left_comm, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ root_ne), map_mul,
      Valuation.map_neg, hz, one_mul] at hh
    exact hh
  · have hu : ∀ x : ℝ, ν (b^6*x) = ν x := by intro x; rw [map_mul, map_pow, hb, one_pow, one_mul]
    rw [T_scale, ← hu, mul_left_comm, T_chart, hE, hr, S_rescale _ _ _ root_cube,
      inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ root_ne)] at ht
    exact ht

private lemma stays_small {s : ℝ} (hs : ν s ≤ 1)
    {x : Vec ℝ} (hx : size V (data x) < 1) : size V (data (x.scale s)) < 1 :=
  (size_data_scale V hs x).trans_lt ((mul_le_of_le_one_left' hs).trans_lt hx)

private lemma normalized {v : Vec ℝ} (hv : size V v = 1)
    (hd : size V (data (v.scale root⁻¹)) < 1) : False := by
  have hd' := stays_small V (val_P V root_cube) hd
  rw [Vec.scale_scale_q852, mul_inv_cancel₀ root_ne, Vec.one_scale] at hd'
  obtain ⟨hx,hy,hz⟩ := unit_coords V hv hd'
  have hx0 : v.x ≠ 0 := (map_ne_zero ν).mp (by rw [hx]; exact one_ne_zero)
  let z := v.x⁻¹ * v.z
  let b := (v.x⁻¹ * v.y) / z^3
  have hi : ν (v.x⁻¹) = 1 := by rw [map_inv₀, hx, inv_one]
  have hz' : ν z = 1 := by unfold z; rw [map_mul, hi, hz, one_mul]
  have hz0 : z ≠ 0 := (map_ne_zero ν).mp (by rw [hz']; exact one_ne_zero)
  have hb : ν b = 1 := by
    unfold b
    rw [map_div₀, map_pow, map_mul, hi, hy, hz', one_mul, one_pow, div_one]
  have hv' : v.scale v.x⁻¹ = ⟨1,b*z^3,z⟩ := by
    ext <;> simp [b, hx0, hz0]
    rfl
  apply chart_impossible V b z hb hz'
  rw [← hv', Vec.scale_scale_q852, mul_comm, ← Vec.scale_scale_q852]
  exact stays_small V hi.le hd

private lemma control {v : Vec ℝ} (hv : 1 ≤ size V (v.scale root)) :
    size V (v.scale root) ≤ size V (data v) := by
  by_contra! h
  obtain ⟨s, hs⟩ := V.valuation_surjective (size V (v.scale root))⁻¹
  apply normalized V (v := (v.scale root).scale s)
  · rw [size_scale, hs, inv_mul_cancel₀ (zero_lt_one.trans_le hv).ne']
  rw [Vec.scale_scale_q852 (r := root⁻¹), Vec.scale_scale_q852, mul_comm root⁻¹, mul_assoc,
    inv_mul_cancel₀ root_ne, mul_one]
  apply (size_data_scale V (hs.le.trans (inv_le_one_of_one_le₀ hv)) _).trans_lt
  rw [hs]
  exact (inv_mul_lt_one₀ (zero_lt_one.trans_le hv)).mpr h

private lemma unit_size (h7 : ν 7 = 1) (x : Vec ℝ) :
    size V (x.scale root) = size V x := by
  have h : ν root = 1 := by
    apply le_antisymm (val_P V root_cube)
    by_contra! hn
    have h := pow_lt_one₀ zero_le hn (by decide : 3 ≠ 0)
    rw [← map_pow, root_cube, h7] at h
    exact lt_irrefl _ h
  rw [size_scale, h, one_mul]

lemma physical_int (h7 : ν 7 = 1) {x : Vec ℝ}
    (hx : size V (data x) ≤ 1) : size V x ≤ 1 := by
  rw [← unit_size V h7]
  by_contra! hn
  exact hn.not_ge ((control V hn.le).trans hx)

lemma physical_small (h7 : ν 7 = 1) {x : Vec ℝ}
    (hx : size V (data x) < 1) : size V x < 1 := by
  rw [← unit_size V h7]
  by_contra! hn
  exact hx.not_ge (hn.trans (control V hn))

lemma det_int {a b c : Vec ℝ}
    (ha : size V a ≤ 1) (hb : size V b ≤ 1) (hc : size V c ≤ 1) :
    ν (det ⟨a,b,c⟩) ≤ 1 := by
  obtain ⟨a',rfl⟩ := (size_in V).mp ha
  obtain ⟨b',rfl⟩ := (size_in V).mp hb
  obtain ⟨c',rfl⟩ := (size_in V).mp hc
  change ν (((⟨a',b',c'⟩ : Mat V).map V.subtype).det) ≤ 1
  rw [← map_det]
  exact V.valuation_le_one _

private lemma det_small_of_residue (A : Mat V)
    (h : (A.map (IsLocalRing.residue V)).det = 0) : ν (A.map V.subtype).det < 1 := by
  rwa [← map_det, ← res_zero, map_det]

lemma det_small {a b c : Vec ℝ}
    (ha : size V a < 1) (hb : size V b ≤ 1) (hc : size V c ≤ 1) :
    ν (det ⟨a,b,c⟩) < 1 := by
  obtain ⟨a',rfl⟩ := (size_in V).mp ha.le
  obtain ⟨b',rfl⟩ := (size_in V).mp hb
  obtain ⟨c',rfl⟩ := (size_in V).mp hc
  apply det_small_of_residue V ⟨a',b',c'⟩
  rw [det, map_a]
  dsimp only
  rw [(size_res V _).mpr ha, zero_dot]

/-- At 7, integral data implies the vector scaled by the cube root
of 7 is integral and has residue annihilated by all three polynomials. -/
private lemma at_bad (h7 : ν 7 < 1) {x : Vec ℝ} (hx : size V (data x) ≤ 1) :
    ∃ a : Vec V, a.map V.subtype = x.scale root ∧
      data (a.map (IsLocalRing.residue V)) = 0 := by
  have hp : ν root < 1 := by
    refine lt_of_le_of_ne (val_P V root_cube) (fun h => ?_)
    rw [← root_cube, map_pow, h, one_pow] at h7
    exact lt_irrefl _ h7
  have hs : size V (x.scale root) ≤ 1 := by
    by_contra! hn
    exact hn.not_ge ((control V hn.le).trans hx)
  obtain ⟨a, ha⟩ := (size_in V).mp hs
  refine ⟨a, ha, (res_data V a).mpr ?_⟩
  rw [ha]
  exact (size_data_scale V hp.le _).trans_lt ((mul_le_of_le_one_right zero_le hx).trans_lt hp)

private lemma det_zero {R : Type} [Field R] (h7 : (7:R) = 0) {a b c : Vec R}
    (ha : data a = 0) (hb : data b = 0) (hc : data c = 0) :
    det ⟨a,b,c⟩ = 0 := by
  simp only [det, Vec.dot, cross, line h7 ha, line h7 hb, line h7 hc]
  ring

lemma det_bad (h7 : ν 7 < 1) {a b c : Vec ℝ}
    (ha : size V (data a) ≤ 1) (hb : size V (data b) ≤ 1) (hc : size V (data c) ≤ 1) :
    ν (7 * det ⟨a,b,c⟩) < 1 := by
  obtain ⟨a',ea,ha'⟩ := at_bad V h7 ha
  obtain ⟨b',eb,hb'⟩ := at_bad V h7 hb
  obtain ⟨c',ec,hc'⟩ := at_bad V h7 hc
  rw [← root_cube, ← det_scale_q852]
  change ν (det ⟨a.scale root, b.scale root, c.scale root⟩) < 1
  rw [← ea, ← eb, ← ec]
  apply det_small_of_residue V ⟨a',b',c'⟩
  refine det_zero ?_ ha' hb' hc'
  have h := (res_zero V 7).mpr (by rwa [map_ofNat])
  rwa [map_ofNat] at h

end OAI.NumberTheory.Beal.Klein.Geo
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_GeometryValInteger
attribute [-instance] _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Integrality tests

Part of the finite exclusion of (3,4,7).
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

lemma exists_val {p : ℕ} (hp : p.Prime) :
    ∃ V : ValuationSubring ℝ, V.valuation (p:ℝ) < 1 := by
  let R := (⊥ : Subring ℝ)
  have hI : Ideal.span {(p:R)} ≠ ⊤ := by
    intro he
    obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp (Ideal.span_singleton_eq_top.mp he)
    obtain ⟨n, hn⟩ := Subring.mem_bot.mp a.2
    have hs : (p:ℝ)*(n:ℝ) = 1 := by
      rw [hn]
      have h := congrArg R.subtype ha
      rw [map_mul, map_natCast, map_one] at h
      exact h
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit
      (isUnit_iff_exists_inv.mpr ⟨n, by exact_mod_cast hs⟩)
  obtain ⟨V, _, h⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  exact ⟨V, V.mem_nonunits_iff.mp (h ⟨(p:R), Ideal.subset_span rfl, map_natCast ..⟩)⟩

variable (V : ValuationSubring ℝ)
local notation "ν" => V.valuation

lemma unit_of_coprime {p n : ℤ} (hv : ν (p:ℝ) < 1) (hc : IsCoprime p n) : ν (n:ℝ) = 1 := by
  obtain ⟨a,b,hab⟩ := hc
  refine le_antisymm (valCast V n) ?_
  by_contra! hn
  have ha : ν ((a:ℝ)*(p:ℝ)) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (valCast V a)).trans_lt hv
  have hb : ν ((b:ℝ)*(n:ℝ)) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (valCast V b)).trans_lt hn
  have h := (V.valuation.map_add ..).trans_lt (max_lt ha hb)
  rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, hab, Int.cast_one, map_one] at h
  exact lt_irrefl _ h

lemma dvd_of_small {p : ℕ} (hp : p.Prime) (hv : ν (p:ℝ) < 1)
    {n : ℤ} (hn : ν (n:ℝ) < 1) : (p:ℤ) ∣ n := by
  by_contra h
  exact hn.ne (unit_of_coprime V (by simpa using hv)
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr h))

lemma val_prime {p q : ℕ} (hp : p.Prime) (hv : ν (p:ℝ) < 1)
    (hq : q.Prime) (hne : p ≠ q) : ν (q:ℝ) = 1 := by
  by_contra h
  have hn : ν (q:ℝ) < 1 :=
    lt_of_le_of_ne (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) h
  have hd := dvd_of_small V hp hv (n := (q:ℤ)) (by simpa using hn)
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (by exact_mod_cast hd))

lemma denom_step {p : ℕ} (hp : p.Prime) {d : ℤ} (h : (p:ℤ)*d ≠ 0) :
    d.natAbs < ((p:ℤ)*d).natAbs := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt
    (Int.natAbs_pos.mpr (right_ne_zero_of_mul h))

/-- Rational x is integral if p*x reduces to zero at valuations above p, for every p. -/
lemma isZ {x : ℝ}
    (hq : ∃ d : ℤ, d ≠ 0 ∧ IsZ ((d:ℝ) * x))
    (hv : ∀ p : ℕ, p.Prime → ∀ W : ValuationSubring ℝ, W.valuation (p:ℝ) < 1 →
      W.valuation ((p:ℝ) * x) < 1) : IsZ x := by
  obtain ⟨d, ⟨hd, n, hn⟩, hmin⟩ :=
    (measure Int.natAbs).wf.has_min {d | d ≠ 0 ∧ IsZ ((d:ℝ) * x)} hq
  by_cases h1 : d.natAbs = 1
  · rcases Int.natAbs_eq_iff.mp h1 with rfl | rfl
    · exact ⟨n, by simpa using hn⟩
    · exact ⟨-n, by simpa using congrArg Neg.neg hn⟩
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
  obtain ⟨e,rfl⟩ := Int.natCast_dvd.mpr hpd
  obtain ⟨W,hW⟩ := exists_val hp
  obtain ⟨m,rfl⟩ : (p:ℤ) ∣ n := dvd_of_small W hp hW (by
    rw [← hn, Int.cast_mul, Int.cast_natCast, mul_comm (p:ℝ), mul_assoc, map_mul]
    exact (mul_le_of_le_one_left' (valCast W e)).trans_lt (hv p hp W hW))
  rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc] at hn
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  exact False.elim (hmin e ⟨right_ne_zero_of_mul hd, m, mul_left_cancel₀ hp0 hn⟩
    (denom_step hp hd))

lemma val_le_of_z {x : ℝ} (hx : IsZ x) : ν x ≤ 1 := by
  obtain ⟨n,rfl⟩ := hx
  exact valCast V n

end OAI.NumberTheory.Beal.Klein.Geo
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_GeometryCanonical
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Canonical lattice lemma

Part of the finite exclusion of (3,4,7).

If `L` is a matrix of volume 1 passing `Test` on its lattice, then

* `Gamma L` contains the lattice;
* volumes in `Gamma L` have denominator dividing 108;
* `Gamma L` is additive;
* the good-prime test holds.

The proof uses valuations of ℝ. Integrality at 7 for additivity
comes by multiplying by 108 to return to the lattice.
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open Phys Vec Mat

private lemma z_mul {x y : ℝ} (hx : IsZ x) (hy : IsZ y) : IsZ (x*y) := by
  obtain ⟨n,rfl⟩ := hx
  obtain ⟨m,rfl⟩ := hy
  exact ⟨n*m, (Int.cast_mul ..).symm⟩

private lemma test_val {x : Vec ℝ} (hx : Test x) (V : ValuationSubring ℝ) :
    size V (data x) ≤ 1 :=
  (size_le V).mpr ⟨val_le_of_z V hx.1, val_le_of_z V hx.2.1, val_le_of_z V hx.2.2⟩

private lemma val_delta (V : ValuationSubring ℝ) : V.valuation delta ≤ 1 := by
  by_contra! h
  have h' := one_lt_pow₀ h (by decide : 2 ≠ 0)
  rw [← map_pow, delta_sq] at h'
  exact h'.not_ge (by simp)

private lemma vol108 (A : Mat ℝ) : 108 * A.vol = delta * A.det := by
  rw [← A.vol_mul_delta, ← delta_sq]
  ring

variable {L : Mat ℝ} {x y : Vec ℝ}

lemma gamma_lattice (hL : Ready L) (hx : InL L x) : Gamma L x :=
  ⟨hx.inQ, hL.test _ hx⟩

lemma gamma_cols (hL : Ready L) : L.Cols (Gamma L) :=
  ⟨gamma_lattice hL (InL.a _), gamma_lattice hL (InL.b _), gamma_lattice hL (InL.c _)⟩

/-- Volumes in Gamma have denominator dividing 108. -/
lemma gamma_vol (hL : Ready L) {A : Mat ℝ} (h : A.Cols (Gamma L)) :
    IsZ (108 * A.vol) := by
  apply isZ
  · obtain ⟨n,d,hd,e⟩ := InQ.vol (X := A) ⟨h.1.1, h.2.1.1, h.2.2.1⟩ hL.vol
    refine ⟨d, hd, 108*n, ?_⟩
    push_cast
    rw [← e]
    ring
  intro p hp V hV
  rw [vol108, mul_left_comm, map_mul]
  apply (mul_le_of_le_one_left' (val_delta V)).trans_lt
  have ha := test_val h.1.2 V
  have hb := test_val h.2.1.2 V
  have hc := test_val h.2.2.2 V
  by_cases he : p = 7
  · subst p
    norm_num only [Nat.cast_ofNat] at *
    exact det_bad V hV ha hb hc
  · have hv : V.valuation 7 = 1 := by
      simpa only [Nat.cast_ofNat] using val_prime V hp hV (by norm_num) he
    rw [map_mul]
    refine (mul_le_of_le_one_right zero_le ?_).trans_lt hV
    exact
      (det_int V (physical_int V hv ha) (physical_int V hv hb) (physical_int V hv hc))

/-- Cramer's rule with cyclic volumes as coordinates. -/
lemma cramer {A : Mat ℝ} {v : Vec ℝ} {s : ℝ}
    (ha : IsZ (s * vol ⟨v,A.b,A.c⟩))
    (hb : IsZ (s * vol ⟨v,A.c,A.a⟩))
    (hc : IsZ (s * vol ⟨v,A.a,A.b⟩)) :
    InL A (v.scale (s*A.vol)) := by
  obtain ⟨a, ea⟩ := ha
  obtain ⟨b, eb⟩ := hb
  obtain ⟨c, ec⟩ := hc
  refine ⟨⟨a,b,c⟩, ?_⟩
  have he : (⟨a,b,c⟩ : Vec ℤ).cast = (A.adj.mulVec v).scale (s/delta) := by
    simp only [Mat.vol, det] at ea eb ec
    rw [adj, transpose_mulVec]
    ext <;> simp [← ea, ← eb, ← ec, Vec.dot_comm v] <;> ring
  rw [he, mulVec_scale, mulVec_mulVec, mul_adj_self_q852, scale_mulVec_q852, one_mulVec, Vec.scale_scale_q852]
  rw [Mat.vol]
  congr 1
  ring

lemma gamma_coord (hL : Ready L) {A : Mat ℝ} (h : A.Cols (Gamma L)) (hx : Gamma L x) :
    InL A (x.scale (108 * A.vol)) :=
  cramer (gamma_vol hL ⟨hx,h.2.1,h.2.2⟩) (gamma_vol hL ⟨hx,h.2.2,h.1⟩)
    (gamma_vol hL ⟨hx,h.1,h.2.1⟩)

/-- Characterization: to be in Gamma is to be in the 1/108-scaled
lattice with additional local integrality in *physical coordinates*
at 2 and 3. -/
lemma gamma_iff (hL : Ready L) :
    Gamma L x ↔ InL L (x.scale (108:ℝ)) ∧
      ∀ p : ℕ, p.Prime → p ≤ 3 → ∀ V : ValuationSubring ℝ,
        V.valuation (p:ℝ) < 1 → size V x ≤ 1 := by
  constructor
  · intro hx
    constructor
    · simpa only [hL.vol, mul_one] using gamma_coord hL (gamma_cols hL) hx
    intro p hp hs V hv
    exact physical_int V (by
      simpa only [Nat.cast_ofNat] using
        val_prime V hp hv (q := 7) (by norm_num) (by omega)) (test_val hx.2 V)
  rintro ⟨hl, hs⟩
  refine ⟨⟨108, by decide, by simpa only [Int.cast_ofNat] using hl⟩, ?_⟩
  obtain ⟨hk,hh,ht⟩ := hL.test _ hl
  rw [K_scale] at hk
  rw [h_scale] at hh
  rw [T_scale] at ht
  have aux {a : ℝ} {n : ℕ} (ha : IsZ (108^n * a))
      (hval : ∀ V : ValuationSubring ℝ, size V (data x) ≤ 1 → V.valuation a ≤ 1) :
      IsZ a := by
    apply isZ ⟨108^n, pow_ne_zero _ (by decide), by simpa only [Int.cast_pow, Int.cast_ofNat]⟩
    intro p hp V hv
    rw [map_mul]
    refine (mul_le_of_le_one_right zero_le ?_).trans_lt hv
    by_cases hb : p ≤ 3
    · exact hval V (size_data V (hs p hp hb V hv))
    have hv2 := val_prime V hp hv (q := 2) (by norm_num) (by omega)
    have hv3 := val_prime V hp hv (q := 3) (by norm_num) (by omega)
    simp only [Nat.cast_ofNat] at hv2 hv3
    have h108 : V.valuation 108 = 1 := by
      rw [show (108:ℝ)=2^2*3^3 by norm_num, map_mul, map_pow, map_pow, hv2, hv3,
        one_pow, one_pow, one_mul]
    have hv' := val_le_of_z V ha
    rwa [map_mul, map_pow, h108, one_pow, one_mul] at hv'
  exact ⟨aux hk (fun V h => ((size_le V).mp h).1),
    aux hh (fun V h => ((size_le V).mp h).2.1),
    aux ht (fun V h => ((size_le V).mp h).2.2)⟩

lemma gamma_add (hL : Ready L) (hx : Gamma L x) (hy : Gamma L y) : Gamma L (x+y) := by
  obtain ⟨lx,mx⟩ := (gamma_iff hL).mp hx
  obtain ⟨ly,my⟩ := (gamma_iff hL).mp hy
  apply (gamma_iff hL).mpr
  rw [Vec.scale_add]
  exact ⟨lx.add ly, fun p hp hb V hv => size_add V (mx p hp hb V hv) (my p hp hb V hv)⟩

lemma gamma_scale (hL : Ready L) (hx : Gamma L x) (n : ℤ) : Gamma L (x.scale (n:ℝ)) := by
  obtain ⟨lx,mx⟩ := (gamma_iff hL).mp hx
  apply (gamma_iff hL).mpr
  constructor
  · rw [Vec.scale_scale_q852, mul_comm, ← Vec.scale_scale_q852]
    exact lx.scale n
  intro p hp hb V hv
  rw [size_scale]
  exact (mul_le_of_le_one_left zero_le (valCast V n)).trans (mx p hp hb V hv)

lemma gamma_comb (hL : Ready L) {A : Mat ℝ} (h : A.Cols (Gamma L)) (v : Vec ℤ) :
    Gamma L (A.mulVec v.cast) :=
  gamma_add hL
    (gamma_add hL (gamma_scale hL h.1 v.x) (gamma_scale hL h.2.1 v.y))
    (gamma_scale hL h.2.2 v.z)

/-- Good prime test: for p≥5 other than 7, if the data are integers
divisible by p, scaling the vector by 1/p preserves data integrality. -/
lemma good {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hp7 : p ≠ 7)
    (hL : Ready L) (hq : InQ L x)
    (ht : IsZ (K x / p) ∧ IsZ (h x / p) ∧ IsZ (T x / p)) :
    Test (x.scale (p:ℝ)⁻¹) := by
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hx : Gamma L x := by
    have aux {a : ℝ} (ha : IsZ (a/p)) : IsZ a := by
      rw [← div_mul_cancel₀ a hp0]
      exact z_mul ha ⟨(p:ℤ), by simp⟩
    exact ⟨hq, aux ht.1, aux ht.2.1, aux ht.2.2⟩
  suffices Gamma L (x.scale (p:ℝ)⁻¹) from this.2
  apply (gamma_iff hL).mpr
  constructor
  swap
  · intro q hq' hb V hv
    rw [size_scale, map_inv₀, val_prime V hq' hv hp (by omega), inv_one, one_mul]
    exact ((gamma_iff hL).mp hx).2 q hq' hb V hv
  obtain ⟨V, hv⟩ := exists_val hp
  have hv7 : V.valuation 7 = 1 := by
    simpa only [Nat.cast_ofNat] using val_prime V hp hv (by norm_num) hp7
  have hxs : size V x < 1 := by
    apply physical_small V hv7
    have aux {a : ℝ} (ha : IsZ (a/p)) : V.valuation a < 1 := by
      rw [← div_mul_cancel₀ a hp0, map_mul]
      exact (mul_le_of_le_one_left' (val_le_of_z V ha)).trans_lt hv
    exact (size_lt V).mpr ⟨aux ht.1, aux ht.2.1, aux ht.2.2⟩
  -- Mixed volumes with first column x have an extra p.
  have vz {b c} (hb : Gamma L b) (hc : Gamma L c) :
      IsZ ((108 * (p:ℝ)⁻¹) * vol ⟨x,b,c⟩) := by
    obtain ⟨n,hn⟩ := gamma_vol hL (A := ⟨x,b,c⟩) ⟨hx,hb,hc⟩
    obtain ⟨m,rfl⟩ := dvd_of_small V hp hv (n := n) (by
      rw [← hn, vol108, map_mul]
      exact (mul_le_of_le_one_left' (val_delta V)).trans_lt (det_small V hxs
        (physical_int V hv7 (test_val hb.2 V)) (physical_int V hv7 (test_val hc.2 V))))
    refine ⟨m, ?_⟩
    rw [mul_comm 108, mul_assoc, hn, Int.cast_mul, Int.cast_natCast, inv_mul_cancel_left₀ hp0]
  obtain ⟨ha,hb,hc⟩ := gamma_cols hL
  have h := cramer (A := L) (vz hb hc) (vz hc ha) (vz ha hb)
  rw [hL.vol, mul_one] at h
  rwa [Vec.scale_scale_q852]

end OAI.NumberTheory.Beal.Klein.Geo
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_GeometrySaturation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## The mod-p saturation test

Part of the finite exclusion of (3,4,7).
-/

section
noncomputable section

namespace OAI.NumberTheory.Beal.Klein.Geo
set_option autoImplicit false
open scoped Classical

open Vec Mat
variable {L X : Mat ℝ} {p : ℕ}

private lemma residue_decomp (hp : 0 < p) (v : ℤ) :
    ∃ (r : ℕ) (q : ℤ), r < p ∧ (v:ℝ) = r + (p:ℝ) * q := by
  let r := (v % (p:ℤ)).toNat
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp
  have hr : (r:ℤ) = v % (p:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')
  refine ⟨r, v / (p:ℤ), ?_, ?_⟩
  · have h : (r:ℤ) < p := by rw [hr]; exact Int.emod_lt_of_pos _ hp'
    exact_mod_cast h
  · have h : v = r + (p:ℤ) * (v / (p:ℤ)) := by rw [hr, Int.emod_add_mul_ediv]
    exact_mod_cast h

private lemma gamma_neg (hL : Ready L) {x} (hx : Gamma L x) : Gamma L (-x) := by
  simpa only [Int.cast_neg, Int.cast_one, neg_scale, Vec.one_scale] using gamma_scale hL hx (-1)

/-- If X is blocked and a vector of Gamma is in the lattice after
multiplying by p, it was already in the lattice (of X). -/
lemma saturate (hL : Ready L) (hX : X.Cols (Gamma L)) (hp : 0 < p)
    (hb : Blocked X p) {x} (hx : Gamma L x)
    (h : InL X (x.scale (p:ℝ))) : InL X x := by
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  obtain ⟨v, hv⟩ := h
  obtain ⟨a,f,ha,ea⟩ := residue_decomp hp v.x
  obtain ⟨b,g,hhb,eb⟩ := residue_decomp hp v.y
  obtain ⟨c,k,hc,ec⟩ := residue_decomp hp v.z
  let w : Vec ℤ := ⟨f,g,k⟩
  have e : v.cast = (⟨a,b,c⟩ : Vec ℝ) + w.cast.scale (p:ℝ) := Vec.ext ea eb ec
  rw [e, mulVec_add, mulVec_scale] at hv
  have eq : (X.mulVec ⟨a,b,c⟩).scale (p:ℝ)⁻¹ + X.mulVec w.cast = x := by
    have h' := congrArg (Vec.scale (p:ℝ)⁻¹) hv
    simpa only [Vec.scale_add, Vec.scale_scale_q852, inv_mul_cancel₀ hp', Vec.one_scale] using h'
  obtain ⟨rfl,rfl,rfl⟩ := hb a b c ha hhb hc (by
    rw [eq_sub_iff_add_eq.mpr eq, sub_eq_add_neg]
    exact (gamma_add hL hx (gamma_neg hL (gamma_comb hL hX w))).2)
  simp only [Nat.cast_zero] at eq
  change (X.mulVec 0).scale _ + _ = x at eq
  exact ⟨w, by simpa using eq⟩

private lemma covers_basic (hL : Ready L) (hX : X.Cols (Gamma L)) {d n : ℤ}
    (h : X.vol * d = n) : Covers L X (108*n) := by
  intro x hx
  have hx' := gamma_coord hL hX (gamma_scale hL hx d)
  rwa [Int.cast_mul, Int.cast_ofNat, ← h, ← mul_assoc, ← Vec.scale_scale_q852]

private lemma peel (hL : Ready L) (hX : X.Cols (Gamma L)) (hp : 0 < p)
    (hb : Blocked X p) {m : ℤ}
    (h : Covers L X ((p:ℤ)*m)) : Covers L X m := by
  intro x hx
  apply saturate hL hX hp hb (gamma_scale hL hx m)
  rw [Vec.scale_scale_q852, ← Int.cast_natCast (R := ℝ) p, ← Int.cast_mul]
  exact h x hx

private lemma basis (hL : Ready L) {m d n : ℤ} (h : Covers L X m)
    (hv : X.vol * d = n) :
    ∃ U : Mat ℤ, X * U.cast = L.scale (m:ℝ) ∧ n * U.det = m^3 * d := by
  obtain ⟨ga,gb,gc⟩ := gamma_cols hL
  obtain ⟨a,ea⟩ := h _ ga
  obtain ⟨b,eb⟩ := h _ gb
  obtain ⟨c,ec⟩ := h _ gc
  let U : Mat ℤ := ⟨a,b,c⟩
  have e : X * U.cast = L.scale (m:ℝ) := Mat.ext ea eb ec
  refine ⟨U,e,?_⟩
  have e' : (n:ℝ) * U.det = (m:ℝ)^3 * d := by
    rw [← hv, mul_right_comm, ← vol_mul_int, e, vol_scale, hL.vol, mul_one]
  exact_mod_cast e'

/-- If X is blocked at p, its volume cannot have positive p-order. -/
lemma obstruction {n d : ℤ}
    (hL : Ready L) (hX : X.Cols (Gamma L))
    (hp : p.Prime) (hb : Blocked X p)
    (hv : X.vol * d = n) (hn : n ≠ 0) (hpn : (p:ℤ) ∣ n) (hpd : ¬(p:ℤ) ∣ d) :
    False := by
  obtain ⟨m, ⟨hm,hc⟩, hmin⟩ :=
    (measure Int.natAbs).wf.has_min {m | m ≠ 0 ∧ Covers L X m}
      ⟨_, mul_ne_zero (by decide) hn, covers_basic hL hX hv⟩
  obtain ⟨U, _, hdet⟩ := basis hL hc hv
  have hdvd : (p:ℤ) ∣ m^3 * d := by rw [← hdet]; exact dvd_mul_of_dvd_left hpn _
  have hp' := Nat.prime_iff_prime_int.mp hp
  obtain ⟨k,rfl⟩ := hp'.dvd_of_dvd_pow ((hp'.dvd_or_dvd hdvd).resolve_right hpd)
  exact hmin k ⟨right_ne_zero_of_mul hm, peel hL hX hp.pos hb hc⟩ (denom_step hp hm)

private lemma content_dvd_det (U : Mat ℤ) : (U.a.content : ℤ) ∣ U.det := by
  have h : (U.a.content : ℤ) ∣ U.a.x.gcd U.a.y := by
    exact_mod_cast (Nat.gcd_dvd_left (U.a.x.gcd U.a.y) U.a.z.natAbs)
  have hz : (U.a.content : ℤ) ∣ U.a.z :=
    Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  exact dvd_add (dvd_add
    (dvd_mul_of_dvd_left (h.trans (Int.gcd_dvd_left ..)) _)
    (dvd_mul_of_dvd_left (h.trans (Int.gcd_dvd_right ..)) _))
    (dvd_mul_of_dvd_left hz _)

/-- If X is blocked at 2 and 3 with volume 1/d, its lattice contains Gamma.
In particular this gives coordinates of L's first basis vector. -/
lemma coords {d : ℤ}
    (hL : Ready L) (hX : X.Cols (Gamma L))
    (hv : X.vol * d = 1) (b2 : Blocked X 2) (b3 : Blocked X 3) :
    ∃ u : Vec ℤ, X.mulVec u.cast = L.a ∧ (u.content : ℤ) ∣ d := by
  have hv' : X.vol * d = ((1:ℤ):ℝ) := by simpa using hv
  have hc : Covers L X 1 := by
    iterate 2 apply peel hL hX (by decide) b2
    iterate 3 apply peel hL hX (by decide) b3
    exact covers_basic hL hX hv'
  obtain ⟨U, e, ed⟩ := basis hL hc hv'
  simp only [Int.cast_one, Mat.one_scale] at e
  rw [one_mul, one_pow, one_mul] at ed
  exact ⟨U.a, congrArg Mat.a e, ed ▸ content_dvd_det U⟩

end OAI.NumberTheory.Beal.Klein.Geo
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_Geometry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Lattice and geometry for the Klein argument

Part of the finite exclusion of (3,4,7).

* `RealGeometry` finds short vectors using only oriented basis changes.
* `Geometry/Chart`, `Geometry/Lift` implement the IVT construction.
* `Geometry/{Fibre,Val,LocalBound}` control physical coordinates at valuations of ℝ.
  We use an explicit Bézout identity in the chart, uniformly at all primes including 7
  by rescaling by a cube root of 7.
* `Geometry/ValInteger`, `Geometry/Canonical` give the canonical lattice lemma.
  Gamma is the 1/108-scaled lattice intersected with local physical lattices at 2 and 3
  (`Geo.gamma_iff`).
* `Geometry/Saturation` gives consequences of the mod-p saturation test.
-/

namespace OAI.NumberTheory.Beal.Klein

theorem geometryTheory [PhysicalTheory] : GeometryTheory where
  lift := Geo.lift
  short L h := by
    obtain ⟨U, hU, h1, h2⟩ := hermite L (by rw [Mat.det_of_vol_q852 h, delta_sq])
    exact ⟨U, hU, h1, fun hx => h2 (hx.trans (PhysicalTheory.upper _).1)⟩
  good := Geo.good
  obstruction := Geo.obstruction
  coords := Geo.coords

end OAI.NumberTheory.Beal.Klein
end

section
-- module Solutions.OAIQ852BL.Beal_Klein_Signature347
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# (3,4,7) after the height bound

-/

namespace OAI.NumberTheory.Beal.Klein

/-- No primitive solution to U⁴ + V³ = Z⁷ in nonzero signed integers
with height ≤ 2²⁴⁰. -/
theorem finite347 : HeightExclusion := by
  have := physicalTheory_q852
  have := geometryTheory
  intro u v z eqn hu hv hz gcd ub vb zb
  exact Elimination.conclude Sieve.boxGoal_q852 (Initial.candidateGoal_q852 Sieve.siftGoal_q852)
    Elimination.verified_q852 ⟨u, v, z, eqn, hu, hv, hz, gcd, ub, vb, zb⟩

end OAI.NumberTheory.Beal.Klein
end

section
-- module Solutions.OAIQ852BL.Beal_PrimitiveSum
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Shared interface for estimates on primitive sums -/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Real

variable {a b c k m : ℕ}

lemma Full.mono (h : Full k a) (le : m ≤ k) : Full m a :=
  fun p hp hd => le.trans (h p hp hd)

lemma Full.pow (h : 0 < a) (k : ℕ) : Full k (a^k) := by
  intro p hp hd
  have ha := hp.dvd_of_dvd_pow hd
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  exact Nat.le_mul_of_pos_right k (hp.factorization_pos_of_dvd h.ne' ha)

namespace PrimitiveSum

lemma acb (h : PrimitiveSum a b c) : PrimitiveSum a c b :=
  ⟨h.a_pos, h.c_pos, h.b_pos, h.ac, h.bc.symm, h.ab, by have := h.eqn; omega⟩

lemma bca (h : PrimitiveSum a b c) : PrimitiveSum b c a := h.bac_q852.acb
lemma cba (h : PrimitiveSum a b c) : PrimitiveSum c b a := h.bca.bac_q852

lemma a_le (h : PrimitiveSum a b c) : a ≤ b+c := by have := h.eqn; omega

end PrimitiveSum

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Cubic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary cubic forms

Polynomial identities in a normalization useful for Mordell's correspondence.
In addition to the cubic `F`, we use the Hessian quadratic form `H` and the
associated cubic `G`. Our main tool is a two-vector identity `bracket` expressing
the determinant of the values of `F,G` on a pair in terms of the Hessian and the
determinant of the pair.
-/

set_option autoImplicit false

section

namespace OAI.NumberTheory.Beal.Mordell

variable {R : Type*} [CommRing R]

namespace Cubic

variable (f : Cubic R)

variable (hf : f.Valid) (p q t : R × R)

theorem polar :
    f.H t * f.h p q = f.h p t * f.h q t - f.disc * det p t * det q t := by
  unfold H h disc det
  grobner

theorem dot_sq :
    f.h p q ^ 2 = f.H p * f.H q + f.disc * det p q ^ 2 := by
  have := f.polar p p q
  unfold H at *
  grobner

namespace Valid
variable {f}
include hf

theorem bracket :
    f.F q * f.G p - f.F p * f.G q =
      det p q * (3 * f.H p * f.H q + 4 * f.disc * det p q ^ 2) := by
  unfold F G H h adj disc A C det
  unfold Valid at hf
  grobner

theorem syzygy :
    f.G p ^ 2 = f.H p ^ 3 + f.disc * f.F p ^ 2 := by
  unfold F G H h adj disc A C
  unfold Valid at hf
  grobner

end Valid

theorem F_one : f.F (1, 0) = f.a := by unfold F; grobner
theorem H_one : f.H (1, 0) = f.A := by simp [H, h]
theorem G_one : f.G (1, 0) = f.g := by unfold G g h adj; grobner

theorem trans_a : (f.trans p q).a = f.F p := rfl
theorem trans_B : (f.trans p q).B = det p q ^ 2 * f.h p q := rfl

theorem trans_F : (f.trans p q).F t = f.F (combo p q t) := by
  unfold trans combo F det adj
  grobner

namespace Valid
variable {f}
include hf

theorem trans_valid : (f.trans p q).Valid := by
  unfold Valid at *
  unfold trans det adj F h A C
  grobner

theorem trans_A : (f.trans p q).A = det p q ^ 2 * f.H p := by
  unfold Valid at hf
  unfold A trans det adj F H h A C
  grobner

theorem trans_C : (f.trans p q).C = det p q ^ 2 * f.H q := by
  unfold Valid at hf
  unfold C trans det adj F H h A C
  grobner

theorem trans_H : (f.trans p q).H t = det p q ^ 2 * f.H (combo p q t) := by
  rw [H, h, hf.trans_A, trans_B, hf.trans_C]
  unfold H h combo
  grobner

theorem trans_disc : (f.trans p q).disc = (det p q ^ 2) ^ 3 * f.disc := by
  rw [disc, hf.trans_A, trans_B, hf.trans_C]
  have := f.dot_sq p q
  grobner

theorem trans_g : (f.trans p q).g = det p q ^ 3 * f.G p := by
  rw [g, hf.trans_A, trans_B, trans_a]
  have hh : f.F p = det (f.adj p) p := by unfold F det adj; grobner
  rw [hh]
  unfold G trans H h det
  grobner

end Valid

theorem trans_shear_b (k : R) :
    (f.trans p (combo p q (k, 1))).b = (f.trans p q).b + k * (f.trans p q).a := by
  unfold trans det adj F combo
  grobner

theorem trans_shear_c (k : R) :
    (f.trans p (combo p q (k, 1))).c =
      (f.trans p q).c + k * (2 * (f.trans p q).b) + k ^ 2 * (f.trans p q).a := by
  unfold trans det adj F combo
  grobner

end Cubic

end OAI.NumberTheory.Beal.Mordell
end
end

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Reduction
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reduction of binary cubic forms

Given a valid binary cubic over ℤ of (normalized) discriminant `z ≠ 0`, find a
basis normalizing the signs and shear, with first vector `p` satisfying
`3 H(p)² ≤ 4 |z|` and `27 F(p)⁴ ≤ 256 |z|`.

We use a positive definite metric of determinant `|z|` (a version of the Julia
quadratic): if `r` represents a real root, take

    (h(r,p)² + |z| det(r,p)²) / H(r).

We apply the dimension-two Hermite bound (using Mathlib's modular fundamental
domain), keeping the numerator to avoid division. Estimates are immediate from
the bracket identity.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Mordell

open UpperHalfPlane

private theorem hermite {v w : ℂ} {d : ℝ}
    (hw : w.im * v.re - w.re * v.im = d) (hd : 0 < d) :
    ∃ p q : ℤ × ℤ, det p q = 1 ∧
      3 * (Complex.normSq (p.1 * v + p.2 * w)) ^ 2 ≤ 4 * d ^ 2 := by
  have hv : v ≠ 0 := by
    intro h
    simp [h] at hw
    exact hd.ne hw
  have hi : (w / v).im = d / Complex.normSq v := by
    rw [Complex.div_im, ← sub_div, hw]
  let z : ℍ := ⟨w / v, hi.symm ▸ div_pos hd (Complex.normSq_pos.mpr hv)⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  refine ⟨(g 1 1, g 1 0), (g 0 1, g 0 0), ?_, ?_⟩
  · simpa only [det, Matrix.det_fin_two, mul_comm] using g.property
  · have hx := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg
    have hz : z.im = _ := hi
    rw [ModularGroup.im_smul_eq_div_normSq, hz, div_div, div_pow, ← mul_div_assoc,
      le_div_iff₀ (pow_pos (mul_pos (Complex.normSq_pos.mpr hv)
        (normSq_denom_pos _ z.im_ne_zero)) _), ← map_mul, ModularGroup.denom_apply] at hx
    rw [show v * (g 1 0 * (z : ℂ) + g 1 1) = g 1 1 * v + g 1 0 * w by
          change v * (_ * (w / v) + _) = _
          field_simp
          ring] at hx
    exact hx

namespace Cubic

private theorem real_root {f : Cubic ℝ} (hf : f.Valid) (hz : f.disc ≠ 0) :
    ∃ r, f.F r = 0 ∧ 0 < f.H r := by
  let u (x : ℝ) := f.F (x, 1 - x ^ 2)
  have hc : Continuous u := by unfold u F; fun_prop
  have hv : 0 ∈ Set.uIcc (u (-1)) (u 1) := by
    rw [show u (-1) = -u 1 by unfold u F; ring, Set.mem_uIcc]
    grind
  obtain ⟨x, -, hx⟩ := intermediate_value_uIcc hc.continuousOn hv
  let r := (x, 1 - x ^ 2)
  change f.F r = 0 at hx
  refine ⟨r, hx, ?_⟩
  have hs := hf.syzygy r
  rw [hx, zero_pow (by decide), mul_zero, add_zero] at hs
  have hb := hf.bracket r (-1, x)
  rw [hx, show det r (-1, x) = 1 by unfold det r; ring] at hb
  apply (show Odd 3 by decide).pow_pos_iff.mp
  rw [← hs]
  exact sq_pos_of_ne_zero (by grind)

private theorem short_bounds {f : Cubic ℝ} (hf : f.Valid) (hz : f.disc ≠ 0) {r p : ℝ × ℝ}
    (hr : f.F r = 0) (hh : 0 < f.H r)
    (hq : 3 * (f.h r p ^ 2 + |f.disc| * det r p ^ 2) ^ 2 ≤ 4 * |f.disc| * f.H r ^ 2) :
    3 * f.H p ^ 2 ≤ 4 * |f.disc| ∧ 27 * f.F p ^ 4 ≤ 256 * |f.disc| := by
  let u := f.h r p ^ 2
  let v := f.disc * det r p ^ 2
  have hu : 0 ≤ u := sq_nonneg _
  have hv : |v| = |f.disc| * det r p ^ 2 := by rw [abs_mul, abs_sq]
  rw [← hv] at hq
  have hu' : u = f.H r * f.H p + v := f.dot_sq r p
  constructor
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos hh)
    apply le_trans _ hq
    rw [mul_assoc, ← mul_pow, mul_comm (f.H p), ← sub_eq_iff_eq_add.mpr hu']
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← sq_abs]
    gcongr
    simpa [abs_of_nonneg hu] using abs_sub u v
  have he : |f.disc| * f.F p ^ 2 * f.H r ^ 3 ≤ 2 * (u + |v|) ^ 3 := by
    calc
      _ = |v| * (3 * u + v) ^ 2 := by
        rw [hv, hu']
        have hb := hf.bracket r p
        have hs := hf.syzygy r
        rw [hr] at hb hs
        dsimp only [v]
        clear * - hb hs
        grobner
      _ ≤ |v| * (3 * u + |v|) ^ 2 := by
        rw [← sq_abs]
        gcongr
        simpa [abs_of_nonneg hu] using abs_add_le (3 * u) v
      _ ≤ _ := by
        have k : 0 ≤ (u - |v|) ^ 2 * (2 * u + |v|) := by positivity
        linear_combination k
  change 3 * (u + |v|) ^ 2 ≤ _ at hq
  apply le_of_mul_le_mul_right _ (show 0 < |f.disc| ^ 2 * f.H r ^ 6 by positivity)
  linear_combination 27 * (pow_le_pow_left₀ (by positivity) he 2) +
    4 * (pow_le_pow_left₀ (by positivity) hq 3)

private theorem short_real {f : Cubic ℝ} (hf : f.Valid) (hz : f.disc ≠ 0) :
    ∃ p q : ℤ × ℤ, det p q = 1 ∧
      3 * f.H (p.1, p.2) ^ 2 ≤ 4 * |f.disc| ∧ 27 * f.F (p.1, p.2) ^ 4 ≤ 256 * |f.disc| := by
  obtain ⟨r, hr, hh⟩ := real_root hf hz
  let e (t : ℝ × ℝ) : ℂ := ⟨f.h r t, √|f.disc| * det r t⟩
  obtain ⟨p, q, hp, hq⟩ := hermite (v := e (1, 0)) (w := e (0, 1))
    (d := √|f.disc| * f.H r) (by dsimp [e, H, h, det]; grobner) (by positivity)
  refine ⟨p, q, hp, short_bounds hf hz hr hh ?_⟩
  have he : p.1 * e (1, 0) + p.2 * e (0, 1) = e (p.1, p.2) := by
    apply Complex.ext <;> simp [e, h, det] <;> grobner
  rw [mul_pow, Real.sq_sqrt (abs_nonneg _), he, Complex.normSq_apply] at hq
  simpa [e, ← pow_two, mul_pow, Real.sq_sqrt (abs_nonneg _), mul_assoc] using hq

private theorem short {f : Cubic ℤ} (hf : f.Valid) (hz : f.disc ≠ 0) :
    ∃ p q, det p q ^ 2 = 1 ∧ 0 ≤ f.F p ∧ 0 ≤ det p q ^ 3 * f.G p ∧
      3 * f.H p ^ 2 ≤ 4 * |f.disc| ∧ 27 * f.F p ^ 4 ≤ 256 * |f.disc| := by
  let r : Cubic ℝ := ⟨f.a, f.b, f.c, f.d, f.B⟩
  have hv : r.Valid := by dsimp [r, Valid]; unfold Valid at hf; exact_mod_cast hf
  have hz' : r.disc = f.disc := by simp [r, disc, A, C]
  obtain ⟨p, q, hdet, hp⟩ := short_real hv (hz'.symm ▸ by exact_mod_cast hz)
  have hp' : 3 * f.H p ^ 2 ≤ 4 * |f.disc| ∧ 27 * f.F p ^ 4 ≤ 256 * |f.disc| := by
    rw [hz'] at hp
    dsimp [r, H, h, F, A, C] at hp ⊢
    exact_mod_cast hp
  have aux (x : ℤ) : ∃ k : ℤ, k ^ 2 = 1 ∧ 0 ≤ k * x := by
    rcases le_total 0 x with h|h
    · exact ⟨1, by decide, by simpa⟩
    · exact ⟨-1, by decide, by simpa⟩
  obtain ⟨i, hi, hiF⟩ := aux (f.F p)
  let u := (i * p.1, i * p.2)
  obtain ⟨j, hj, hjG⟩ := aux (f.G u)
  let v := (i * j * q.1, i * j * q.2)
  have hd : det u v = j := by
    unfold det at *
    dsimp only [u, v]
    grobner
  have huF : f.F u = i * f.F p := by dsimp [F, u]; grobner
  have huH : f.H u = f.H p := by dsimp [H, h, u]; grobner
  refine ⟨u, v, ?_⟩
  rw [hd, show j ^ 3 = j by grobner, huF, huH, mul_pow,
    show i ^ 4 = 1 by grobner, one_mul]
  exact ⟨hj, hiF, hjG, hp'⟩

private theorem pos_b {f : Cubic ℤ} (hf : f.Valid) (hz : f.disc ≠ 0)
    (ha : f.a = 0) (hg : 0 ≤ f.g) : 0 < f.b := by
  apply lt_of_le_of_ne
  · apply (show Odd 3 by decide).pow_nonneg_iff.mp
    rw [show f.b ^ 3 = f.g by unfold g A; grobner]
    exact hg
  · intro hb
    apply hz
    unfold Valid at hf
    rw [ha, ← hb, zero_mul, zero_mul] at hf
    simp [disc, A, ha, ← hb, show f.B = 0 by omega]

private theorem rem (x : ℤ) {y : ℤ} (hy : 0 < y) :
    ∃ k : ℤ, 0 ≤ x + k * y ∧ x + k * y < y := by
  refine ⟨-(x / y), ?_⟩
  rw [show x + -(x / y) * y = x % y by
        linear_combination -Int.emod_add_mul_ediv x y]
  exact ⟨Int.emod_nonneg _ hy.ne', Int.emod_lt_of_pos _ hy⟩

theorem Valid.reduce {f : Cubic ℤ} (hf : f.Valid) (hz : f.disc ≠ 0) :
    ∃ p q, det p q ^ 2 = 1 ∧ (f.trans p q).Normal := by
  obtain ⟨p, q, hd, hF, hG, h1, h2⟩ := short hf hz
  refine ⟨p, ?_⟩
  have mk (k : ℤ) (hshear :
      let f' := f.trans p (combo p q (k, 1))
      (0 ≤ f'.b ∧ f'.b < f'.a) ∨ (f'.a = 0 ∧ 0 ≤ f'.c ∧ f'.c < 2 * f'.b)) :
      ∃ q, det p q ^ 2 = 1 ∧ (f.trans p q).Normal := by
    have he : det p (combo p q (k, 1)) = det p q := by unfold det combo; grobner
    refine ⟨combo p q (k, 1), he.symm ▸ hd, ⟨?_, ?_, ?_, hshear⟩⟩
    · simpa only [hf.trans_g, he] using hG
    · simpa only [hf.trans_A, hf.trans_disc, he, hd, one_pow, one_mul] using h1
    · simpa only [trans_a, hf.trans_disc, he, hd, one_pow, one_mul] using h2
  change 0 ≤ (f.trans p q).a at hF
  rcases hF.eq_or_lt with ha|ha
  · have hb : 0 < (f.trans p q).b := pos_b (hf.trans_valid p q)
      (by simpa [hf.trans_disc, hd]) ha.symm (by simpa only [hf.trans_g])
    obtain ⟨k, hk⟩ := rem (f.trans p q).c (mul_pos (by decide : (0:ℤ) < 2) hb)
    refine mk k (.inr ⟨ha.symm, ?_⟩)
    simpa [trans_shear_b, trans_shear_c, ← ha] using hk
  · obtain ⟨k, hk⟩ := rem (f.trans p q).b ha
    exact mk k (.inl (by simpa only [trans_shear_b, trans_a] using hk))

end Cubic

end OAI.NumberTheory.Beal.Mordell
end

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Descent
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
From a solution obtain a reduced binary cubic representing `|z| ^ m`.

This uses the classical binary cubic approach to Mordell's equation. To avoid
a large discriminant we treat most of the high-power summand as a square, to
get an equation `y² = x³ + z T²` with small `z`. We arrange a cubic with
`a = T, A = x, g = y`; then the syzygy gives `disc = z`. For integrality take
`b ≡ y/x mod T²`, so that `c = (b² - x)/T` and `B = (bx - y)/T` are multiples
of `T`, allowing us to set `d = (bc - 2B)/T`.

After reduction the first-vector constraints become constraints at some
primitive vector `t`.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Mordell

open Cubic

private theorem lift {x y z T : ℤ} (hy : y ^ 2 = x ^ 3 + z * T ^ 2) (hcop : IsCoprime x (T ^ 2))
    (hT : T ≠ 0) :
    ∃ f : Cubic ℤ, f.Valid ∧ f.disc = z ∧ f.a = T ∧ f.A = x := by
  obtain ⟨s, u, hu⟩ := hcop
  let b := s * y
  let c' := s ^ 2 * z - u * x * (s * x + 1)
  let B' := -u * y
  let f : Cubic ℤ := ⟨T, b, c' * T, b * c' - 2 * B', B' * T⟩
  have hv : f.Valid := by dsimp [Valid, f]; grobner
  have hx : f.A = x := by dsimp [A, f, b, c']; grobner
  have hg : f.g = y := by rw [g, hx]; dsimp [f, b, B']; grobner
  refine ⟨f, hv, ?_, rfl, hx⟩
  have hs := hv.syzygy (1, 0)
  rw [F_one, H_one, G_one, hx, hg, hy] at hs
  exact mul_right_cancel₀ (pow_ne_zero 2 hT) (add_left_cancel hs.symm)

private theorem inverse {p q : ℤ × ℤ} (hd : det p q ^ 2 = 1) :
    ∃ t, IsCoprime t.1 t.2 ∧ combo p q t = (1, 0) := by
  refine ⟨(q.2 * det p q, -p.2 * det p q), ⟨p.1, q.1, ?_⟩, ?_⟩
  · unfold det at *
    grobner
  · unfold combo det at *
    apply Prod.ext <;> grobner

theorem descent (exclude : Exclusion) : Problem := by
  intro x y z m hz hm hzsmall hxsmall hcop hy
  have hz' : 0 < |z| := by omega
  have he : z ^ (2 * m) = (|z| ^ m) ^ 2 := by rw [← abs_pow, sq_abs, mul_comm, pow_mul]
  rw [pow_succ' z, he] at hy
  obtain ⟨f, hv, hdisc, ha, hx⟩ := lift hy (he ▸ hcop.pow_right) (pow_ne_zero _ hz'.ne')
  obtain ⟨p, q, hd, hn⟩ := hv.reduce (by rw [hdisc]; exact abs_pos.mp hz')
  obtain ⟨t, ht, hc⟩ := inverse hd
  have hz'' : (f.trans p q).disc = z := by rw [hv.trans_disc, hd, one_pow, one_mul, hdisc]
  have hx' : (f.trans p q).H t = x := by rw [hv.trans_H, hd, hc, H_one, one_mul, hx]
  apply exclude (f := f.trans p q) (m := m) (t := t)
  exact {
    valid := hv.trans_valid p q
    normal := hn
    two := hz''.symm ▸ hz
    five := hm
    small := hz''.symm ▸ hzsmall
    prim := ht
    value := by rw [hz'', trans_F, hc, F_one, ha]
    upper := hx'.symm ▸ hxsmall
    cop := by rw [hx', hz'']; exact hcop }

end OAI.NumberTheory.Beal.Mordell
end

section
-- module Solutions.OAIQ852BL.Beal_Mordell_Signature34
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Mordell

open Cyclic Real

theorem finite : Problem :=
  descent exclusion_q852

variable (rat : RationalBounds) (d6 : DegreeSix) (d12 : DegreeTwelve)

/-! ## Height -/

private theorem to_bits {x k : ℕ} (h : log x ≤ k * log 2) : x ≤ 2 ^ k := by
  by_contra! hn
  rw [← log_pow] at h
  exact h.not_gt (Real.log_lt_log (by positivity) (by exact_mod_cast hn))

private theorem from_ratio {x y : ℕ} (hx : 0 < x) (n : ℕ) (h : x ≤ 2 ^ n * y) :
    log x ≤ n * log 2 + log y := by
  have hy : 0 < y := Nat.pos_of_mul_pos_left (hx.trans_le h)
  rw [← log_pow, ← log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

include rat d6 d12 in
private theorem bounds {C A J : ℕ} (h : PrimitiveSum C A J)
    (fc : Full 3 C) (fa : Full 4 A) (fj : Full 7 J) :
    max A (max J C) ≤ 2 ^ 191 ∧ (Full 11 J → J ≤ 2 ^ 167) := by
  by_cases big : max C A ≤ 2 * J
  · have := rat.c3_lt h.cab_q852 fj fc (fa.mono (by decide)) big
    exact ⟨by omega, fun _ => by omega⟩

  let M := max A (max J C)
  have hp : 0 < M := h.b_pos.trans_le (le_max_left ..)
  have ma : M ≤ 2 * A := by have := h.a_le; unfold M; omega
  have large : log M ≤ 1 * log 2 + log A := by simpa using from_ratio hp 1 (by simpa using ma)

  rcases le_total (log M / 3) 10 with low|high
  · have hlow : M ≤ 2 ^ 167 :=
      to_bits (by push_cast; linarith only [low, log_two_gt_d9])
    unfold M at hlow
    exact ⟨by omega, fun _ => by omega⟩

  have joint {n : ℕ} {r : ℝ} (full : Full n J) (rate : LongWeight n r) :
      0.22362 * log A + r * log J ≤ log M / 3 + 2.333 := by
    rw [← max_eq_left high]
    exact d6.bound h.bca .four rate fa full fc

  have coarse : M ≤ 2 ^ 191 := by
    by_cases tiny : 256 * J ≤ A
    · have := d12.sharp h.acb fc (fj.mono (by decide)) fa tiny
      unfold M; omega
    have mid := from_ratio hp (y := J) 9 (by omega)
    apply to_bits
    push_cast at mid ⊢
    linarith only [joint fj .seven, large, mid, log_two_gt_d9]

  refine ⟨coarse, fun fj' => to_bits ?_⟩
  have upper : log M ≤ (191:ℕ) * log 2 := by
    rw [← log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast coarse)
  push_cast at upper ⊢
  linarith only [joint fj' .eleven, large, upper, log_two_gt_d9]

/-! ## Assembly -/

private theorem signs {a b c k : ℕ} (h : PrimitiveSum (a ^ 3) (b ^ 4) (c ^ k)) (hk : Odd k) :
    ∃ v z : ℤ, v.natAbs = a ∧ z.natAbs = c ∧
      (b : ℤ) ^ 4 + v ^ 3 = z ^ k := by
  have three : Odd 3 := by decide
  rcases h.eqn with e|e|e
  · refine ⟨-a, -c, by simp, by simp, ?_⟩
    rw [three.neg_pow, hk.neg_pow]
    simp only [← Int.natCast_pow]; omega
  · refine ⟨-a, c, by simp, rfl, ?_⟩
    rw [three.neg_pow]
    simp only [← Int.natCast_pow]; omega
  · exact ⟨a, c, rfl, rfl, by simp only [← Int.natCast_pow]; omega⟩

private theorem root_pos {a k : ℕ} (h : 0 < a ^ k) (hk : k ≠ 0) : 0 < a :=
  Nat.pos_of_ne_zero (fun e => h.ne' (e.symm ▸ zero_pow hk))

include rat d6 d12 in
theorem exclude34 (klein : Klein.HeightExclusion) :
    ∀ ⦃k : ℕ⦄, k.Prime → 7 ≤ k → Exclude 3 4 k := by
  intro k prime hk a b c h
  have odd := prime.odd_of_ne_two (by omega)
  have ha := root_pos h.a_pos (by decide)
  have hb := root_pos h.b_pos (by decide)
  have hc := root_pos h.c_pos prime.ne_zero
  have full := Full.pow hc k
  obtain ⟨coarse, fine⟩ := bounds rat d6 d12 h (Full.pow ha _) (Full.pow hb _) (full.mono hk)
  obtain ⟨v, z, hv, hz, eq⟩ := signs h odd
  have da : a ∣ a ^ 3 := dvd_pow_self _ (by decide)

  by_cases small : k = 7 ∨ c = 1
  · have reduce : z ^ 7 = z ^ k := by
      rcases small with rfl|unit
      · rfl
      have : z = 1 ∨ z = -1 := by omega
      rcases this with rfl|rfl
      · simp
      · rw [odd.neg_one_pow]
        decide
    apply klein b v z (eq.trans reduce.symm) (by omega) (by omega) (by omega)
    · rw [Int.gcd, hv]
      exact h.ab.symm.of_dvd (dvd_pow_self _ (by decide)) da
    · rw [Int.natAbs_pow, Int.natAbs_natCast]
      omega
    · rw [Int.natAbs_pow, hv]
      omega
    · rw [reduce, Int.natAbs_pow, hz]
      omega

  have large : 11 ≤ k := by
    have : k ≠ 9 := by rintro rfl; revert prime; decide
    rcases odd with ⟨m, rfl⟩
    omega
  have zabs : |z| = (c:ℤ) := by simp [← hz]
  have cube : a < 2 ^ 64 := by
    by_contra! big
    have := Nat.pow_le_pow_left big 3
    omega
  have cop : IsCoprime (-v) z := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_neg, hv, hz]
    exact h.ac.of_dvd da (dvd_pow_self _ prime.ne_zero)
  obtain ⟨m, rfl⟩ := odd
  apply finite (y := (b : ℤ) ^ 2) (m := m)
    (by rw [zabs]; omega) (by omega) _ (by omega) cop
  · grobner
  · rw [zabs]
    exact_mod_cast fine (full.mono large)

end OAI.NumberTheory.Beal.Mordell
end

section
-- module Solutions.OAIQ852BL.Beal_QuarticCube_Common
attribute [-instance] _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary arithmetic helpers for the (4,4,3) signature
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.QuarticCube

section

lemma cop3 {a : ℤ} : IsCoprime a 3 ↔ ¬ 3 ∣ a :=
  isCoprime_comm.trans Int.prime_three.coprime_iff_not_dvd

lemma pow_rem (a m : ℤ) (n : ℕ) : a ^ n % m = (a % m) ^ n % m := by
  change a ^ n ≡ (a % m) ^ n [ZMOD m]
  apply Int.ModEq.pow
  simp [Int.ModEq]

lemma sq3 (a : ℤ) : (a % 3 = 0 ∧ a ^ 2 % 3 = 0) ∨ (a % 3 ≠ 0 ∧ a ^ 2 % 3 = 1) := by
  have h₁ : 0 ≤ a % 3 := by omega
  have h₂ : a % 3 ≤ 2 := by omega
  rw [pow_rem]
  interval_cases a % 3 <;> decide

lemma sq8 (a : ℤ) :
    (a % 2 = 0 ∧ (a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 4)) ∨
    (a % 2 = 1 ∧ a ^ 2 % 8 = 1) := by
  have h₁ : 0 ≤ a % 8 := by omega
  have h₂ : a % 8 ≤ 7 := by omega
  rw [pow_rem, show a % 2 = a % 8 % 2 by omega]
  interval_cases a % 8 <;> decide

lemma fourth8 (a : ℤ) :
    (a % 2 = 0 ∧ a ^ 4 % 8 = 0) ∨ (a % 2 = 1 ∧ a ^ 4 % 8 = 1) := by
  have h₁ : 0 ≤ a % 8 := by omega
  have h₂ : a % 8 ≤ 7 := by omega
  rw [pow_rem, show a % 2 = a % 8 % 2 by omega]
  interval_cases a % 8 <;> decide

lemma cube3 (a : ℤ) : a ^ 3 % 3 = a % 3 := by
  have h₁ : 0 ≤ a % 3 := by omega
  have h₂ : a % 3 ≤ 2 := by omega
  rw [pow_rem]
  interval_cases a % 3 <;> decide

lemma cube4 (a : ℤ) :
    (a % 2 = 0 ∧ a ^ 3 % 4 = 0) ∨ (a % 2 = 1 ∧ a ^ 3 % 4 = a % 4) := by
  have h₁ : 0 ≤ a % 4 := by omega
  have h₂ : a % 4 ≤ 3 := by omega
  rw [pow_rem, show a % 2 = a % 4 % 2 by omega]
  interval_cases a % 4 <;> decide

lemma odd_or_odd {x y : ℤ} (h : IsCoprime x y) : Odd x ∨ Odd y := by
  by_cases he : 2 ∣ y
  · exact .inl (Int.isCoprime_two_right.mp (h.of_isCoprime_of_dvd_right he))
  · right; rw [Int.odd_iff]; omega

end
end OAI.NumberTheory.Beal.QuarticCube
end

section
-- module Solutions.OAIQ852BL.Beal_QuarticCube_Progression
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A cube progression descent

We use a special case of the classical impossibility of three distinct
cubes in arithmetic progression: take x,y coprime distinct,
x+y ≡ 2 mod 4 and nonzero mod 3. Then if x³+y³ = 2z³, the half sum
t is a cube, and ωx+ω²y = (u+v√−3)³. Hence −t = u(u+3v)(u−3v),
the three factors forming a smaller progression of cubes.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.QuarticCube.AP

open QuadraticAlgebra Eisenstein

private theorem rotate (a : Eisenstein) :
    ∃ b : Eisenstein, Even b.im ∧ b ^ 3 = a ^ 3 := by
  simp only [Int.even_iff]
  by_cases hi : a.im % 2 = 0
  · exact ⟨a, hi, rfl⟩
  by_cases hr : a.re % 2 = 0
  · refine ⟨ω * (ω * a), ?_, ?_⟩
    · simp; omega
    · rw [mul_pow, mul_pow, omega_cube, one_mul, one_mul]
  · refine ⟨ω * a, ?_, ?_⟩
    · simp; omega
    · rw [mul_pow, omega_cube, one_mul]

private lemma even_im_mul {a b : Eisenstein} (ha : Even a.im) (hb : Even b.im) :
    Even (a * b).im := by
  rw [im_mul]
  exact ((hb.mul_left _).add (ha.mul_right _)).add (hb.mul_left _)

private lemma absorb {α : Eisenstein} (hr : Odd α.re) (hi : Even α.im)
    {a : Eisenstein} (ha : Associated (a ^ 3) α) :
    ∃ b : Eisenstein, Even b.im ∧ α = b ^ 3 := by
  obtain ⟨b, hb, hb'⟩ := rotate a
  obtain ⟨u, hu⟩ := ha.symm
  rw [← hb'] at hu
  have h : (α * (u : Eisenstein)).im % 2 = 0 := by
    rw [hu, pow_succ, sq]
    exact Int.even_iff.mp (even_im_mul (even_im_mul hb hb) hb)
  rw [Int.odd_iff] at hr
  rw [Int.even_iff] at hi
  rcases unit_cases u.isUnit with he | he | he | he | he | he <;> rw [he] at h hu
  · rw [mul_one] at hu
    exact ⟨b, hb, hu⟩
  · refine ⟨-b, ?_, ?_⟩
    · rw [im_neg]; exact hb.neg
    · rw [(by decide : Odd 3).neg_pow, ← hu, mul_neg_one, neg_neg]
  all_goals simp [sq] at h
  all_goals omega

private lemma param {t : ℤ} (h : Bad t) :
    ∃ u v s : ℤ, v ≠ 0 ∧ IsCoprime u v ∧ t = s ^ 3 ∧
      t = u * ((u + 3 * v) * (u - 3 * v)) := by
  rcases h with ⟨-, ht, x, y, z, hne, hc, ht', he⟩
  obtain ⟨e, α, he1, he2, hα, hcα, -⟩ := pair hc
  have he0 : e = 0 := by rw [cop3] at ht; omega
  have hoc := pair_coprime hα hcα
  rw [he0, pow_zero, one_mul] at hα
  have hr : α.re = -y := by simp [← hα, sq]
  have hi : α.im = x - y := by simp [← hα, sq, sub_eq_add_neg]
  have hp : α.norm * t = (-z) ^ 3 := by
    have : α.norm * (x + y) = x ^ 3 + y ^ 3 := by rw [norm_def, hr, hi]; ring
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    linear_combination -this - he + α.norm * ht'
  rw [ht'] at hcα
  obtain ⟨⟨n, hn⟩, s, hs⟩ := Int.eq_pow_of_mul_eq_pow_odd
    hcα.of_mul_right_right (by decide) hp
  have hn' : α * star α = (n : Eisenstein) ^ 3 := by
    rw [← cast_norm, hn, Int.cast_pow]
  obtain ⟨a, ha⟩ := exists_associated_pow_of_mul_eq_pow' hoc hn'
  have ho := odd_or_odd hc
  rw [Int.odd_iff, Int.odd_iff] at ho
  obtain ⟨b, hb, hb'⟩ := absorb (by rw [Int.odd_iff]; omega) (by rw [Int.even_iff]; omega) ha
  rw [hb', star_pow, IsCoprime.pow_iff (by decide) (by decide)] at hoc
  obtain ⟨v, hv⟩ := even_iff_two_dvd.mp hb
  refine ⟨b.re - v, v, s, ?_, ?_, hs, ?_⟩
  · intro hv0
    rw [hv0, mul_zero] at hv
    rw [hb'] at hi
    simp [pow_succ, hv] at hi
    omega
  · have := coprime_coord hoc
    rw [hv] at this
    simpa [sub_eq_add_neg] using this.of_mul_right_right.add_mul_left_left (-1)
  · have htr : 2 * α.re - α.im = 2 * t := by omega
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    rw [← htr, hb']
    simp [pow_succ, hv]
    ring

private lemma step {t : ℤ} (h : Bad t) : ∃ t' : ℤ, t'.natAbs < t.natAbs ∧ Bad t' := by
  obtain ⟨u, v, s, hv, hc, hs, ht⟩ := param h
  have hu3 : IsCoprime u 3 := by
    have := h.2.1
    rw [ht] at this
    exact this.of_mul_left_left
  have ho := h.1
  rw [ht, Int.odd_mul, Int.odd_mul] at ho
  have hplus : IsCoprime u (u + 3 * v) := by
    simpa using (hu3.mul_right hc).mul_add_left_right 1
  have hminus : IsCoprime u (u - 3 * v) := by
    simpa [sub_eq_add_neg] using (hu3.mul_right hc).neg_right.mul_add_left_right 1
  have hboth : IsCoprime (u + 3 * v) (u - 3 * v) := by
    rw [show u - 3 * v = 2 * u - (u + 3 * v) * 1 by ring,
      IsCoprime.sub_mul_left_right_iff]
    exact (Int.isCoprime_two_right.mpr ho.2.1).mul_right hplus.symm
  obtain ⟨⟨z, hz⟩, n, hn⟩ := Int.eq_pow_of_mul_eq_pow_odd
    (hplus.mul_right hminus) (by decide) (ht.symm.trans hs)
  obtain ⟨⟨x, hx⟩, y, hy⟩ := Int.eq_pow_of_mul_eq_pow_odd hboth (by decide) hn
  have hne : x ≠ y := by rintro rfl; omega
  have hpar : (x + y) % 4 = 2 := by
    rw [Int.odd_iff, Int.odd_iff, Int.odd_iff] at ho
    have := cube4 x
    have := cube4 y
    omega
  obtain ⟨t', ht'⟩ : -2 ∣ x + y := neg_dvd.mpr (by omega)
  rw [hx, hy, IsCoprime.pow_iff (by decide) (by decide)] at hboth
  refine ⟨t', ?_, by rw [Int.odd_iff]; omega, ?_, x, y, z, hne, hboth, ht', by omega⟩
  · have hb {a : ℤ} (ha : a ^ 3 ∣ t) : a.natAbs ≤ t.natAbs := by
      have hodd := Int.odd_iff.mp h.1
      exact Nat.le_of_dvd (by omega)
        (Int.natAbs_dvd_natAbs.mpr ((dvd_pow_self a (by decide : 3 ≠ 0)).trans ha))
    have bx := hb (a := x) (by rw [ht, hx]; exact dvd_mul_of_dvd_right (dvd_mul_right ..) _)
    have by' := hb (a := y) (by rw [ht, hy]; exact dvd_mul_of_dvd_right (dvd_mul_left ..) _)
    omega
  · rw [cop3] at hu3 ⊢
    have := cube3 x
    have := cube3 y
    omega

theorem descent {x y z : ℤ} (hne : x ≠ y) (hc : IsCoprime x y)
    (hpar : (x + y) % 4 = 2) (h3 : ¬ 3 ∣ x + y) (he : x ^ 3 + y ^ 3 = 2 * z ^ 3) : False := by
  obtain ⟨t, ht⟩ : -2 ∣ x + y := neg_dvd.mpr (by omega)
  have hbad : Bad t :=
    ⟨by rw [Int.odd_iff]; omega, by rw [cop3]; omega, x, y, z, hne, hc, ht, he⟩
  suffices h : ∀ u : ℤ, ¬Bad u from h t hbad
  intro u
  induction u using (measure Int.natAbs).wf.induction with
  | h u ih =>
    intro hu
    obtain ⟨u', hlt, hu'⟩ := step hu
    exact ih u' hlt hu'

end OAI.NumberTheory.Beal.QuarticCube.AP
end

section
-- module Solutions.OAIQ852BL.Beal_QuarticCube_Minus
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.QuarticCube

private lemma extract_p0 {u v w k z : ℤ} (hc : IsCoprime u v)
    (he : u ^ 2 + v ^ 2 = k * w) (h : u * v * w = z ^ 3) :
    ∃ a b c : ℤ, u = a ^ 3 ∧ v = b ^ 3 ∧ w = c ^ 3 ∧ IsCoprime a b ∧
      (a ^ 2) ^ 3 + (b ^ 2) ^ 3 = k * c ^ 3 := by
  have hc' : IsCoprime (u * v) (k * w) := by
    rw [← he]
    apply IsCoprime.mul_left
    · rw [sq u]; exact hc.pow_right.mul_add_left_right _
    · rw [sq v]; exact hc.symm.pow_right.add_mul_left_right _
  obtain ⟨⟨m, hm⟩, c, rfl⟩ := Int.eq_pow_of_mul_eq_pow_odd
    hc'.of_mul_right_right (by decide) h
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := Int.eq_pow_of_mul_eq_pow_odd hc (by decide) hm
  rw [IsCoprime.pow_iff (by decide) (by decide)] at hc
  exact ⟨a, b, c, rfl, rfl, rfl, hc, by rw [← he]; ring⟩

private lemma opposite {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : IsCoprime x y) (ho : Odd (x + y)) (he : x ^ 4 - y ^ 4 = z ^ 3) : False := by
  have hc' : IsCoprime (x + y) (x - y) := by
    rw [show x - y = 2 * x - (x + y) * 1 by ring, IsCoprime.sub_mul_left_right_iff]
    apply (Int.isCoprime_two_right.mpr ho).mul_right
    simpa using hc.symm.mul_add_left_left 1
  have hp : (x + y) * (x - y) * (x ^ 2 + y ^ 2) = z ^ 3 := by rw [← he]; ring
  obtain ⟨a, b, c, ha, hb, -, hab, he'⟩ := extract_p0 (k := 2) hc' (by ring) hp
  refine AP.descent ?_ hab.pow ?_ ?_ he'
  · intro h
    have : 4 * (x * y) = 0 := by
      calc
        _ = (x + y)^2 - (x - y)^2 := by ring
        _ = (a ^ 2)^3 - (b ^ 2)^3 := by rw [ha, hb]; ring
        _ = 0 := by rw [h, sub_self]
    exact mul_ne_zero (by decide) (mul_ne_zero hx hy) this
  · rw [Int.odd_iff] at ho
    have := cube4 a
    have := cube4 b
    have := sq8 a
    have := sq8 b
    omega
  · intro h
    have := sq3 a
    have := sq3 b
    have hb3 : 3 ∣ b := by omega
    have := cop3.mp (hab.of_isCoprime_of_dvd_right hb3)
    omega

theorem minus {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hc : IsCoprime x y) (he : x ^ 4 - y ^ 4 = z ^ 3) : False := by
  by_cases ho : Odd (x + y)
  · exact opposite hx hy hc ho he
  rw [Int.odd_iff] at ho
  obtain ⟨u, hu⟩ : 2 ∣ x + y := by omega
  obtain ⟨v, hv⟩ : 2 ∣ x - y := by omega
  obtain rfl : x = u + v := by omega
  obtain rfl : y = u - v := by omega
  have hc' : IsCoprime u v := by
    obtain ⟨p, q, hp⟩ := hc
    exact ⟨p + q, p - q, by rw [← hp]; ring⟩
  have hp : 8 * (u * v * (u ^ 2 + v ^ 2)) = z ^ 3 := by rw [← he]; ring
  obtain ⟨t, rfl⟩ : 2 ∣ z :=
    Int.prime_two.dvd_of_dvd_pow (show 2 ∣ z ^ 3 by omega)
  have hp' : u * v * (u ^ 2 + v ^ 2) = t ^ 3 := by
    apply mul_left_cancel₀ (by decide : (8 : ℤ) ≠ 0)
    rw [hp]
    ring
  obtain ⟨a, b, c, ha, hb, hw, -, he'⟩ := extract_p0 (k := 1) hc' (by ring) hp'
  rw [one_mul] at he'
  rw [hw, ha, hb] at hp'
  have hn : a ^ 3 * b ^ 3 * c ^ 3 ≠ 0 := hp' ▸ pow_ne_zero 3 (by omega : t ≠ 0)
  simp only [ne_eq, mul_eq_zero, not_or, pow_eq_zero_iff (by decide : 3 ≠ 0)] at hn
  exact fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree _ _ _
    (pow_ne_zero _ hn.1.1) (pow_ne_zero _ hn.1.2) hn.2 he'

end OAI.NumberTheory.Beal.QuarticCube
end

section
-- module Solutions.OAIQ852BL.Beal_QuarticCube_Descent
attribute [-instance] _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descent for u⁴ − 3v⁴ = w²

Factor u⁴ − w² to get u² = p⁴ + 12q⁴.
Factor u² − p⁴ to get r⁴ − 3s⁴ = p².
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.QuarticCube

theorem extract_pow {a b z : ℤ} {n : ℕ} (hn : n ≠ 0)
    (ha : 0 < a) (hc : IsCoprime a b) (h : a * b = z ^ n) :
    ∃ p : ℤ, 0 < p ∧ a = p ^ n := by
  obtain ⟨w, hw⟩ := exists_associated_pow_of_mul_eq_pow' hc h
  have he : a = |w| ^ n := by
    rw [pow_abs, ← Int.natCast_natAbs, Int.associated_iff_natAbs.mp hw,
      Int.natAbs_of_nonneg ha.le]
  refine ⟨|w|, lt_of_le_of_ne (abs_nonneg w) ?_, he⟩
  intro hz
  rw [he, ← hz, zero_pow hn] at ha
  exact lt_irrefl _ ha

private lemma extract_scaled {a b k l z : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hc : IsCoprime a b)
    (hk : 0 < k) (hl : 0 < l) (hk' : k ∣ a) (hl' : l ∣ b)
    (h : a * b = k * l * z ^ 4) :
    ∃ p q : ℤ, 0 < p ∧ 0 < q ∧ a = k * p ^ 4 ∧ b = l * q ^ 4 := by
  obtain ⟨a, rfl⟩ := hk'
  obtain ⟨b, rfl⟩ := hl'
  rw [mul_mul_mul_comm, mul_right_inj' (mul_pos hk hl).ne'] at h
  replace hc := hc.of_mul_left_right.of_mul_right_right
  rw [mul_pos_iff_of_pos_left hk] at ha
  rw [mul_pos_iff_of_pos_left hl] at hb
  obtain ⟨p, hp, hp'⟩ := extract_pow (by decide) ha hc h
  rw [mul_comm] at h
  obtain ⟨q, hq, hq'⟩ := extract_pow (by decide) hb hc.symm h
  exact ⟨p, q, hp, hq, by rw [hp'], by rw [hq']⟩

private lemma halves {x y z p : ℤ} (hx : 0 < x) (hz : 0 < z) (hc : IsCoprime x z)
    (he : x ^ 2 - y ^ 2 = 4 * z) (hp : Prime p) (hd : p ∣ z) :
    ∃ a b : ℤ, 0 < a ∧ 0 < b ∧ IsCoprime a b ∧ a * b = z ∧ p ∣ b ∧
      x = a + b ∧ (y = a - b ∨ -y = a - b) := by
  obtain ⟨a, ha⟩ : 2 ∣ x + y := by
    have := sq8 x
    have := sq8 y
    omega
  let b := x - a
  have hb : x - y = 2 * b := by unfold b; omega
  have prod : a * b = z := by
    apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide)
    rw [← he, sq_sub_sq, ha, hb]
    ring
  have hpos : 0 < a ∧ 0 < b := by
    rw [← prod, mul_pos_iff] at hz
    omega
  have hc' : IsCoprime a b := by
    rw [← prod] at hc
    simpa [b, sub_eq_add_neg] using hc.of_mul_right_left.symm.add_mul_left_right (-1)
  rw [← prod] at hd
  rcases hp.dvd_or_dvd hd with hd | hd
  · exact ⟨b, a, hpos.2, hpos.1, hc'.symm, (mul_comm ..).trans prod, hd, by omega, .inr (by omega)⟩
  · exact ⟨a, b, hpos.1, hpos.2, hc', prod, hd, by omega, .inl (by omega)⟩

private lemma first_orientation {a b z u : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hc : IsCoprime a b) (h : a * b = 12 * z ^ 4) (hd : 2 ∣ b)
    (hu : u ^ 2 = a + b) : 12 ∣ b := by
  have ha2 := hc.of_isCoprime_of_dvd_right hd
  have ha4 : IsCoprime 4 a := ha2.symm.pow_left (m := 2)
  have hb4 : 4 ∣ b := ha4.dvd_of_dvd_mul_left (by rw [h]; omega)
  have : 3 ∣ a * b := by rw [h]; omega
  rcases Int.prime_three.dvd_or_dvd this with hd3 | hd3
  · obtain ⟨p, q, -, -, he, -⟩ :=
      extract_scaled ha hb hc (by decide) (by decide) hd3 hb4 h
    rw [Int.isCoprime_two_right, Int.odd_iff] at ha2
    have := fourth8 p
    have := sq8 u
    omega
  · omega

private lemma first_step {u : ℤ} (h : Bad u) :
    ∃ p q : ℤ, 0 < q ∧ IsCoprime u (3 * q ^ 4) ∧ u ^ 2 = p ^ 4 + 12 * q ^ 4 := by
  rcases h with ⟨hu, hu3, v, w, hv, hc, he⟩
  obtain ⟨z, rfl⟩ : 2 ∣ v := by
    have := fourth8 u
    have := fourth8 v
    have := sq8 w
    omega
  have hz : 0 < z := by omega
  have he' : (u ^ 2)^2 - w ^ 2 = 4 * (12 * z ^ 4) := by linear_combination he
  have hu12 : IsCoprime u 12 := hu3.mul_right (hc.of_mul_right_left.pow_right (n := 2))
  obtain ⟨a, b, ha, hb, hc', hprod, hd, hu', -⟩ :=
    halves (by positivity) (by positivity)
      (hu12.mul_right hc.of_mul_right_right.pow_right).pow_left he' Int.prime_two (by omega)
  have hd12 := first_orientation ha hb hc' hprod hd hu'
  obtain ⟨p, q, -, hq, rfl, rfl⟩ :=
    extract_scaled ha hb hc' (by decide) (by decide) (one_dvd a) hd12 hprod
  rw [one_mul] at hu' hc'
  refine ⟨p, q, hq, ?_, hu'⟩
  have : IsCoprime (u ^ 2) (12 * q ^ 4) := by
    rw [hu']
    simpa using hc'.add_mul_left_left 1
  rw [IsCoprime.pow_left_iff (by decide)] at this
  exact hu3.mul_right this.of_mul_right_right

private lemma step {u : ℤ} (h : Bad u) :
    ∃ r : ℤ, r < u ∧ Bad r := by
  obtain ⟨p, q, hq, hc, he⟩ := first_step h
  have he' : u ^ 2 - (p ^ 2) ^ 2 = 4 * (3 * q ^ 4) := by linear_combination he
  obtain ⟨a, b, ha, hb, hc', hprod, hd, hu, hy⟩ :=
    halves h.1 (by positivity) hc he' Int.prime_three (dvd_mul_right ..)
  obtain ⟨r, s, hr, hs, rfl, rfl⟩ :=
    extract_scaled ha hb hc' (by decide) (by decide) (one_dvd a) hd hprod
  rw [one_mul] at hu hy hc'
  rw [IsCoprime.pow_left_iff (by decide), IsCoprime.mul_right_iff,
    IsCoprime.pow_right_iff (by decide)] at hc'
  refine ⟨r, ?_, hr, hc'.1, s, p, hs, hc'.2, ?_⟩
  · have : r ≤ r ^ 4 := by
      simpa using pow_le_pow_right₀ (show 1 ≤ r by omega) (show 1 ≤ 4 by decide)
    omega
  · rcases hy with hy | hy
    · exact hy.symm
    have := sq3 p
    have := sq3 (r ^ 2)
    have := sq3 r
    have h4 : r ^ 4 = (r ^ 2) ^ 2 := by ring
    have := cop3.mp hc'.1
    omega

theorem descent {u v w : ℤ} (hu : 0 < u) (hv : 0 < v)
    (hu3 : IsCoprime u 3) (hc : IsCoprime u v) (he : u ^ 4 - 3 * v ^ 4 = w ^ 2) :
    False := by
  classical
  have hex : ∃ n : ℕ, Bad n :=
    ⟨u.toNat, by rw [Int.toNat_of_nonneg hu.le]; exact ⟨hu, hu3, v, w, hv, hc, he⟩⟩
  obtain ⟨r, hlt, hr⟩ := step (Nat.find_spec hex)
  have hpos := hr.1
  apply Nat.find_min hex (m := r.toNat) (by omega)
  simpa [Int.toNat_of_nonneg hpos.le] using hr

end OAI.NumberTheory.Beal.QuarticCube
end

section
-- module Solutions.OAIQ852BL.Beal_QuarticCube_Gaussian
attribute [-instance] _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Primitive sum of two squares equal to odd power
-/

set_option autoImplicit false
namespace OAI.NumberTheory.Beal.QuarticCube

open Zsqrtd

private theorem unit_fourth {u : GaussianInt} (hu : IsUnit u) : u ^ 4 = 1 := by
  rcases u with ⟨a, b⟩
  have h : a ^ 2 + b ^ 2 = 1 := by
    simpa [norm_def, sq] using (norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) _).mpr hu
  have ha : |a| ≤ 1 := by
    apply (sq_le_sq.mp (show a ^ 2 ≤ 1 ^ 2 by linarith [sq_nonneg b])).trans
    decide
  have hb : |b| ≤ 1 := by
    apply (sq_le_sq.mp (show b ^ 2 ≤ 1 ^ 2 by linarith [sq_nonneg a])).trans
    decide
  rw [abs_le] at ha hb
  rcases ha with ⟨ha, ha'⟩
  rcases hb with ⟨hb, hb'⟩
  revert h
  interval_cases a <;> interval_cases b <;> decide

private theorem unit_pow_pow {u : GaussianInt} (hu : IsUnit u) {n : ℕ} (hn : Odd n) :
    (u ^ n) ^ n = u := by
  rcases hn with ⟨k, rfl⟩
  rw [← pow_mul, show (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 by ring,
    pow_succ, pow_mul, unit_fourth hu, one_pow, one_mul]

private theorem conj_coprime {x y : ℤ} (hxy : IsCoprime x y) (hpar : Odd (x + y)) :
    IsCoprime (⟨x, y⟩ : GaussianInt) (star (⟨x, y⟩ : GaussianInt)) := by
  let u : GaussianInt := ⟨x, y⟩
  have h : IsCoprime u.norm (2 * x) := by
    rw [show u.norm = x ^ 2 + y ^ 2 by simp [u, norm_def, sq]]
    refine IsCoprime.mul_right (Int.isCoprime_two_right.mpr ?_) ?_
    · simpa [Int.odd_add, Int.odd_pow, Int.even_pow] using hpar
    · rw [sq x]
      exact hxy.symm.pow_left.mul_add_left_left _
  have h' : IsCoprime u (star u + u * 1) := by
    have : star u + u * 1 = ((2 * x : ℤ) : GaussianInt) := by
      rw [mul_one]
      ext <;> simp [u, star, two_mul]
    rw [this]
    apply h.intCast.of_isCoprime_of_dvd_left
    rw [norm_eq_mul_conj]
    exact dvd_mul_right ..
  exact h'.of_add_mul_left_right

theorem gaussian {x y z : ℤ} {n : ℕ}
    (hn : Odd n) (hxy : IsCoprime x y) (hpar : Odd (x + y))
    (hz : x ^ 2 + y ^ 2 = z ^ n) :
    ∃ a b : ℤ, (⟨a, b⟩ : GaussianInt) ^ n = ⟨x, y⟩ ∧ a ^ 2 + b ^ 2 = z ∧ IsCoprime a b := by
  let u : GaussianInt := ⟨x, y⟩
  have hu : u.norm = z ^ n := by simpa [u, norm_def, sq] using hz
  have hprod : u * star u = (z : GaussianInt) ^ n := by
    rw [← norm_eq_mul_conj, hu, Int.cast_pow]
  obtain ⟨d, v, hv⟩ := exists_associated_pow_of_mul_eq_pow' (conj_coprime hxy hpar) hprod
  let w : GaussianInt := d * (v : GaussianInt) ^ n
  have hw : w ^ n = u := by
    unfold w
    rw [mul_pow, unit_pow_pow v.isUnit hn]
    exact hv
  refine ⟨w.re, w.im, hw, ?_, ?_⟩
  · rw [show w.re ^ 2 + w.im ^ 2 = normMonoidHom w by
      change _ = w.norm
      simp [norm_def, sq]]
    apply hn.pow_injective
    change normMonoidHom w ^ n = z ^ n
    rw [← map_pow, hw]
    exact hu
  · exact isCoprime_of_dvd_isCoprime (a := u) hxy
      (hw ▸ dvd_pow_self w (show n ≠ 0 by obtain ⟨k, hk⟩ := hn; omega))

end OAI.NumberTheory.Beal.QuarticCube
end

section
-- module Solutions.OAIQ852BL.Beal_QuarticCube_Plus
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sum of two fourth powers as a cube

Classical method (Lucas; cf. Yigan's question quoting a Baker exercise on
the reduction to u⁴ − 3v⁴ = w²; see also John Omielan's comment there and
related attempt by mekkuin95). https://math.stackexchange.com/q/5017037

Write x² + i y² = (a − i b)³. Assume 3 ∤ a. Then a(a²−3b²)=x² is
a coprime product, with second factor not a negative square mod 3, so
both factors are positive squares. Hence 3 divides b (otherwise we'd also
have b²−3a² positive). Write b=−3c. Then c(a²−3c²)=(y/3)² and again both
factors are positive squares. Apply descent.
-/

set_option autoImplicit false
namespace OAI.NumberTheory.Beal.QuarticCube

private lemma extract_p1 {a b x : ℤ} (hx : x ≠ 0)
    (hc : IsCoprime a b) (hb : b % 3 = 1) (he : a * b = x ^ 2) :
    0 < b ∧ ∃ u w : ℤ, 0 < u ∧ a = u ^ 2 ∧ b = w ^ 2 := by
  obtain ⟨w, hw⟩ := Int.sq_of_isCoprime hc.symm ((mul_comm ..).trans he)
  have hw' : b = w ^ 2 := by have := sq3 w; omega
  have hp : 0 < a ∧ 0 < b := by
    have := (mul_pos_iff.mp (he.symm ▸ sq_pos_of_ne_zero hx) :
      0 < a ∧ 0 < b ∨ a < 0 ∧ b < 0)
    have := sq_nonneg w
    omega
  obtain ⟨u, hu, hu'⟩ := extract_pow (by decide) hp.1 hc he
  exact ⟨hp.2, u, w, hu, hu', hw'⟩

private lemma mod3 {a : ℤ} (ha : IsCoprime a 3) (b : ℤ) :
    (a ^ 2 - 3 * b ^ 2) % 3 = 1 := by
  rw [cop3] at ha
  have := sq3 a
  omega

private lemma first {a b x : ℤ} (hx : x ≠ 0)
    (hc : IsCoprime a b) (ha : IsCoprime a 3) (he : a * (a ^ 2 - 3 * b ^ 2) = x ^ 2) :
    0 < a ^ 2 - 3 * b ^ 2 ∧ ∃ u : ℤ, 0 < u ∧ a = u ^ 2 := by
  have hc' : IsCoprime a (a ^ 2 - 3 * b ^ 2) := by
    rw [sq a, IsCoprime.mul_sub_left_right_iff]
    exact ha.mul_right hc.pow_right
  obtain ⟨hp, u, _, hu, hu', -⟩ := extract_p1 hx hc' (mod3 ha b) he
  exact ⟨hp, u, hu, hu'⟩

private lemma finish {a b x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hc : IsCoprime a b) (ha : IsCoprime a 3)
    (he : a * (a ^ 2 - 3 * b ^ 2) = x ^ 2)
    (hf : b * (b ^ 2 - 3 * a ^ 2) = y ^ 2) : False := by
  obtain ⟨hp, u, hu, hu'⟩ := first hx hc ha he
  have hb : 3 ∣ b := by
    by_contra h
    have := (first hy hc.symm (cop3.mpr h) hf).1
    have := sq_nonneg a
    omega
  obtain ⟨c, rfl⟩ : -3 ∣ b := neg_dvd.mpr hb
  obtain ⟨t, rfl⟩ : 3 ∣ y :=
    Int.prime_three.dvd_of_dvd_pow (hf ▸ dvd_mul_of_dvd_left hb _ : 3 ∣ y ^ 2)
  have ht : t ≠ 0 := by omega
  have ht' : c * (a ^ 2 - 3 * c ^ 2) = t ^ 2 := by
    apply mul_left_cancel₀ (by decide : (9 : ℤ) ≠ 0)
    calc
      _ = -3 * c * ((-3 * c) ^ 2 - 3 * a ^ 2) := by ring
      _ = (3 * t) ^ 2 := hf
      _ = _ := by ring
  replace hc := hc.of_mul_right_right
  have hc' : IsCoprime c (a ^ 2 - 3 * c ^ 2) := by
    rw [sq c, ← mul_assoc, IsCoprime.sub_mul_right_right_iff]
    exact hc.symm.pow_right
  obtain ⟨-, v, w, hv, rfl, hw⟩ := extract_p1 ht hc' (mod3 ha c) ht'
  rw [hu'] at ha hc hw
  rw [IsCoprime.pow_left_iff (by decide)] at ha
  rw [IsCoprime.pow_iff (by decide) (by decide)] at hc
  rw [← pow_mul, ← pow_mul] at hw
  exact descent hu hv ha hc hw

theorem plus {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hc : IsCoprime x y)
    (he : x ^ 4 + y ^ 4 = z ^ 3) : False := by
  have hpar : Odd (x ^ 2 + y ^ 2) := by
    rw [Int.odd_add, Int.odd_pow, Int.even_pow, Int.odd_iff, Int.even_iff]
    have ho := odd_or_odd hc
    rw [Int.odd_iff, Int.odd_iff] at ho
    have := fourth8 x
    have := fourth8 y
    have := cube4 z
    omega
  have h : (x ^ 2) ^ 2 + (y ^ 2) ^ 2 = z ^ 3 := by rw [← pow_mul, ← pow_mul]; exact he
  obtain ⟨a, b, hab, -, hc'⟩ := gaussian (by decide) hc.pow hpar h
  have h₁ : a * (a ^ 2 - 3 * (-b) ^ 2) = x ^ 2 := by
    refine Eq.trans ?_ (congrArg Zsqrtd.re hab)
    simp [pow_succ]
    ring
  have h₂ : -b * ((-b) ^ 2 - 3 * a ^ 2) = y ^ 2 := by
    refine Eq.trans ?_ (congrArg Zsqrtd.im hab)
    simp [pow_succ]
    ring
  replace hc' := hc'.neg_right
  by_cases ha : 3 ∣ a
  · exact finish hy hx hc'.symm (hc'.symm.of_isCoprime_of_dvd_right ha) h₂ h₁
  · exact finish hx hy hc' (cop3.mpr ha) h₁ h₂

end OAI.NumberTheory.Beal.QuarticCube
end

section
-- module Solutions.OAIQ852BL.Beal_SmallSignatures
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The first three signatures -/

set_option autoImplicit false
namespace OAI.NumberTheory.Beal

private lemma nz {a n : ℕ} (h : 0 < a^n) (hn : n ≠ 0) : a ≠ 0 := by
  rintro rfl
  simp [hn] at h

theorem exclude333 : Exclude 3 3 3 := by
  intro a b c h
  have ha := nz h.a_pos (by decide)
  have hb := nz h.b_pos (by decide)
  have hc := nz h.c_pos (by decide)
  rcases h.eqn with e | e | e
  · exact fermatLastTheoremThree b c a hb hc ha e.symm
  · exact fermatLastTheoremThree a c b ha hc hb e.symm
  · exact fermatLastTheoremThree a b c ha hb hc e.symm

private lemma ipos {a n : ℕ} (h : 0 < a^n) (hn : n ≠ 0) : (0:ℤ) < a := by
  have := nz h hn
  omega

private lemma cop {a b n : ℕ} (h : (a^n).Coprime (b^n)) (hn : 0 < n) :
    IsCoprime (a:ℤ) (b:ℤ) := by
  rw [Nat.coprime_pow_left_iff hn, Nat.coprime_pow_right_iff hn] at h
  exact h.isCoprime

theorem exclude334 : Exclude 3 3 4 := by
  intro a b c h
  have ha := (ipos h.a_pos (by decide)).ne'
  have hb := (ipos h.b_pos (by decide)).ne'
  have hc := ipos h.c_pos (by decide)
  have hab := cop h.ab (by decide)
  rcases h.eqn with e | e | e
  · apply Eisenstein.no_334 ha (neg_ne_zero.mpr hb) hab.neg_right hc
    linear_combination (norm := (push_cast <;> ring)) congrArg (Nat.cast (R:=ℤ)) e
  · apply Eisenstein.no_334 hb (neg_ne_zero.mpr ha) hab.symm.neg_right hc
    linear_combination (norm := (push_cast <;> ring)) congrArg (Nat.cast (R:=ℤ)) e
  · exact Eisenstein.no_334 ha hb hab hc (by exact_mod_cast e.symm)

theorem exclude344 : Exclude 3 4 4 := by
  intro a b c h
  have ha := (ipos h.a_pos (by decide)).ne'
  have hb := (ipos h.b_pos (by decide)).ne'
  have hc := (ipos h.c_pos (by decide)).ne'
  have hbc := cop h.bc (by decide)
  rcases h.eqn with e | e | e
  · exact QuarticCube.plus (z:=a) hb hc hbc (by exact_mod_cast e.symm)
  · exact QuarticCube.minus hb hc ha hbc (sub_eq_iff_eq_add.mpr (by exact_mod_cast e))
  · exact QuarticCube.minus hc hb ha hbc.symm (sub_eq_iff_eq_add.mpr (by exact_mod_cast e))

end OAI.NumberTheory.Beal
end

section
-- module Solutions.OAIQ852BL.Beal_Signatures
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false
namespace OAI.NumberTheory.Beal

private lemma shrink (a : ℕ) {x : ℕ} (hx : 3 ≤ x) :
    ∃ i b : ℕ, ReducedExponent i ∧ a^x = b^i := by
  have d : ∃ i, ReducedExponent i ∧ i ∣ x := by
    rcases Nat.four_dvd_or_exists_odd_prime_and_dvd_of_two_lt hx with h | ⟨p,hp,d,z,hz⟩
    · exact ⟨4, ⟨by decide, Or.inr rfl⟩, h⟩
    · exact ⟨p, ⟨by have := hp.two_le; omega, Or.inl hp⟩, d⟩
  obtain ⟨i,hi,q,e⟩ := d
  exact ⟨i,a^q,hi, by rw [← pow_mul, e, Nat.mul_comm]⟩

/-- Beal's conjecture follows if every sorted triple of reduced exponents excludes
primitive sums in all orders. -/
theorem conjecture_of_sorted_exclusions
    (H : ∀ i j k, ReducedExponent i → ReducedExponent j → ReducedExponent k →
      i ≤ j → j ≤ k → Exclude i j k) :
    ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
      3 ≤ x → 3 ≤ y → 3 ≤ z →
      a ^ x + b ^ y = c ^ z →
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c := by
  intro a b c x y z ha hb hc hx hy hz e
  by_contra fail
  have hab : (a^x).Coprime (b^y) := by
    apply Nat.coprime_of_dvd
    intro p hp pa pb
    have pc : p ∣ c^z := e ▸ dvd_add pa pb
    exact fail ⟨p,hp,hp.dvd_of_dvd_pow pa, hp.dvd_of_dvd_pow pb, hp.dvd_of_dvd_pow pc⟩
  have h : PrimitiveSum (a^x) (b^y) (c^z) :=
    ⟨pow_pos ha _, pow_pos hb _, pow_pos hc _, hab,
     by rw [← e]; exact Nat.coprime_add_self_right.mpr hab.symm,
     by rw [← e, Nat.add_comm]; exact Nat.coprime_add_self_right.mpr hab,
     Or.inr (Or.inr e.symm)⟩
  obtain ⟨i, a', hi, ei⟩ := shrink a hx
  obtain ⟨j, b', hj, ej⟩ := shrink b hy
  obtain ⟨k, c', hk, ek⟩ := shrink c hz
  rw [ei, ej, ek] at h
  rcases le_total i j with ij | ji
  · rcases le_total j k with jk | kj
    · exact H i j k hi hj hk ij jk h
    rcases le_total i k with ik | ki
    · exact H i k j hi hk hj ik kj h.acb
    · exact H k i j hk hi hj ki ij h.cab_q852
  rcases le_total i k with ik | ki
  · exact H j i k hj hi hk ji ik h.bac_q852
  rcases le_total j k with jk | kj
  · exact H j k i hj hk hi jk ki h.bca
  · exact H k j i hk hj hi kj ji h.cba

/-- Beal's conjecture follows by excluding four families of sorted reduced signatures.
They are `i ≥ 4 ∨ j ≥ 5`, `(3,3,p)` for primes `p ≥ 5`, `(3,4,5)` and `(3,4,p)`
for primes `p ≥ 7`. The exclusions for `(3,3,3)`, `(3,3,4)` and `(3,4,4)` are in
`SmallSignatures`. -/
theorem conjecture_of_signature_families
    (hbulk : ∀ ⦃i j k⦄, ReducedExponent i → ReducedExponent j → ReducedExponent k →
      i ≤ j → j ≤ k → (i ≥ 4 ∨ j ≥ 5) → Exclude i j k)
    (h33 : ∀ ⦃k : ℕ⦄, k.Prime → 5 ≤ k → Exclude 3 3 k)
    (h345 : Exclude 3 4 5)
    (h34 : ∀ ⦃k : ℕ⦄, k.Prime → 7 ≤ k → Exclude 3 4 k) :
    ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
      3 ≤ x → 3 ≤ y → 3 ≤ z →
      a ^ x + b ^ y = c ^ z →
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c := by
  apply conjecture_of_sorted_exclusions
  intro i j k hi hj hk ij jk
  by_cases hb : i≥4 ∨ j≥5
  · exact hbulk hi hj hk ij jk hb
  have hi3 : i=3 := by have := hi.1; omega
  subst i
  rcases (show j=3 ∨ j=4 by omega) with rfl | rfl
  · rcases (show k=3 ∨ k=4 ∨ k≥5 by omega) with rfl | rfl | hk5
    · exact exclude333
    · exact exclude334
    · exact h33 (hk.2.resolve_right (by omega)) hk5
  rcases (show k=4 ∨ k=5 ∨ k=6 ∨ k≥7 by omega) with rfl | rfl | rfl | hk7
  · exact exclude344
  · exact h345
  · exact ((by decide : ¬ Nat.Prime 6) (hk.2.resolve_right (by decide))).elim
  · exact h34 (hk.2.resolve_right (by omega)) hk7

end OAI.NumberTheory.Beal
end

section
-- module Solutions.OAIQ852BL.Beal_Main
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Beal's conjecture

The spectral inequality bounds primitive sums. The signature split combines
these bounds with descent and finite exclusions for the small exponents.
-/

namespace OAI.NumberTheory.Beal

open Cyclic

/-- Every positive solution with all three exponents at least three has a common prime. -/
theorem conjecture_q852_oai :
  ∀ a b c x y z : ℕ, 0 < a → 0 < b → 0 < c →
    3 ≤ x → 3 ≤ y → 3 ≤ z →
    a ^ x + b ^ y = c ^ z →
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c := by
  have height := global_of_spectral_q852 @Spectral.inequality_q852 localBridge
  have rationalHeightBound := rationalBounds_q852 height
  have degreeSixBound := degreeSix_of_global_q852 height
  have degreeTwelveBound := Cyclic.degreeTwelve_of_global_q852 height
  exact conjecture_of_signature_families
    (Pair.exclude_q852 rationalHeightBound degreeSixBound degreeTwelveBound)
    (exclude33k_q852 height)
    (Edwards.exclude345_q852 degreeSixBound degreeTwelveBound)
    (Mordell.exclude34 rationalHeightBound degreeSixBound degreeTwelveBound Klein.finite347)

end OAI.NumberTheory.Beal
end

theorem solution : type_of% @OAI.NumberTheory.Beal.conjecture_q852_oai := @OAI.NumberTheory.Beal.conjecture_q852_oai
