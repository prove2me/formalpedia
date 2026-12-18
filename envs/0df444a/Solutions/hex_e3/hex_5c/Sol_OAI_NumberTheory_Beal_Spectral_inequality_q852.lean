-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Spectral.inequality_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T03:58:03.132727+00:00
-- url     : https://prove2.me/submissions/6ab58732-4b07-408d-8755-3a1e6912549a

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
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Positive.Ring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Hom.Defs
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
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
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
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Defs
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
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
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
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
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
import Mathlib.RingTheory.Valuation.Integral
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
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
import Definitions.hex_90.hex_e3.Def_OAIQ852BL016
import Theorems.hex_6d.hex_ad.Thm_OAI_NumberTheory_Beal_Calibration_calibrate_q852
import Theorems.hex_6c.hex_44.Thm_OAI_NumberTheory_Beal_Gauss_existence_q852
import Theorems.hex_87.hex_f8.Thm_OAI_NumberTheory_Beal_NeutralSubstitution_rule_q852
import Theorems.hex_12.hex_52.Thm_OAI_NumberTheory_Beal_ProbeCalculus_Read_UB_sup_left_q852
import Theorems.hex_e5.hex_f2.Thm_OAI_NumberTheory_Beal_ProbeCalculus_Read_cost_decouple_q852
import Theorems.hex_bc.hex_7b.Thm_OAI_NumberTheory_Beal_ProbeCalculus_Read_cost_left_q852
import Theorems.hex_40.hex_77.Thm_OAI_NumberTheory_Beal_ProbeCalculus_World_sees_finset_sup_q852
import Theorems.hex_95.hex_f2.Thm_OAI_NumberTheory_Beal_SpectralBound_bound_q852
import Theorems.hex_b1.hex_cd.Thm_OAI_NumberTheory_Beal_SpectralBound_source_q852
import Theorems.hex_be.hex_7c.Thm_OAI_NumberTheory_Beal_WindowPrice_from_inputs_q852
import Theorems.hex_fe.hex_2f.Thm_OAI_NumberTheory_Beal_WindowPrice_sensorFormula_q852
import Theorems.hex_17.hex_f8.Thm_OAI_NumberTheory_Beal_profiles_q852

section
-- module Solutions.OAIQ852BL.Beal_Asymptotic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Asymptotic.outer_inj _root_.OAI.NumberTheory.Beal.Asymptotic.outer_le _root_.OAI.NumberTheory.Beal.Asymptotic.pack_const_const _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Prices modulo vanishing errors

The ordered real vector space `OAI.NumberTheory.Beal.Asymptotic u` treats inequalities between
possibly divergent quantities up to errors going to zero along the ultrafilter
`u`. All elements between real constants are real constants.
-/

section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Beal

variable {ι : Type*} (u : Ultrafilter ι)

namespace Asymptotic

variable {u} {f g : ι → ℝ} {a b : ℝ}

theorem mk_eq_zero : mk u f = 0 ↔ Tendsto f u (𝓝 0) := by
  simpa using mk_eq_const (u := u) (f := f) (a := 0)

variable {x y : Asymptotic u}

theorem const_mul (a b : ℝ) : const u (a*b) = a • const u b :=
  map_smul (const u) a b

end Asymptotic

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Asymptotic_Iteration
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

set_option autoImplicit false

open Filter

namespace OAI.NumberTheory.Beal

variable {ι κ : Type*} (u : Ultrafilter ι) (v : Ultrafilter κ)

namespace Asymptotic

variable {u v} {x y : ι → Asymptotic v}

theorem pack_congr (h : x =ᶠ[u] y) : pack u v x = pack u v y :=
  le_antisymm (pack_mono h.le) (pack_mono h.ge)

variable (u v)

theorem outer_mk (f : ι → ℝ) :
    outer u v (mk u f) = mk (tensor u v) (fun ik => f ik.1) := outerFn_mk ..

theorem pack_const (f : ι → ℝ) :
    pack u v (fun i => const v (f i)) = outer u v (mk u f) := by
  simp_rw [← mk_const, pack_mk, outer_mk]

@[simp]
theorem outer_const (a : ℝ) :
    outer u v (const u a) = const _ a := by simp_rw [← mk_const, outer_mk]

end Asymptotic
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Band
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal

namespace Band

variable {I J : Band} {r : ℝ}

variable (I)

theorem width_pos : 0 < I.width := sub_pos.mpr (one_div_lt_one_div_of_lt I.pos I.lt)

end Band
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Cost
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Beal
noncomputable section

open Real Filter Topology

variable {d d' s s' t : ℝ}

theorem boseCost_of_nonneg (hd : 0 ≤ d) (s : ℝ) :
    boseCost d s = -d * log (1 - exp (-s / d)) := by
  simp [boseCost, hd]

theorem boseCost_of_nonpos (hd : d ≤ 0) (s : ℝ) :
    boseCost d s = 0 := by
  simp [boseCost, hd]

@[simp] theorem boseCost_zero_left (s : ℝ) : boseCost 0 s = 0 :=
  boseCost_of_nonpos le_rfl _

private theorem aux (hd : 0 < d) (hs : 0 < s) : exp (-s / d) < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hs) hd)

private theorem charge_nonneg (hd : 0 < d) (hs : 0 < s) :
    0 ≤ -log (1 - exp (-s / d)) :=
  neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr (aux hd hs).le) (sub_le_self _ (exp_pos _).le))

theorem boseCost_nonneg (d : ℝ) (hs : 0 < s) :
    0 ≤ boseCost d s := by
  rcases le_or_gt d 0 with hd | hd
  · simp [boseCost_of_nonpos hd]
  rw [boseCost_of_nonneg hd.le, neg_mul, ← mul_neg]
  exact mul_nonneg hd.le (charge_nonneg hd hs)

theorem boseCost_scale (ht : 0 ≤ t) (d s : ℝ) :
    boseCost (t * d) (t * s) = t * boseCost d s := by
  rcases ht.eq_or_lt with h | h
  · simp [← h]
  rcases le_total d 0 with hd | hd
  · simp [boseCost_of_nonpos hd, boseCost_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ht hd)]
  rw [boseCost_of_nonneg (mul_nonneg ht hd), boseCost_of_nonneg hd,
      ← mul_neg t d, ← mul_neg t s, mul_div_mul_left _ _ h.ne', mul_assoc]

theorem boseCost_tendsto_atTop (d : ℝ) : Tendsto (boseCost d) atTop (𝓝 0) := by
  rcases le_or_gt d 0 with hd | hd
  · exact tendsto_const_nhds.congr (fun s => (boseCost_of_nonpos hd s).symm)
  have h : Tendsto (fun s => exp (-s / d)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const hd)
  have h' := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).log (by simp)
  unfold boseCost
  simpa [hd.le] using h'.const_mul (-d)

theorem tendsto_boseCost {X : Type*} {l : Filter X} {f g : X → ℝ}
    (hf : Tendsto f l (𝓝 d)) (hg : Tendsto g l (𝓝 s)) (hd : 0 < d) (hs : 0 < s) :
    Tendsto (fun x => boseCost (f x) (g x)) l (𝓝 (boseCost d s)) := by
  have hf' : Tendsto (fun x => max (f x) 0) l (𝓝 d) := by
    simpa [hd.le] using hf.max (tendsto_const_nhds (x := 0))
  rw [boseCost_of_nonneg hd.le]
  exact hf'.neg.mul ((tendsto_const_nhds.sub (hg.neg.div hf' hd.ne').rexp).log
    (sub_pos.mpr (aux hd hs)).ne')

open Finset

theorem boseCost_sub_nat (hd : 0 ≤ d) (hs : 0 < s) {n : ℕ} (hn : 0 < n) :
    boseCost d s - boseCost d (n * s) = d * log (∑ i ∈ range n, exp (-((i : ℝ) * s) / d)) := by
  rcases hd.eq_or_lt with h | h
  · simp [← h]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpow (i : ℕ) : exp (-((i : ℝ) * s) / d) = exp (-s / d) ^ i := by
    rw [← exp_nat_mul, ← mul_div_assoc, mul_neg]
  simp_rw [hpow]
  rw [geom_sum_eq (aux h hs).ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← hpow,
      boseCost_of_nonneg hd, boseCost_of_nonneg hd]
  rw [log_div (sub_pos.mpr (aux h (mul_pos hn' hs))).ne' (sub_pos.mpr (aux h hs)).ne']
  ring

theorem geom_le_boseCost (hd : 0 ≤ d) (hs : 0 < s) (n : ℕ) :
    d * log (∑ i ∈ range n, exp (-((i : ℝ) * s) / d)) ≤ boseCost d s := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa using boseCost_nonneg d hs
  rw [← boseCost_sub_nat hd hs hn]
  exact sub_le_self _ (boseCost_nonneg d (by positivity))

theorem boseCost_sub_nat_le (hd : 0 ≤ d) (hs : 0 < s) {n : ℕ} (hn : 0 < n) :
    boseCost d s - boseCost d (n * s) ≤ d * log n := by
  rw [boseCost_sub_nat hd hs hn]
  apply mul_le_mul_of_nonneg_left _ hd
  apply log_le_log
  · exact sum_pos (fun _ _ => exp_pos _) ⟨0, mem_range.mpr hn⟩
  · calc
      _ ≤ ∑ _ ∈ range n, (1 : ℝ) := by
        exact sum_le_sum fun i _ => exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hd)
      _ = n := by simp

end
end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_PriceModel
attribute [-instance] _root_.OAI.NumberTheory.Beal.Cone.Body.instAdd _root_.OAI.NumberTheory.Beal.Cone.Body.instAddCommMonoid _root_.OAI.NumberTheory.Beal.Cone.Body.instIsOrderedAddMonoid _root_.OAI.NumberTheory.Beal.Cone.Body.instPartialOrder _root_.OAI.NumberTheory.Beal.Cone.Body.instZero _root_.OAI.NumberTheory.Beal.Cone.Leg.instAdd _root_.OAI.NumberTheory.Beal.Cone.Leg.instAddCommMonoid _root_.OAI.NumberTheory.Beal.Cone.Leg.instPartialOrder _root_.OAI.NumberTheory.Beal.Cone.Leg.instZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis

namespace PriceModel
variable (L : PriceModel)

theorem ultra : IsNonarchimedean L.av := L.core.ultra

end PriceModel
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Leg
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Cone.Body.instAdd _root_.OAI.NumberTheory.Beal.Cone.Body.instAddCommMonoid _root_.OAI.NumberTheory.Beal.Cone.Body.instIsOrderedAddMonoid _root_.OAI.NumberTheory.Beal.Cone.Body.instPartialOrder _root_.OAI.NumberTheory.Beal.Cone.Body.instZero _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_add _root_.OAI.NumberTheory.Beal.Cone.Body.comap_comap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_id _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_sum _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.comap_zero _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.nonneg _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero _root_.OAI.NumberTheory.Beal.Degree.Lines.act_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone
open scoped Classical

namespace Leg
variable {L : PriceModel} {X Y Z I J : Type}

theorem le_iff {M N : Leg L X} : M ≤ N ↔ M.space ≤ N.space := Iff.rfl

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (Leg L X) where
  add_le_add_left _ _ h _ := by
    rw [le_iff, space_add, space_add, Submodule.mul_le]
    exact (fun _ hm _ hn => Submodule.mul_mem_mul (h hm) hn)

theorem mem_comap {M : Leg L X} {g : Y → X} {f : Y → L.K} :
    f ∈ (M.comap g).space ↔ ∃ u ∈ M.space, u ∘ g = f := Iff.rfl

theorem gen_span [Finite I] (f : I → X → L.K) (h) : (span L f h).Gen f := rfl

variable {M N : Leg L X} {f : I → X → L.K} {g : J → X → L.K}

theorem Gen.le (h : M.Gen f) (k : ∀ i, f i ∈ N.space) : M ≤ N := by
  rw [le_iff, ← h, Submodule.span_le, Set.range_subset_iff]
  exact k

theorem Gen.unique (h : M.Gen f) (k : N.Gen f) : M = N :=
  Leg.ext (Eq.trans (Eq.symm h) k)

theorem gen_zero : (0 : Leg L X).Gen (fun _ : Unit => 1) := by
  rw [Gen, space_zero, Submodule.one_eq_span, Set.range_const]

theorem Gen.add (h : M.Gen f) (k : N.Gen g) :
    (M + N).Gen (fun i : I × J => f i.1 * g i.2) := by
  rw [Gen, space_add, ← h, ← k, Submodule.span_mul_span, ← Set.image2_range]
  rfl

theorem Gen.comap (h : M.Gen f) (g : Y → X) :
    (M.comap g).Gen (fun i => f i ∘ g) := by
  unfold Gen Leg.comap
  dsimp only
  rw [← h, Submodule.map_span, ← Set.range_comp]
  rfl

@[simp] theorem comap_id (M : Leg L X) : M.comap id = M := by
  obtain ⟨_,_,h⟩ := M.exists_gen
  exact (h.comap id).unique h

@[simp] theorem comap_comap (M : Leg L X) (f : Y → X) (g : Z → Y) :
    (M.comap f).comap g = M.comap (f ∘ g) := by
  obtain ⟨_,_,h⟩ := M.exists_gen
  exact ((h.comap f).comap g).unique (h.comap _)

/-! ### A tap leg -/

variable [Finite X] {v : X → Y}

theorem mem_tap {u : X → L.K} :
    u ∈ (tap L v).space ↔ (∀ x, u x ∈ L.int) ∧ ∀ x x', v x = v x' → u x = u x' := Iff.rfl

@[simp] theorem comap_tap [Finite Z] (r : Z → X) :
    (tap L v).comap r = tap L (v ∘ r) :=
  (gen_tap.comap _).unique gen_tap

end Leg
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Power
attribute [-instance] _root_.OAI.NumberTheory.Beal.Cone.Body.instAdd _root_.OAI.NumberTheory.Beal.Cone.Body.instAddCommMonoid _root_.OAI.NumberTheory.Beal.Cone.Body.instIsOrderedAddMonoid _root_.OAI.NumberTheory.Beal.Cone.Body.instPartialOrder _root_.OAI.NumberTheory.Beal.Cone.Body.instZero _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_add _root_.OAI.NumberTheory.Beal.Cone.Body.comap_comap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_id _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_sum _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.comap_zero _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.nonneg _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Degree.Lines.act_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone

open Real
open scoped Classical

namespace PriceModel

variable (L : PriceModel)

theorem scl_mem_int {t} : L.scl t ∈ L.int ↔ 0 ≤ t := by
  simp [L.mem_int]

variable {X : Type} {M : Submodule L.int (X → L.K)} {f : X → L.K}

/-- Replace a scalar by one of no greater absolute value. -/
theorem shrink {a b} (hab : L.av a ≤ L.av b) (h : b • f ∈ M) : a • f ∈ M := by
  by_cases ha : a = 0
  · rw [ha, zero_smul]; exact M.zero_mem
  have bp := (L.av.pos ha).trans_le hab
  have bi : L.av (a / b) ≤ 1 := by rw [map_div₀]; exact (div_le_one bp).mpr hab
  have := L.smul_mem bi h
  rwa [smul_smul, div_mul_cancel₀ _ (L.av.pos_iff.mp bp)] at this

theorem shrink_scl {s t} (hst : s ≤ t) (h : L.scl s • f ∈ M) : L.scl t • f ∈ M :=
  L.shrink (by simpa using hst) h

/-! ## Monic reduction -/

section

open Polynomial

private theorem pow_span [Finite X] {f : X → L.K} (hf : ∀ x, L.av (f x) ≤ 1)
    (i : ℕ) : f ^ i ∈ Submodule.span L.int
      (Set.range (fun j : Fin (Nat.card X) => f ^ (j : ℕ))) := by
  let := Fintype.ofFinite X
  let a (x : X) : L.int := ⟨f x, hf x⟩
  let p : Polynomial L.int := ∏ x, (Polynomial.X - C (a x))
  have hm : p.Monic := monic_prod_of_monic _ _ fun x _ => monic_X_sub_C _
  have hd : p.natDegree = Nat.card X := by
    unfold p
    rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C _)]
    simp [Nat.card_eq_fintype_card]
  have hz : Polynomial.aeval f p = 0 := by
    funext x
    unfold p
    rw [map_prod, Finset.prod_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ x)
    rw [map_sub, aeval_X, aeval_C, Pi.sub_apply]
    exact sub_self _
  have le : (Algebra.adjoin L.int {f}).toSubmodule ≤ Submodule.span L.int
      (Set.range (fun j : Fin (Nat.card X) => f ^ (j : ℕ))) := by
    rw [← Submodule.span_range_natDegree_eq_adjoin hm hz, hd]
    apply Submodule.span_mono
    intro y hy
    let : DecidableEq (X → L.K) := fun _ _ => Classical.propDecidable _
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact ⟨⟨j,Finset.mem_range.mp hj⟩,rfl⟩
  exact le ((Algebra.adjoin ..).pow_mem (Algebra.self_mem_adjoin_singleton _ _) _)

end

/-- High powers follow from the first `Nat.card X`, also with a prefactor. -/
theorem pow_mem [Finite X] (hf : ∀ x, L.av (f x) ≤ 1) {h : X → L.K} (i : ℕ)
    (hmem : ∀ j, j ≤ i → j < Nat.card X → h * f ^ j ∈ M) :
    h * f ^ i ∈ M := by
  by_cases hi : i < Nat.card X
  · exact hmem i le_rfl hi
  have le : Submodule.span L.int (Set.range (fun j : Fin (Nat.card X) => f ^ (j : ℕ))) ≤
      M.comap (LinearMap.mulLeft L.int h) :=
    Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun j =>
      hmem j.val (j.isLt.le.trans (not_lt.mp hi)) j.isLt
  exact le (L.pow_span hf i)

end PriceModel

namespace Leg

variable {L : PriceModel} {X Y I : Type}

variable {M N : Leg L X} {f g : X → L.K}

theorem le_add_left (M N : Leg L X) : M ≤ M + N := le_add_of_nonneg_right N.nonneg

theorem le_add_right (M N : Leg L X) : N ≤ M + N := le_add_of_nonneg_left M.nonneg

theorem Closed.of_le (h : M + M ≤ M) : M.Closed :=
  le_antisymm h (le_add_left ..)

theorem Closed.of_mul (h : ∀ f ∈ M.space, ∀ g ∈ M.space, f*g ∈ M.space) : M.Closed :=
  .of_le (Submodule.mul_le.mpr h)

theorem Closed.pow_mem (h : M.Closed) (hf : f ∈ M.space) (n : ℕ) : f ^ n ∈ M.space := by
  induction n with
  | zero => rw [pow_zero]; exact M.one
  | succ n ih => rw [pow_succ]; exact h.mul_mem ih hf

theorem Closed.add (h : M.Closed) (k : N.Closed) : (M+N).Closed :=
  (add_add_add_comm M N M N).trans (congrArg₂ (· + ·) h k)

theorem Closed.add_le (h : M.Closed) {A B : Leg L X} (ha : A ≤ M) (hb : B ≤ M) :
    A + B ≤ M := (add_le_add ha hb).trans h.le

theorem Closed.sum {s : Finset I} {A : I → Leg L X} (h : ∀ i ∈ s, (A i).Closed) :
    (∑ i ∈ s, A i).Closed :=
  Finset.sum_induction _ _ (fun _ _ => Closed.add) closed_zero h

theorem Closed.sum_le (h : M.Closed) {s : Finset I} {A : I → Leg L X}
    (hle : ∀ i ∈ s, A i ≤ M) : ∑ i ∈ s, A i ≤ M :=
  Finset.sum_induction _ (· ≤ M) (fun _ _ => h.add_le) M.nonneg hle

@[simp] theorem closed_tap [Finite X] (p : X → Y) : (tap L p).Closed := by
  apply Closed.of_mul
  intro f hf g hg
  exact ⟨fun x => L.int.mul_mem (hf.1 x) (hg.1 x),
    fun x y h => congrArg₂ (· * ·) (hf.2 x y h) (hg.2 x y h)⟩

/-! ## Series and powers -/

variable [Finite X] {pen : ℕ → ℝ}

theorem gen_series_card (L : PriceModel) (f : X → L.K) (h : pen 0 = 0) :
    (series L f pen).Gen (fun i : Fin (Nat.card X) => L.scl (pen i.val) • f ^ i.val) := by
  rw [series, dite_eq_left h]
  exact gen_span ..

theorem gen_series (hf : ∀ x, L.av (f x) ≤ 1) (h : pen 0 = 0) (hm : Monotone pen) :
    (series L f pen).Gen (fun i => L.scl (pen i) • f ^ i) := by
  have H := gen_series_card L f h
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    change (fun _ => L.scl (pen i)) * f ^ i ∈ _
    apply L.pow_mem hf
    exact fun j hji hj => L.shrink_scl (hm hji) (H.mem ⟨j,hj⟩)
  · rw [← H]
    exact Submodule.span_mono (Set.range_subset_iff.mpr fun i => ⟨i.val,rfl⟩)

theorem comap_series [Finite Y] (hf : ∀ x, L.av (f x) ≤ 1) (h : pen 0 = 0)
    (hm : Monotone pen) (p : Y → X) :
    (series L f pen).comap p = series L (f ∘ p) pen :=
  ((gen_series hf h hm).comap p).unique (gen_series (f := f ∘ p) (fun _ => hf _) h hm)

theorem series_zero_pen (hf : ∀ x, L.av (f x) ≤ 1) :
    series L f 0 = power L f := (ite_eq_left hf).symm

theorem gen_power_card (hf : ∀ x, L.av (f x) ≤ 1) :
    (power L f).Gen (fun i : Fin (Nat.card X) => f ^ i.val) := by
  simpa only [Pi.zero_apply, PriceModel.scl_zero, one_smul, series_zero_pen hf]
    using (gen_series_card L f (pen := 0) rfl)

theorem gen_power (hf : ∀ x, L.av (f x) ≤ 1) :
    (power L f).Gen (fun i : ℕ => f ^ i) := by
  simpa only [Pi.zero_apply, PriceModel.scl_zero, one_smul, series_zero_pen hf]
    using (gen_series hf (pen := 0) rfl monotone_const)

theorem mem_power (hf : ∀ x, L.av (f x) ≤ 1) : f ∈ (power L f).space := by
  simpa only [pow_one] using (gen_power hf).mem 1

theorem comap_power [Finite Y] (hf : ∀ x, L.av (f x) ≤ 1) (p : Y → X) :
    (power L f).comap p = power L (f ∘ p) :=
  ((gen_power hf).comap p).unique (gen_power (f := f ∘ p) (fun _ => hf _))

@[simp] theorem closed_power (L : PriceModel) (f : X → L.K) : (power L f).Closed := by
  by_cases hf : ∀ x, L.av (f x) ≤ 1
  · have h := gen_power hf
    apply Closed.of_le
    exact (h.add h).le fun ij => by
      simpa only [pow_add] using h.mem (ij.1+ij.2)
  · rw [power, ite_eq_right hf]; exact closed_zero

theorem Closed.power_le (h : M.Closed) (hf : f ∈ M.space) : power L f ≤ M := by
  by_cases hb : ∀ x, L.av (f x) ≤ 1
  · exact (gen_power hb).le fun i => h.pow_mem hf i
  · rw [power, ite_eq_right hb]
    exact M.nonneg

@[simp] theorem power_const (L : PriceModel) (a : L.K) : power L (fun _ : X => a) = 0 := by
  by_cases ha : ∀ _x : X, L.av a ≤ 1
  · refine le_antisymm (closed_zero.power_le ?_) (nonneg _)
    cases isEmpty_or_nonempty X
    · rw [Subsingleton.elim (fun _ : X => a) 0]
      exact Submodule.zero_mem _
    · exact const_mem _ _ (ha (Classical.ofNonempty))
  · exact ite_eq_right ha

@[simp] theorem power_zero (L : PriceModel) : power L (0 : X → L.K) = 0 := power_const L _

theorem power_add_le (hf : ∀ x, L.av (f x) ≤ 1) (hg : ∀ x, L.av (g x) ≤ 1) :
    power L (f + g) ≤ power L f + power L g :=
  ((closed_power ..).add (closed_power ..)).power_le
    (Submodule.add_mem _ (le_add_left _ _ (mem_power hf)) (le_add_right _ _ (mem_power hg)))

theorem power_smul_le {a b : L.K} (hab : L.av a ≤ L.av b)
    (hb : ∀ x, L.av (b*f x) ≤ 1) :
    power L (a • f) ≤ power L (b • f) :=
  (closed_power ..).power_le (L.shrink hab (mem_power (f := b • f) hb))

/-- Powers of a scaled observation, with the scalar pulled out. -/
theorem gen_power_smul_card {a : L.K} (hf : ∀ x, L.av (a * f x) ≤ 1) :
    (power L (a • f)).Gen (fun i : Fin (Nat.card X) => a^i.val • (f^i.val)) := by
  simpa only [smul_pow] using gen_power_card (f := a • f) hf

theorem power_le_tap {p : X → Y}
    (hp : ∀ x y, p x = p y → f x = f y) :
    power L f ≤ tap L p := by
  by_cases hf : ∀ x, L.av (f x) ≤ 1
  · exact (closed_tap p).power_le ⟨hf,hp⟩
  · rw [power, ite_eq_right hf]; exact nonneg _

end Leg
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_LocalModel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Beal
noncomputable section

open Cone Filter

namespace LocalModel
open scoped Classical

variable {B : Type}

theorem tendsto_prec : Tendsto prec (U B).toFilter atTop :=
  tendsto_atTop.2 fun k => (eventually_ge_mem k ∅).mono fun _ hi => hi.1

end LocalModel

namespace LocalModel
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p) {i : ι B} {x y : B}
open scoped Classical

theorem threshold_pos (i : ι B) : 0 < L.threshold i :=
  pow_pos L.av_p_pos _

open scoped Topology in
theorem tendsto_threshold : Tendsto L.threshold (U B) (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one L.av_p_pos.le L.av_p_lt).comp tendsto_prec

theorem red_sub (hx : x ∈ L.S i) (hy : y ∈ L.S i) :
    L.red i (x - y) = L.red i x - L.red i y := by
  rw [L.red_of_mem ((L.S i).sub_mem hx hy), L.red_of_mem hx, L.red_of_mem hy]
  exact map_sub (L.π i) ⟨x, hx⟩ ⟨y, hy⟩

@[simp] theorem red_neg (i : ι B) (x : B) : L.red i (-x) = -L.red i x := by
  by_cases hx : x ∈ L.S i
  · simpa using L.red_sub (L.S i).zero_mem hx
  · simp [red, hx]

theorem red_pow (hx : x ∈ L.S i) (n : ℕ) :
    L.red i (x ^ n) = L.red i x ^ n := by
  rw [L.red_of_mem ((L.S i).pow_mem hx _), L.red_of_mem hx]
  exact map_pow (L.π i) ⟨x, hx⟩ n

theorem lift_red_sub (hx : x ∈ L.S i) :
    L.av (L.lift i (L.red i x) - x) ≤ L.threshold i :=
  (L.red_eq_iff (L.lift_mem _) hx).mp (L.red_lift _)

end LocalModel

end
end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Sector
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone

export OAI.NumberTheory.Transcendence.Tensor (Plane)
open MeasureTheory ProbabilityTheory

variable (s h k c : ℝ) (a b : Plane)

theorem up_sub : up (h-k) = up h - up k := by rw [sub_eq_add_neg, up_add, up_neg, sub_eq_add_neg]

end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_View_Basic
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic view identities and monotonicity

We often have definitional implications/equalities of the local
relations, but views bundle additional properties. This API lets one
work either at the level of views (e.g. as a semilattice), or at the
level of local data by reducing to `rel`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.View

variable {S S' S'' X Y Z : Type} {A B : Type*} {I : Sort*}

/-! ## Suprema -/

/-! ## Signals held -/

variable {V W : View S X} {s : S} {f : X → A} {g : X → B}

/-! ## Label changes and site changes -/

theorem map_map (V : View S X) (p : S → S') (q : S' → S'') :
    (V.map p).map q = V.map (q ∘ p) := by
  ext t x y
  exact ⟨fun h s e => h (p s) e s rfl,
         fun h _ e s e' => h s ((congrArg q e').trans e)⟩

/-! ## Products -/

/-! ## Centering -/

/-! ## Separation -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.View

/-! ## Compatibility with layout operations -/
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_AtSite
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_power _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_tap _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.Leg.power_const _root_.OAI.NumberTheory.Beal.Cone.Leg.power_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Degree.Lines.act_one _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone.Leg
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {L : PriceModel} {X Y I J : Type}
variable {M N : Leg L X} {f : I → X → L.K} {g : J → X → L.K}

theorem atSite_mono (h : M ≤ N) (a : Plane) : M.atSite a ≤ N.atSite a := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  obtain ⟨_,_,hg⟩ := N.exists_gen
  exact ((hf.atSite a).le_iff (hg.atSite a)).mpr (hg.sim a (fun i => h (hf.mem i)))

@[simp] theorem atSite_zero (a : Plane) : (0 : Leg L X).atSite a = 0 :=
  ((gen_zero.atSite a).eq_iff Body.zero_gen).mpr <|
    Fam.sim_equiv (Equiv.refl _) (fun _ _ _ => ⟨fun _ => trivial, fun _ _ => rfl⟩)
      (fun _ _ => rfl)

@[simp] theorem atSite_add (M N : Leg L X) (a : Plane) :
    (M+N).atSite a = M.atSite a + N.atSite a := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  obtain ⟨_,_,hg⟩ := N.exists_gen
  refine (((hf.add hg).atSite a).eq_iff ((hf.atSite a).add (hg.atSite a))).mpr <|
    Fam.sim_equiv (Equiv.refl _) ?_ (fun _ _ => rfl)
  rintro _ ⟨i,j⟩ ⟨i',j'⟩
  simp [Fam.atom,Fam.tmul,imp_and]

@[simp] theorem comap_atSite (M : Leg L X) (a : Plane) (v : Y → X) :
    (M.atSite a).comap v = (M.comap v).atSite a := by
  obtain ⟨_,_,hf⟩ := M.exists_gen
  exact ((hf.atSite a).comap v).unique ((hf.comap v).atSite a)

end OAI.NumberTheory.Beal.Cone.Leg
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Price
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor Filter
open scoped Classical

variable {L : PriceModel} {X Y : Type}

/-! ### Backs -/

namespace Body

theorem FrameLE.mono {b c : Body L X} {d d' : ℝ} (h : b.FrameLE c d) (hle : d ≤ d') :
    b.FrameLE c d' :=
  by
    intro Y _ _ f s hs
    exact (h f s hs).trans (add_le_add le_rfl hle)

end Body
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Batch
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Cone

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

variable {K X I : Type}

theorem Fam.Sim.tpi [Fintype I] [CommRing K] {R : Subring K} {t u : I → Fam K X}
    (h : ∀ i, (t i).Sim R (u i)) : (Fam.tpi t).Sim R (Fam.tpi u) := by
  let (i : I) := Fintype.ofFinite (t i).idx
  simp only [sim_iff] at h ⊢
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice h
  let a (i : I) (p : (Fam.tpi t).idx × (Fam.tpi u).idx) := (p.1 i, p.2 i)
  have ha (i : I) : ((Fam.tpi t).lay.prod (Fam.tpi u).lay).Local
      ((t i).lay.prod (u i).lay) (a i) := fun _ _ _ h => ⟨h.1 i, h.2 i⟩
  refine ⟨fun p => ∏ i, f i (a i p), Layout.pure_prod (fun i _ => (hf i).1.pull (ha i)), ?_⟩
  intro x y
  simp only [Fam.tpi, fun i => (hf i).2, Fintype.prod_sum, Finset.prod_mul_distrib, a,
    SubmonoidClass.coe_finsetProd]

end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.ExtendedRiemannHypothesis_Price_Soft
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Soft maximum API

Elementary arithmetic and finite-sum rules, for use with tensor prices.
`soft w c` is the log-sum-exp at width `w`, on the extended half-line
`WithBot ℝ`. For strictly positive width, the transform
`expBot (scaleBot w⁻¹ x)` takes soft maximum to plain sum
(`expBot_soft`).

We use natural logarithms. At width zero the soft maximum agrees with
the ordinary maximum. Most bounds include this endpoint. The width should be nonnegative; some identities are
stated generally where they do hold without this assumption.

Highlights:
* `soft_const`, `soft_le_add_log_card`, `le_soft`: basic bounds.
* `soft_fiberwise`: associativity.
* `sum_soft`, `nsmul_soft`: sums/cartesian products, like
  `Fintype.prod_sum` for ordinary products and sums.
* `continuous_soft`: continuity in the entries at fixed width.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Function

/-! ## Exponential -/

variable {x y : WithBot ℝ}

/-! ## Logarithm -/

variable {a b : ℝ}

lemma logBot_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    logBot (∏ i ∈ s, f i) = ∑ i ∈ s, logBot (f i) := by
  classical
  induction s using Finset.induction_on <;> simp_all [logBot_mul]

/-! ## Scaling -/

attribute [local simp] scaleBot_coe

/-! ## Basic soft maximum identities -/

/-! ## Iterated soft maximum -/

/-! ## Continuity -/

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ852BL.Beal_Cone_Geometry
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Slope integration and sectorial widths

Companion to `OAI.NumberTheory.Beal.Cone.Sector`. Link Gaussian width and slope integration;
deduce an elementary formula for the slope mass of an interval via a test
two-point width (integral of an absolute value) and its derivative.
-/

section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone

open MeasureTheory ProbabilityTheory
open Filter Topology
open OAI.NumberTheory.Transcendence.Tensor.Flat
open scoped RealInnerProductSpace Classical

variable {S T : Finset Plane} {a : Plane}

/-! ### Working directly with sector widths -/

namespace Sector

variable {I J : Sector}

lemma mass_mono (h : I ≤ J) : I.mass ≤ J.mass := measureReal_mono h

lemma mass_add (h : I.hi = J.lo) : (I ⊔ J).mass = I.mass + J.mass := by
  rw [mass_eq, mass_eq, mass_eq, lo_sup, hi_sup, min_eq_left (h ▸ I.lt.le),
    max_eq_right (h ▸ J.lt.le), h]
  ring

end Sector
end OAI.NumberTheory.Beal.Cone
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeTap
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]

namespace Probe
section
variable {b : ∀ i, Body (L.lab i) (X i)}

omit [Costs] in
theorem res_ofBody (h : Valid L b) (hji : J ≤ I) :
    (ofBody L I b).res J = ofBody L J b := by
  rw [← mk_ofBody h, ← mk_res _ hji, mk_ofBody]

theorem shiftSeq_ofBody (I : Sector) (h : Valid L b) (s : ι → Plane) :
    (ofBody L I b).shiftSeq s = ofBody L I (fun i => (b i).shift (s i)) := by
  rw [← mk_ofBody h, ← mk_ofBody (valid_shift h s), ← mk_shift]
  simp [Raw.ofBody, Raw.shift]

end

end Probe

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeFocus
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]
variable {P Q R : Probe L I X}
namespace Probe

/-! ## Masks -/

theorem tap_le_mask (h : J ≤ I) (hab : ∀ r ∈ J, temp r a ≤ temp r b) :
    (tap a : Probe L I X) ≤ mask J a b :=
  (focus_tap _ h).ge.trans (focus_mono h (tap_mono hab))

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadBounds
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}

namespace Read

variable [Costs]

theorem ub_finset_sup {κ : Type*} {d : Finset κ} {R S : κ → Read L A} {e : κ → Asymptotic u}
    (h : ∀ j ∈ d, (R j).UB (S j) (e j)) :
    (d.sup R).UB (d.sup S) (d.sum e) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using ub_refl (⊥ : Read L A)
  | @insert j d hj ih =>
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sum_insert hj]
    exact (h j (by simp)).sup (ih fun k hk => h k (by simp [hk]))

theorem Bound.cost (h : R.Bound S d) : R.cost ≤ S.cost + d := by
  simpa using h ⊥

theorem bound_zero (h : R ≤ S) : R.Bound S 0 :=
  (ub_zero h).bound

theorem Bound.mono (h : R.Bound S d) (hr : R' ≤ R) (hs : S ≤ S') :
    R'.Bound S' d := by
  simpa using (bound_zero hr).trans (h.trans (bound_zero hs))

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadComap
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

variable [Costs]

namespace Read
open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

theorem cost_comap {f : ∀ i, Y i ≃ X i}
    (hf : ∀ᶠ i in u, (B i).IsIso (A i) (f i))
    (R : Read L A) :
    (R.comap (fun i => f i) : Read L B).cost = R.cost := by
  have he : (Ctx.base L A).Iso (Ctx.base L B) f := by
    refine ⟨hf, Eventually.of_forall fun i => ?_⟩
    rw [Ctx.base_b, Ctx.base_b, Body.comap_tap]
    apply le_antisymm <;> apply Body.tap_mono
    · exact fun _ _ h => (f i).injective h
    · exact fun _ _ h => congrArg (f i) h
  rw [cost, cost, Ctx.eval_comap (Ctx.assigns_base ..)]
  exact he.eval R (fun _ => id)

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadRealization
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

namespace Ctx

variable {b : ∀ i, Body (L.lab i) (D i)}

theorem Free.price_add (h : Γ.Free b) (c : ∀ i, Body (L.lab i) (D i)) :
    (Γ.more (fun i => b i + c i)).price = (Γ.more c).price := by
  have k := (h.ext (Γ.more_ext c)).price
  simp only [Body.comap_id, more_more] at k
  exact (show (fun i => b i + c i) = fun i => c i + b i from funext fun _ => add_comm ..) ▸ k

end Ctx

namespace Read
open Ctx

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {R S : Read L A} {b c : ∀ i, Body (L.lab i) (X i)}

variable [Costs] {x : ∀ i, D i → X i}

theorem realizes_bot : (⊥ : Read L A).Realizes (fun _ => 0) := by
  intro D _ _ Γ x hx
  simp only [eval_bot hx, Body.comap_zero, (free_zero Γ).price, sub_self]

theorem Realizes.sup (h : R.Realizes b) (k : S.Realizes c) :
    (R ⊔ S).Realizes (fun i => b i + c i) := by
  intro D _ _ Γ x hx
  rw [h.eval_sup hx, h hx]
  have hx' : (Γ.more (fun i => (b i).comap (x i))).Assigns A x :=
    hx.ext (Γ.more_ext _)
  rw [k hx', more_more]
  simp only [Body.comap_add]
  abel

theorem realizes_finset_sup {κ : Type*} {d : Finset κ}
    {R : κ → Read L A} {b : κ → ∀ i, Body (L.lab i) (X i)}
    (h : ∀ j ∈ d, (R j).Realizes (b j)) :
    (d.sup R).Realizes (fun i => ∑ j ∈ d, b j i) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using (realizes_bot (L := L) (A := A))
  | @insert j d hj ih =>
    simp only [Finset.sup_insert, Finset.sum_insert hj]
    exact (h j (by simp)).sup (ih fun k hk => h k (by simp [hk]))

theorem realizes_add_tap_zero_iff (f : ∀ i, X i → Y i) :
    R.Realizes (fun i => Body.tap (L.lab i) 0 (f i) + b i) ↔ R.Realizes b := by
  unfold Realizes
  refine forall_congr' fun D => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun Γ => forall_congr' fun x => imp_congr_right fun hx => ?_
  simp only [Body.comap_add, Body.comap_tap]
  rw [← Free.price_add (hx.2.map f) (fun i => (b i).comap (x i))]
  rfl

theorem Realizes.add_tap_zero (h : R.Realizes b) (f : ∀ i, X i → Y i) :
    R.Realizes (fun i => Body.tap (L.lab i) 0 (f i) + b i) :=
  (realizes_add_tap_zero_iff f).mpr h

theorem Realizes.of_frame (h : R.Realizes b)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u,
      (b i).FrameLE (c i) ε ∧ (c i).FrameLE (b i) ε) :
    R.Realizes c := by
  intro D _ _ Γ x hx
  rw [h hx]
  have p : FLE L b c := fun ε he' => (he ε he').mono fun _ => And.left
  have q : FLE L c b := fun ε he' => (he ε he').mono fun _ => And.right
  exact congrArg (· - Γ.price) (le_antisymm
    (price_le_of_fle rfl ((p.comap x).add_left Γ.b))
    (price_le_of_fle rfl ((q.comap x).add_left Γ.b)))

theorem Realizes.ub (h : R.Realizes b) (k : S.Realizes c) {d : ι → ℝ}
    (he : ∀ᶠ i in u, (b i).FrameLE (c i) (d i)) :
    R.UB S (Asymptotic.mk u d) := by
  intro D _ _ Γ x hx
  rw [h hx, k hx, sub_add_eq_add_sub]
  refine sub_le_sub ?_ le_rfl
  unfold price
  rw [← Asymptotic.mk_add]
  apply Asymptotic.mk_mono
  filter_upwards [he, Γ.sep] with i hi hs
  exact (((hi.comap (x i)).add_left (Γ.b i)).cost (Γ.A i)
    (hs.add_right _) (hs.add_right _))

theorem Realizes.le (h : R.Realizes b) (k : S.Realizes c)
    (he : ∀ᶠ i in u, b i ≤ c i) : R ≤ S := by
  apply le_iff_ub_zero.mpr
  rw [← map_zero (Asymptotic.mk u)]
  exact h.ub k (he.mono fun _ hi => Body.frameLE_of_le hi)

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadModel
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)]
variable {R S : Read L A} {x : ∀ i, D i → X i}

namespace Read
open Ctx

variable [Costs] {r : Rig L X B}

theorem models_basic {b : ∀ i, Body (L.lab i) (X i)} :
    R.Models (.basic b) ↔ R.Realizes b := by
  unfold Models Realizes
  refine forall_congr' fun D => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun Γ => forall_congr' fun x => imp_congr_right fun hx => ?_
  have e : (Γ.more (fun i => (b i).comap (x i))).Iso (Γ.run (.basic b) x)
      (fun _ => Equiv.prodPUnit _) :=
    ⟨.of_forall fun _ _ _ _ => ⟨And.left, fun h => ⟨h, Env.rel_refl⟩⟩,
      .of_forall fun _ => by
        simp only [run_b, Rig.basic_b, more_b, Body.comap_add, Body.comap_comap]
        rfl⟩
  rw [e.price, Rig.basic_fee, sub_zero]

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadInterpolation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R₀ R₁ Rm S₀ S₁ Sm : Read L A} {t : ℝ}

variable [Costs] {x : ∀ i, D i → X i}

theorem Interp.le_sup (h : Interp t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Rm ≤ R₀ ⊔ R₁ := by
  apply le_of_eval
  intro D _ _ Γ x hx he
  have h₀ := (Ctx.eval_mono hx le_sup_left).trans he.le
  have h₁ := (Ctx.eval_mono hx le_sup_right).trans he.le
  exact (h.eval ht hx).trans (add_nonpos
    (smul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) h₀)
    (smul_nonpos_of_nonneg_of_nonpos ht.1 h₁))

theorem interp_finset_sup {κ : Type*} {d : Finset κ} {R₀ R₁ Rm : κ → Read L A}
    (h : ∀ j ∈ d, Interp t (R₀ j) (R₁ j) (Rm j)) :
    Interp t (d.sup R₀) (d.sup R₁) (d.sup Rm) := by
  classical
  induction d using Finset.induction with
  | empty => simpa using interp_refl t (⊥ : Read L A)
  | @insert j d hj ih =>
    simp only [Finset.sup_insert]
    exact (h j (by simp)).sup (ih fun k hk => h k (by simp [hk]))

section
variable {R S : Read L A} {b c bm : ∀ i, Body (L.lab i) (X i)}

theorem interp_of_slide
    (h : R.Realizes b) (k : S.Realizes c) (hm : Rm.Realizes bm)
    (he : ∀ᶠ i in u, Body.Slide t (b i) (c i) (bm i)) :
    Interp t R S Rm := by
  exact Blend.interp ⟨_, _, _, _, _, models_basic.mpr h, models_basic.mpr k,
    models_basic.mpr hm, he.mono (fun _ hi => hi.comap _), by simp⟩

end

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadBridge
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

section

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem Probe.read_mk (p : Raw L Y) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i)) :
    (mk I p).read f = Read.mk A ⟨_,p,f⟩ :=
  Read.ext fun _ _ hx => by
    rw [World.sees_read hf, World.has_mk, World.sees_mk, and_iff_right (hx.typed hf)]

end

variable [Costs]

namespace Probe
open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World

variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))

include hf

omit [Costs] in
theorem read_congr {g : ∀ i, X i → Y i} (h : ∀ᶠ i in u, f i = g i)
    (P : Probe L I Y) :
    (P.read f : Read L A) = P.read g := by
  have hg : ∀ᶠ i in u, (A i).Typed I (g i) := by
    filter_upwards [hf,h] with i hi ki using ki ▸ hi
  refine Read.ext fun _ _ hx => ?_
  simp only [sees_read hf, sees_read hg, hx, true_and]
  constructor <;> exact fun k => k.congr (h.mono fun _ hi => by rw [hi])

end Probe

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {t : ℝ}

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

variable {f : ∀ i, Y i → X i}
    (hf : ∀ᶠ i in u, (B i).Local (A i) (f i))
include hf

theorem comap_read [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
    {g : ∀ i, X i → Z i} (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (P : Probe L I Z) :
    ((P.read g : Read L A).comap f : Read L B) =
      P.read (fun i y => g i (f i y)) := by
  have h : ∀ᶠ i in u, (B i).Typed I (fun y => g i (f i y)) := by
    filter_upwards [hg,hf] with i hi ki using hi.comp ki
  exact ext fun _ _ hx => by
    simp [World.sees_comap hf, World.sees_read hg, World.sees_read h, hx, hx.map hf]

end Read

namespace Probe

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {b : ∀ i, Body (L.lab i) (X i)}

theorem realizes_read_ofBody [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (h : Valid L b)
    {f : ∀ i, Y i → X i} (hf : ∀ᶠ i in u, (B i).Typed I (f i)) :
    ((ofBody L I b).read f : Read L B).Realizes (fun i => (b i).comap (f i)) := by
  rw [← mk_ofBody h, read_mk _ hf]
  exact Read.realizes_mk_ofBody h f

end Probe

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_TensorAction
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor interface for the reading calculus

We allow *approximate* shears in raw probes, and assume the body can
always be made locally from taps.
-/

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
attribute [local instance] Cone.costs

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}

namespace Probe

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    {b : ∀ i, Body (L.lab i) (X i)}

theorem len_ofBody (I : Sector) (h : Valid L b) :
    (ofBody L I b).len = Asymptotic.mk u (fun i => (b i).cost (Env.atom I (X i))) :=
  Internal.Probe.len_ofBody I h

theorem res_ofBody (h : Valid L b) (hji : J ≤ I) :
    (ofBody L I b).res J = ofBody L J b :=
  Internal.Probe.res_ofBody h hji

theorem shiftSeq_ofBody (I : Sector) (h : Valid L b) (s : ι → Plane) :
    (ofBody L I b).shiftSeq s = ofBody L I (fun i => (b i).shift (s i)) :=
  Internal.Probe.shiftSeq_ofBody I h s

theorem realizes_read_ofBody [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (h : Valid L b)
    {f : ∀ i, Y i → X i} (hf : ∀ᶠ i in u, (B i).Typed I (f i)) :
    ((ofBody L I b).read f : Read L B).Realizes (fun i => (b i).comap (f i)) :=
  Internal.Probe.realizes_read_ofBody h hf

end Probe

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {R S : Read L A} {b c : ∀ i, Body (L.lab i) (X i)}

theorem realizes_tapSeq (s : ι → Plane) (f : ∀ i, X i → Y i) :
    (tapSeq s f : Read L A).Realizes (fun i => Body.tap (L.lab i) (s i) (f i)) :=
  Internal.Read.realizes_tapSeq s f

theorem realizes_tap (a : Plane) (f : ∀ i, X i → Y i) :
    (tap a f : Read L A).Realizes (fun i => Body.tap (L.lab i) a (f i)) :=
  realizes_tapSeq _ _

theorem Realizes.sup (h : R.Realizes b) (k : S.Realizes c) :
    (R ⊔ S).Realizes (fun i => b i + c i) :=
  Internal.Read.Realizes.sup h k

theorem realizes_finset_sup {κ : Type*} {d : Finset κ}
    {R : κ → Read L A} {b : κ → ∀ i, Body (L.lab i) (X i)}
    (h : ∀ j ∈ d, (R j).Realizes (b j)) :
    (d.sup R).Realizes (fun i => ∑ j ∈ d, b j i) :=
  Internal.Read.realizes_finset_sup h

theorem Realizes.cost (h : R.Realizes b) :
    R.cost = Asymptotic.mk u (fun i => (Body.tap (L.lab i) 0 id + b i).cost (A i)) :=
  Internal.Read.Realizes.cost h

theorem Realizes.add_tap_zero (h : R.Realizes b) (f : ∀ i, X i → Y i) :
    R.Realizes (fun i => Body.tap (L.lab i) 0 (f i) + b i) :=
  Internal.Read.Realizes.add_tap_zero h f

theorem Realizes.congr (h : R.Realizes b) (hbc : ∀ᶠ i in u, b i = c i) :
    R.Realizes c :=
  Internal.Read.Realizes.congr h hbc

theorem Realizes.of_frame (h : R.Realizes b)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u,
      (b i).FrameLE (c i) ε ∧ (c i).FrameLE (b i) ε) :
    R.Realizes c :=
  Internal.Read.Realizes.of_frame h he

theorem Realizes.ub (h : R.Realizes b) (k : S.Realizes c) {d : ι → ℝ}
    (he : ∀ᶠ i in u, (b i).FrameLE (c i) (d i)) :
    R.UB S (Asymptotic.mk u d) :=
  Internal.Read.Realizes.ub h k he

theorem Realizes.le (h : R.Realizes b) (k : S.Realizes c)
    (he : ∀ᶠ i in u, b i ≤ c i) : R ≤ S :=
  Internal.Read.Realizes.le h k he

end Read

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Shape
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile

namespace Shape

variable {R A : Type} [CommRing R] [CommRing A] (S : Shape)

lemma ext {x y : S.X R} (h : ∀ d, S.coord x d = S.coord y d) : x = y :=
  S.coord.injective <| funext h

@[simp]
lemma scale_one_apply (x : S.X R) : S.scale (1 : R) x = x :=
  S.ext (by simp)

@[simp]
lemma scale_zero_apply (x : S.X R) : S.scale (0 : R) x = 0 :=
  S.ext fun d => by simp [zero_pow (S.pos d).ne']

lemma scale_mul_apply (a b : R) (x : S.X R) :
    S.scale (a * b) x = S.scale a (S.scale b x) :=
  S.ext (by simp [mul_pow, mul_assoc])

lemma map_scale (f : R →+* A) (a : R) (x : S.X R) :
    S.map f (S.scale a x) = S.scale (f a) (S.map f x) :=
  S.ext (by simp)

end Shape
end OAI.NumberTheory.Beal.Profile
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Query
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel

open Cone ProbeCalculus Profile

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p)

theorem query_def (I : Sector) (S : Shape) (a c : Plane) (s : ℝ) :
    L.query I S a c s = Probe.ofBody L.series I (L.queryBody S a c s) := by rw [query]

end OAI.NumberTheory.Beal.LocalModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_SeedBasic
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open Filter Real
open scoped Topology

namespace Seed

variable (p : Nat.Primes) (n : ℕ)

section Labels
variable (A : Type) [Field A] [CharZero A] [IsAlgClosed A]
variable {p n}

theorem slot_finOrder (x : Fin (q p n)) : IsOfFinOrder (slot A x) :=
  isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, Nat.sub_pos_of_lt (one_lt_q p n), slot_pow A x⟩

theorem slot_ne_zero (x : Fin (q p n)) : slot A x ≠ 0 := by
  intro h
  have := slot_pow A x
  rw [h, zero_pow (Nat.sub_pos_of_lt (one_lt_q p n)).ne'] at this
  exact zero_ne_one this

theorem teich_pow (x : Fin (q p n)) : teich A x ^ q p n = teich A x := by
  unfold teich
  split
  · exact zero_pow (NeZero.ne _)
  · calc
      slot A x ^ q p n = slot A x ^ (q p n - 1 + 1) := by
        rw [Nat.sub_add_cancel (one_lt_q p n).le]
      _ = slot A x := by rw [pow_succ, slot_pow, one_mul]

theorem teich_integral (x : Fin (q p n)) : IsIntegral ℤ (teich A x) := by
  unfold teich
  split
  · exact isIntegral_zero
  · exact slot_integral A x

theorem teich_injective : Function.Injective (teich A (p := p) (n := n)) := by
  intro x y h
  unfold teich at h
  split_ifs at h with hx hy hy
  · exact hx.trans hy.symm
  · exact False.elim (slot_ne_zero A y h.symm)
  · exact False.elim (slot_ne_zero A x h)
  have hx' : x.val ≠ 0 := by simpa using hx
  have hy' : y.val ≠ 0 := by simpa using hy
  have hxy : x.val - 1 = y.val - 1 :=
    (root_isPrimitiveRoot A p n).pow_inj (by omega) (by omega) h
  exact Fin.ext (by omega)

end Labels

end Seed

namespace Seed
variable {b : ℝ}

section Value

variable (A : Type) [Field A] [CharZero A] [IsAlgClosed A]

attribute [local instance] OAI.NumberTheory.Beal.Seed.instFintypeIndex
theorem value_eq (x : Seed b) [Fintype (Index b)] : value A x = ∏ p, slot A (x p) := by
  unfold value
  congr
  exact Subsingleton.elim ..

theorem value_finOrder (x : Seed b) : IsOfFinOrder (value A x) :=
  Finset.prod_induction _ IsOfFinOrder (fun _ _ => IsOfFinOrder.mul)
    (by simp) (fun _ _ => slot_finOrder A _)

@[simp] theorem norm_embedding_value (σ : A →+* ℂ) (x : Seed b) :
    ‖σ (value A x)‖ = 1 := by
  apply IsOfFinOrder.norm_eq_one
  obtain ⟨n, hn, h⟩ := (value_finOrder A x).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, h, map_one]⟩

end Value

theorem tends_cutoff : Tendsto cutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_sqrt_atTop.comp tendsto_sqrt_atTop)

private theorem sqrt_sqrt_pow (hb : 0 ≤ b) : √(√b) ^ 4 = b := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt hb]

theorem tends_q (p : Nat.Primes) :
    Tendsto (q p) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt p.property.one_lt).comp
    (tendsto_atTop_mono (f := id) (g := fun n => n+1) (fun _ => Nat.le_succ _) tendsto_id)

theorem tends_div_q (p : Nat.Primes) :
    Tendsto (fun b : ℝ => b / (q p (cutoff b) : ℝ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun b => cutoff b + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tends_cutoff
  have hu := (tendsto_pow_const_div_const_pow_of_one_lt 4
    (by exact_mod_cast p.property.one_lt : 1 < (p.val : ℝ))).comp hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    exact div_nonneg hb (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    simp only [Function.comp_apply, q, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    exact div_le_div_of_nonneg_right
      ((sqrt_sqrt_pow hb).symm.le.trans <|
        pow_le_pow_left₀ (sqrt_nonneg _) (Nat.lt_floor_add_one _).le _)
      (by positivity)

end Seed
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ProbeMasks
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
open scoped Classical
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [Costs]

namespace World
open _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe

theorem has_mask_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (h : J ≤ I) (x : W.Val (fun i => ∀ j, X j i)) :
    W.Has (Probe.mask J a b : Probe L I _) x ↔
      ∀ j, W.Has (Probe.mask J a b : Probe L I (X j)) (fun i w => x i w j) := by
  constructor
  · exact fun hx j => hx.mask_map h (fun _ => Pi.evalAddMonoidHom _ j)
  · intro hx
    let := Fintype.ofFinite κ
    have e : x = ∑ j, (fun i w => Pi.single j (x i w j)) := by
      funext i w
      rw [Finset.sum_apply, Finset.sum_apply, Finset.univ_sum_single]
    rw [e]
    exact has_sum fun j _ => (hx j).mask_map h (fun i => AddMonoidHom.single (X · i) j)

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadTapBounds
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.instNonemptySamples _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter
set_option autoImplicit false

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {H : ι → Type} [∀ i, Finite (H i)] [∀ i, Nonempty (H i)]
variable {Γ : Ctx L D} {Δ : Ctx L H}

section

variable {X Y : Type}

private theorem mean_prod [Finite X] [Finite Y] [Nonempty Y] (f : X → ℝ) :
    (∑' z : X × Y, f z.1) / Nat.card (X × Y) = (∑' x : X, f x) / Nat.card X := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [tsum_fintype, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Fintype.card_prod,
    Nat.cast_mul, Nat.card_eq_fintype_card]
  rw [mul_comm _ (Fintype.card Y : ℝ)]
  exact mul_div_mul_left _ _ (by positivity)

end

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}
variable {x : ∀ i, D i → X i}
variable [Costs]

namespace Read

theorem tapSeq_bound (a b : ι → Plane) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (c : ∀ i, Y i → ℝ)
    (hc : ∀ᶠ i in u, ∀ s : Finset (Y i), (s : Set (Y i)) ⊆ Set.range (f i) →
        ∑ y ∈ s, Real.exp (-c i y) ≤ 1) :
    (tapSeq a f : Read L A).Bound (tapSeq b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r (a i) - temp r (b i)) 0) *
          ((∑' x, c i (f i x)) / Nat.card (X i)))) := by
  intro T
  have hx := Ctx.assigns_base L A
  rw [sup_comm _ T, sup_comm (tapSeq b f) T, cost, cost,
    Ctx.eval_sup hx, Ctx.eval_sup hx, add_assoc]
  apply add_le_add le_rfl
  simpa only [id_eq, mean_prod (fun x => c _ (f _ x))] using
    eval_move_tap_le (hx.ext (Ctx.request_ext _ T.rep (fun _ => id))) a b hf c hc

theorem tap_bound (a b : Plane) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (c : ∀ i, Y i → ℝ)
    (hc : ∀ᶠ i in u, ∀ s : Finset (Y i), (s : Set (Y i)) ⊆ Set.range (f i) →
        ∑ y ∈ s, Real.exp (-c i y) ≤ 1) :
    (tap a f : Read L A).Bound (tap b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r a - temp r b) 0) *
          ((∑' x, c i (f i x)) / Nat.card (X i)))) :=
  tapSeq_bound _ _ hf c hc

end Read

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_ReadingLaws
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The reading calculus (API)

-/

section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
attribute [local instance] Cone.costs

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)} {C : ∀ i, Env (Z i)}
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}

/-! ## Worlds, typing, tap supply -/

namespace World

theorem Typed.pair (hx : W.Typed I x) (hy : W.Typed I y) :
    W.Typed I (fun i w => (x i w, y i w)) :=
  Internal.World.Typed.pair hx hy

theorem typed_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    {x : W.Val (fun i => ∀ j, X j i)} :
    W.Typed I x ↔ ∀ j, W.Typed I (fun i w => x i w j) :=
  Internal.World.typed_pi

end World

/-! ## Worlds and probe logic -/

/-! ## Length, lattice, defect -/

namespace Probe

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q R : Probe L I X}

theorem defect_mono {P' Q' : Probe L I X} (hp : P ≤ P') (hq : Q' ≤ Q) :
    P.defect Q ≤ P'.defect Q' :=
  Internal.Probe.defect_mono hp hq

theorem cap_nonneg (h : tap a ≤ P) : 0 ≤ P.cap a :=
  sub_nonneg.mpr (len_mono h)

/-! ## Pull and transfer -/

/-! ## Sector restrictions -/

theorem res_pull (Q : Probe L I Y) (a : Plane) (f : ∀ i, X i →+ Y i) (h : J ≤ I) :
    (Q.pull a f).res J = (Q.res J).pull a f :=
  Internal.Probe.res_pull Q a f h

theorem len_split (P : Probe L I X) (h : I.Split J K) :
    P.len = (P.res J).len + (P.res K).len :=
  Internal.Probe.len_split P h

theorem len_partition (P : Probe L I X) {p : Finset Sector} (h : I.Partition p) :
    P.len = ∑ J ∈ p, (P.res J).len :=
  Internal.Probe.len_partition P h

/-! ## Focus -/

/-! ## Masks -/

theorem tap_le_mask (h : J ≤ I) (hab : ∀ r ∈ J, temp r a ≤ temp r b) :
    (tap a : Probe L I X) ≤ mask J a b :=
  Internal.Probe.tap_le_mask h hab

end Probe

namespace World

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem has_mask_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (h : J ≤ I) (x : W.Val (fun i => ∀ j, X j i)) :
    W.Has (Probe.mask J a b : Probe L I _) x ↔
      ∀ j, W.Has (Probe.mask J a b : Probe L I (X j)) (fun i w => x i w j) :=
  Internal.World.has_mask_pi h x

end World

/-! ## Reading order and logic -/

/-! ## Read bounds -/

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R S T R' S' : Read L A} {d e : Asymptotic u}

theorem Bound.cost (h : R.Bound S d) : R.cost ≤ S.cost + d :=
  Internal.Read.Bound.cost h

theorem Bound.mono (h : R.Bound S d) (hr : R' ≤ R) (hs : S ≤ S') :
    R'.Bound S' d :=
  Internal.Read.Bound.mono h hr hs

theorem Bound.sup_left (h : R.Bound S d) (T : Read L A) :
    (T ⊔ R).Bound (T ⊔ S) d :=
  Internal.Read.Bound.sup_left h T

theorem UB.trans (h : R.UB S d) (k : S.UB T e) : R.UB T (d+e) :=
  Internal.Read.UB.trans h k

theorem ub_finset_sup {κ : Type*} {d : Finset κ} {R S : κ → Read L A} {e : κ → Asymptotic u}
    (h : ∀ j ∈ d, (R j).UB (S j) (e j)) :
    (d.sup R).UB (d.sup S) (d.sum e) :=
  Internal.Read.ub_finset_sup h

/-! ## Basic costs -/

theorem tap_bound (a b : Plane) {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))
    (c : ∀ i, Y i → ℝ)
    (hc : ∀ᶠ i in u, ∀ s : Finset (Y i), (s : Set (Y i)) ⊆ Set.range (f i) →
        ∑ y ∈ s, Real.exp (-c i y) ≤ 1) :
    (tap a f : Read L A).Bound (tap b f)
      (Asymptotic.mk u (fun i =>
        I.width (fun r => max (temp r a - temp r b) 0) *
          ((∑' x, c i (f i x)) / Nat.card (X i)))) :=
  Internal.Read.tap_bound a b hf c hc

/-! ## Substitution -/

variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]

section

variable {f : ∀ i, Y i → X i}
    (hf : ∀ᶠ i in u, (B i).Local (A i) (f i))
include hf

theorem comap_read [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
    {g : ∀ i, X i → Z i} (hg : ∀ᶠ i in u, (A i).Typed I (g i))
    (P : Probe L I Z) :
    ((P.read g : Read L A).comap f : Read L B) =
      P.read (fun i y => g i (f i y)) :=
  Internal.Read.comap_read hf hg P

end

theorem cost_comap {f : ∀ i, Y i ≃ X i}
    (hf : ∀ᶠ i in u, (B i).IsIso (A i) (f i))
    (R : Read L A) :
    (R.comap (fun i => f i) : Read L B).cost = R.cost :=
  Internal.Read.cost_comap hf R

/-! ## Products, decoupling and fresh variables -/

end Read

/-! ## Reading comparison by defect -/

namespace Probe

variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {f : ∀ i, X i → Y i}
    (hf : ∀ᶠ i in u, (A i).Typed I (f i))

include hf

theorem read_congr {g : ∀ i, X i → Y i} (h : ∀ᶠ i in u, f i = g i)
    (P : Probe L I Y) :
    (P.read f : Read L A) = P.read g :=
  Internal.Probe.read_congr hf h P

end Probe

/-! ## Joint convexity -/

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {R₀ R₁ Rm S₀ S₁ Sm : Read L A} {t : ℝ}

theorem Interp.le_sup (h : Interp t R₀ R₁ Rm) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Rm ≤ R₀ ⊔ R₁ :=
  Internal.Read.Interp.le_sup h ht

theorem interp_finset_sup {κ : Type*} {d : Finset κ} {R₀ R₁ Rm : κ → Read L A}
    (h : ∀ j ∈ d, Interp t (R₀ j) (R₁ j) (Rm j)) :
    Interp t (d.sup R₀) (d.sup R₁) (d.sup Rm) :=
  Internal.Read.interp_finset_sup h

end Read

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal

open Cone ProbeCalculus Profile Filter MeasureTheory
open scoped ENNReal Topology

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

namespace LocalModel

theorem μ_def (L : LocalModel B p) (I : Sector) : L.μ I = BoseDist.zoom (fun h => L.pot I h 1) := by
  rw [μ]

end LocalModel

theorem LocalModel.bose [Bose] (L : LocalModel B p) : L.BoseLaws := Bose.laws L

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Angular
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Cone.Env.atom_rel _root_.OAI.NumberTheory.Beal.Cone.Env.local_atom _root_.OAI.NumberTheory.Beal.Cone.Env.pi_rel _root_.OAI.NumberTheory.Beal.Cone.Env.prod_rel _root_.OAI.NumberTheory.Beal.Cone.Env.rel_refl _root_.OAI.NumberTheory.Beal.Cone.Env.typed_atom _root_.OAI.NumberTheory.Beal.Cone.Rows.env_atom _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.typed_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone Filter MeasureTheory Topology

theorem Angular.sub {f g : Sector → ℝ} (hf : Angular f) (hg : Angular g) :
    Angular (fun I => f I - g I) :=
  fun _ _ _ h => by dsimp only; rw [hf h, hg h]; abel

theorem Angular.add {f g : Sector → ℝ} (hf : Angular f) (hg : Angular g) :
    Angular (fun I => f I + g I) :=
  fun _ _ _ h => by dsimp only; rw [hf h, hg h]; abel

theorem Angular.mul {f : Sector → ℝ} (hf : Angular f) (c : ℝ) :
    Angular (fun I => c * f I) :=
  fun _ _ _ h => by dsimp only; rw [hf h, mul_add]

theorem angular_mass : Angular Sector.mass := by
  intro I J K h
  have e : J ⊔ K = I :=
    le_antisymm (sup_le h.left_le h.right_le)
      (Sector.le_iff.mpr (by simp; exact ⟨.inl h.1.ge, .inr h.2.2.ge⟩))
  rw [← e]
  exact Sector.mass_add h.2.1

/-- Every sufficiently large sector can be split around `I`. -/
theorem eventually_split (I : Sector) :
    ∀ᶠ D in (atTop : Filter Sector),
      ∃ J K E, D.Split J E ∧ E.Split I K := by
  let D₀ : Sector := ⟨I.lo - 1, I.hi + 1, by linarith [I.lt]⟩
  filter_upwards [eventually_ge_atTop D₀] with D h
  have h₁ : D.lo < I.lo := lt_of_le_of_lt (Sector.le_iff.mp h).1 (sub_lt_self _ one_pos)
  have h₂ : I.hi < D.hi := lt_of_lt_of_le (lt_add_of_pos_right _ one_pos) (Sector.le_iff.mp h).2
  exact ⟨⟨_,_,h₁⟩, ⟨_,_,h₂⟩, ⟨_,_,I.lt.trans h₂⟩, ⟨rfl,rfl,rfl⟩, rfl,rfl,rfl⟩

theorem Angular.le_of_tendsto {f g : Sector → ℝ} (hf : Angular f)
    (hf0 : ∀ I, 0 ≤ f I) (hg : ∀ I, f I ≤ g I) {b : ℝ}
    (h : Tendsto g atTop (𝓝 b)) (I : Sector) : f I ≤ b := by
  apply ge_of_tendsto h
  filter_upwards [eventually_split I] with D hD
  obtain ⟨J,K,E,h₁,h₂⟩ := hD
  calc
    f I ≤ f J + (f I + f K) := by linarith [hf0 J, hf0 K]
    _ = f D := by rw [hf h₁, hf h₂]
    _ ≤ g D := hg D

theorem tends_mass : Tendsto Sector.mass atTop (𝓝 1) := by
  let J (n : ℕ) : Sector := ⟨-(n+1), n+1, by linarith⟩
  have hm : Monotone (fun n => (J n : Set ℝ)) := by
    intro n m h
    change J n ≤ J m
    rw [Sector.le_iff]
    dsimp only [J]
    constructor <;> gcongr
  have hu : ⋃ n, (J n : Set ℝ) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    refine Set.mem_iUnion.mpr ⟨n, Sector.mem_iff.mpr ?_⟩
    simp only [J]
    constructor <;> linarith [(abs_lt.mp hn).1, (abs_lt.mp hn).2]
  have h := tendsto_measure_iUnion_atTop (μ := slopeVol) hm
  rw [hu, measure_univ] at h
  have h' : Tendsto (fun n => (J n).mass) atTop (𝓝 1) := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.tendsto_toReal (by simp)).comp h
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨n, hn⟩ := (h'.eventually (lt_mem_nhds ha)).exists
    filter_upwards [eventually_ge_atTop (J n)] with I hI using
      lt_of_lt_of_le hn (Sector.mass_mono hI)
  · intro a ha
    exact .of_forall fun I => lt_of_le_of_lt I.mass_le_one ha

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Slice
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.BoseSlice
open Real Filter Topology

variable {m n : ℕ}

theorem sum_val {D} (w : Slice m n D) :
    ∑ i, (w.val i).val = D.val :=
  congrArg Fin.val w.property

theorem descent {D} {v w : Slice m n D} (h : v ≠ w) :
    ∃ i, v.val i < w.val i := by
  by_contra! hn
  have e := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) fun i _ =>
    (Fin.le_def.mp (hn i))).mp ((sum_val w).trans (sum_val v).symm)
  exact h.symm (Subtype.ext (funext fun i => Fin.ext (e i (Finset.mem_univ _))))

private theorem slow (a : ℝ) (h : ∀ n : ℕ, a^n ≤ n*m + (1 : ℝ)) : a ≤ 1 := by
  by_contra! ha
  have h0 : Tendsto (fun n : ℕ => (n*m+1) / a^n) atTop (𝓝 0) := by
    have c := (tendsto_pow_const_div_const_pow_of_one_lt 1 ha).mul_const (m : ℝ)
    simpa only [add_div, div_mul_eq_mul_div, pow_one, pow_zero, zero_mul, add_zero]
      using c.add (tendsto_pow_const_div_const_pow_of_one_lt 0 ha)
  exact not_le_of_gt zero_lt_one (ge_of_tendsto' h0 fun n =>
    (one_le_div (pow_pos (zero_lt_one.trans ha) n)).mpr (h n))

private theorem expansion (n : ℕ) (s d : ℝ) :
    (∑ j : Fin m, exp (-((j.val : ℝ) * s) / d)) ^ n =
      ∑ D, Nat.card (Slice m n D) * exp (-((D.val : ℝ) * s) / d) := by
  have e := Fintype.prod_sum (fun (_ : Fin n) (j : Fin m) =>
    exp (-((j.val : ℝ) * s) / d))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [e, ← Fintype.sum_fiberwise degree]
  refine Finset.sum_congr rfl fun D _ => ?_
  let p := exp (-((D.val : ℝ) * s) / d)
  calc
    _ = ∑ _ : Slice m n D, p := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← exp_sum]
      simp only [p, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib,
        ← Nat.cast_sum, sum_val]
    _ = Nat.card (Slice m n D) * p := by simp [Nat.card_eq_fintype_card]

/-- Slice estimate implies sharp lower bound. -/
theorem lower {d s t : ℝ} (hd : 0 < d) (hs : 0 < s) (hm : 0 < m)
    (h : ∀ (n : ℕ) (D) [Nonempty (Slice m n D)],
      d * log (Nat.card (Slice m n D)) ≤ n*t + D.val*s) :
    boseCost d s - boseCost d (m*s) ≤ t := by
  have := NeZero.mk hm.ne'
  rw [boseCost_sub_nat hd.le hs hm, ← Fin.sum_univ_eq_sum_range, mul_comm d,
    ← le_div_iff₀ hd, log_le_iff_le_exp (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty),
    ← div_le_one (exp_pos _)]
  apply slow (m := m)
  intro n
  rw [div_pow, expansion, div_le_iff₀ (pow_pos (exp_pos _) _), ← exp_nat_mul]
  calc
    _ ≤ ∑ _ : Fin (n*m+1), exp (n * (t / d)) := by
      refine Finset.sum_le_sum fun D _ => ?_
      rcases isEmpty_or_nonempty (Slice m n D) with hempty | hne
      · rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_mul]
        exact (exp_pos _).le
      · have hc : (0 : ℝ) < Nat.card (Slice m n D) := by exact_mod_cast Nat.card_pos
        rw [← log_le_iff_le_exp (mul_pos hc (exp_pos _)),
          log_mul hc.ne' (exp_pos _).ne', log_exp, ← mul_div_assoc, ← le_sub_iff_add_le,
          ← sub_div, le_div_iff₀ hd, sub_neg_eq_add, mul_comm _ d]
        exact h n D
    _ = _ := by simp

end OAI.NumberTheory.Beal.BoseSlice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Newton
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Degree.Lines.act_one _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.BoseSlice
open Cone Finset Real

variable {L : PriceModel} {X D : Type} {M : Leg L X}
variable {s : ℝ}

private theorem rescue_of_spikes [Costs] [Finite X] (c : Plane)
    (h : ∀ w : X, ∃ g ∈ M.space, L.av (g w) = exp (-s) ∧ ∀ v ≠ w, g v = 0) :
    (Body.tap L c id).FrameLE (M.atSite c) s := by
  choose g hg hnorm hzero using h
  have hne (w : X) : g w w ≠ 0 := L.av.pos_iff.mp (by rw [hnorm]; positivity)
  rw [← Leg.tap_atSite]
  suffices hp : ∀ f ∈ (Leg.tap L (id : X → X)).space, L.scl s • f ∈ M.space by
    simpa using Costs.leg_discount c _ (L.scl_ne_zero s) hp
  intro f hf
  let a (w : X) := (L.scl s / g w w) * f w
  have ha (w : X) : L.av (a w) ≤ 1 := by
    simpa [a, hnorm, map_div₀] using (L.mem_int.mp ((Leg.mem_tap.mp hf).1 w))
  let := Fintype.ofFinite X
  have eq : L.scl s • f = ∑ w, a w • g w := by
    funext v
    rw [Finset.sum_apply, sum_eq_single v]
    · simp only [Pi.smul_apply, smul_eq_mul, a]
      rw [mul_right_comm _ (f v) (g v v), div_mul_cancel₀ _ (hne v)]
    · intro w _ hw
      rw [Pi.smul_apply, hzero w v hw.symm, smul_zero]
    · simp
  rw [eq]
  exact M.space.sum_mem (fun w _ => L.smul_mem (ha w) (hg w))

variable {u : L.K}

/-- A spike built from as many factors as the degree. -/
private theorem spike (hM : M.Closed) (w : X) [Fintype D]
    (hu : L.av u = exp (-s))
    (t : D → X → L.K)
    (ht : ∀ d, u • t d ∈ M.space)
    (hnorm : ∀ d, L.av (t d w) = 1)
    (hk : ∀ v ≠ w, ∃ d, t d v = 0) :
    ∃ g ∈ M.space, L.av (g w) = exp (-(Fintype.card D * s)) ∧ ∀ v ≠ w, g v = 0 := by
  refine ⟨∏ d, u • t d, hM.subring.prod_mem (fun d _ => ht d), ?_, ?_⟩
  · rw [prod_apply, map_prod]
    simp [hnorm, hu, ← exp_nat_mul]
  · intro v hv
    obtain ⟨d, hd⟩ := hk v hv
    rw [prod_apply]
    exact prod_eq_zero (mem_univ d) (by simp [hd])

private theorem factor_mem {y : X → L.K} (hy : u • y ∈ M.space)
    {z : L.K} (hz : L.av (u*z) ≤ 1) :
    u • (fun v => y v - z) ∈ M.space := by
  change u • (y - fun _ => z) ∈ _
  rw [smul_sub]
  exact M.space.sub_mem hy (M.const_mem _ hz)

private theorem int_mul (hs : 0 ≤ s) (hu : L.av u = exp (-s))
    {z : L.K} (hz : L.av z ≤ 1) : L.av (u*z) ≤ 1 := by
  rw [map_mul, hu]
  exact (mul_le_of_le_one_left (L.av.nonneg _) (by simpa using hs)).trans hz

variable [Costs]

private theorem rescue_label_id [Finite X] (c : Plane)
    (hs : 0 ≤ s) (hu : L.av u = exp (-s)) {x : X → L.K}
    (hx : ∀ i, L.av (x i) ≤ 1) (hsep : Pairwise fun i j => L.av (x i - x j) = 1) :
    (Body.tap L c id).FrameLE ((Leg.power L (u • x)).atSite c)
      (((Nat.card X : ℝ) - 1) * s) := by
  apply rescue_of_spikes
  intro w
  classical
  let := Fintype.ofFinite X
  have : Nonempty X := ⟨w⟩
  have eq : (Nat.card X : ℝ) - 1 = Fintype.card {v // v ≠ w} := by
    simp [Fintype.card_subtype_compl, Nat.card_eq_fintype_card,
      Nat.cast_sub (show 1 ≤ Fintype.card X from Fintype.card_pos)]
  rw [eq]
  have mem := Leg.mem_power (f := u • x) (fun i => int_mul hs hu (hx i))
  exact spike (Leg.closed_power ..) w hu (fun (i : {v // v ≠ w}) v => x v - x i.val)
    (fun i => factor_mem mem (int_mul hs hu (hx i.val)))
    (fun i => hsep i.property.symm)
    (fun v hv => ⟨⟨v,hv⟩, sub_self _⟩)

/-- Single-coordinate rescue. -/
theorem rescue_label [Finite X] {Y : Type} [Finite Y] (c : Plane) (f : X → Y)
    (hs : 0 ≤ s) (hu : L.av u = exp (-s)) {x : Y → L.K}
    (hx : ∀ i, L.av (x i) ≤ 1) (hsep : Pairwise fun i j => L.av (x i - x j) = 1) :
    (Body.tap L c f).FrameLE ((Leg.power L (fun z => u * x (f z))).atSite c)
      (((Nat.card Y : ℝ) - 1) * s) := by
  have h := (rescue_label_id c hs hu hx hsep).comap f
  rw [Leg.comap_atSite, Leg.comap_power (f := u • x) (fun i => int_mul hs hu (hx i)), Body.comap_tap] at h
  exact h

omit [Costs] in
theorem atSite_sum {α : Type*} (t : Finset α) (f : α → Leg L X) (c : Plane) :
    (∑ i ∈ t, f i).atSite c = ∑ i ∈ t, (f i).atSite c := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp [hi, ih]

variable {m n : ℕ}

/-- Multivariate rescue at the slice's total degree. -/
theorem rescue_slice (c : Plane)
    (hs : 0 ≤ s) (hu : L.av u = exp (-s)) {x : Fin m → L.K}
    (hx : ∀ i, L.av (x i) ≤ 1) (hsep : Pairwise fun i j => L.av (x i - x j) = 1)
    (k : Fin (n*m+1)) :
    (Body.tap L c id).FrameLE
      (∑ i, (Leg.power L (fun v : Slice m n k => u * x (v.val i))).atSite c)
      (k.val * s) := by
  let y (i) (v : Slice m n k) := x (v.val i)
  let M := ∑ i, Leg.power L (u • y i)
  rw [← atSite_sum]
  apply rescue_of_spikes (M := M)
  intro w
  have mem (i) : u • y i ∈ M.space := by
    have h : Leg.power L (u • y i) ≤ M :=
      single_le_sum (f := fun j => Leg.power L (u • y j)) (by simp) (mem_univ i)
    exact h (Leg.mem_power (fun v => int_mul hs hu (hx (v.val i))))
  have hclosed : M.Closed := Leg.Closed.sum (fun _ _ => Leg.closed_power ..)
  let J := Σ i, Fin (w.val i).val
  have eq : Fintype.card J = k.val := by simp [J, sum_val]
  let lab (j : J) : Fin m := ⟨j.2.val, j.2.isLt.trans (w.val j.1).isLt⟩
  rw [← eq]
  refine spike hclosed w hu (fun j v => y j.1 v - x (lab j))
    (fun j => factor_mem (mem j.1) (int_mul hs hu (hx (lab j)))) ?_ ?_
  · intro j
    exact hsep (Fin.ne_of_gt j.2.isLt)
  · intro v hv
    obtain ⟨i, hi⟩ := descent hv
    exact ⟨⟨i, ⟨_, hi⟩⟩, sub_self _⟩

end OAI.NumberTheory.Beal.BoseSlice
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_WeightedPowers
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Degree.Lines.act_one _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {i : ι B} {u v : B}
variable {E F : Type} [Finite E]
variable (S T V : Shape)

theorem coord_select (x : S.X (L.R i)) (d : S.D) :
    (S.coord (select S x) d).val = L.lift i (S.coord x d) := by
  simp [select]

@[simp] theorem π_select (x : S.X (L.R i)) :
    S.map (L.π i) (select S x) = x := by
  apply S.ext
  intro d
  rw [S.coord_map, ← red_coe, coord_select, red_lift]

theorem coord_obs (u : B) (x : S.X (L.S i)) (d : S.D) :
    S.coord (S.scale u (S.map (L.S i).subtype x)) d = obs S u x d := by
  rw [S.coord_scale, S.coord_map]
  rfl

theorem int_obs (hu : L.av u ≤ 1) (x : S.X (L.S i)) (d : S.D) :
    L.av (obs S u x d) ≤ 1 :=
  L.int.mul_mem (L.int.pow_mem hu _) (L.av_le_one_of_mem (S.coord x d).property)

theorem weighted_eq [Fintype S.D] (u : B) (x : E → S.X (L.S i)) :
    weighted S u x = ∑ d, Leg.power L.lab (fun e => obs S u (x e) d) := by
  cases Subsingleton.elim (inferInstance : Fintype S.D) (Fintype.ofFinite S.D)
  rfl

theorem queryLeg_eq (L : LocalModel B p) (s : ℝ) (i : ι B) :
    L.queryLeg S s i = weighted S (L.lab.scl s) (select S) := by
  unfold weighted queryLeg
  simp_rw [coord_select]

theorem weighted_id (u : B) (x : E → L.S i) :
    weighted Shape.id u x = Leg.power L.lab (fun e => u * (x e).val) := by
  rw [weighted_eq, Fintype.sum_unique]
  simp [Shape.id, obs]

theorem closed_weighted (u : B) (x : E → S.X (L.S i)) :
    (weighted S u x).Closed := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq]
  exact Leg.Closed.sum (fun _ _ => Leg.closed_power ..)

theorem le_tap (u : B) (x : E → S.X (L.S i)) :
    weighted S u x ≤ Leg.tap L.lab id := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq]
  exact (Leg.closed_tap _).sum_le (fun _ _ => Leg.power_le_tap (by simp))

omit [Finite E] in
theorem atSite_sum {D : Type*} (s : Finset D) (f : D → Leg L.lab E) (c : Plane) :
    (∑ d ∈ s, f d).atSite c = ∑ d ∈ s, (f d).atSite c :=
  map_sum (AddMonoidHom.mk ⟨(Leg.atSite · c), Leg.atSite_zero c⟩
    (fun _ _ => Leg.atSite_add ..)) f s

theorem comap_weighted [Finite F] (hu : L.av u ≤ 1) (x : E → S.X (L.S i)) (f : F → E) :
    (weighted S u x).comap f = weighted S u (x ∘ f) := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq, weighted_eq]
  refine (map_sum (AddMonoidHom.mk ⟨(Leg.comap · f), Leg.comap_zero f⟩
    (fun _ _ => Leg.comap_add ..)) _ _).trans ?_
  exact Finset.sum_congr rfl (fun _ _ => Leg.comap_power (fun _ => int_obs S hu _ _) f)

theorem weighted_mono (hv : L.av v ≤ 1) (huv : L.av u ≤ L.av v)
    (x : E → S.X (L.S i)) :
    weighted S u x ≤ weighted S v x := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq, weighted_eq]
  refine Finset.sum_le_sum (fun d _ => ?_)
  refine Leg.power_smul_le (L := L.lab) (a := u ^ S.w d) (b := v ^ S.w d)
      (f := fun e => (S.coord (x e) d).val) ?_ (fun e => int_obs S hv (x e) d)
  rw [map_pow, map_pow]
  exact pow_le_pow_left₀ (L.av.nonneg _) huv _

theorem weighted_congr (hu : L.av u ≤ 1) (huv : L.av u = L.av v)
    (x : E → S.X (L.S i)) : weighted S u x = weighted S v x :=
  le_antisymm (weighted_mono S (huv ▸ hu) huv.le x) (weighted_mono S hu huv.ge x)

theorem weighted_scale (u : B) (v : L.S i) (x : E → S.X (L.S i)) :
    weighted S u (fun e => S.scale v (x e)) = weighted S (u * (v : B)) x := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq, weighted_eq]
  simp [obs, mul_pow, mul_assoc]

theorem component_le (u : B) (x : E → S.X (L.S i)) (d : S.D) :
    Leg.power L.lab (fun e => obs S u (x e) d) ≤ weighted S u x := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq]
  exact Finset.single_le_sum (f := fun d => Leg.power L.lab (fun e => obs S u (x e) d))
    (fun _ _ => Leg.nonneg _) (Finset.mem_univ d)

section witness
variable {M : Leg L.lab E} (hM : M.Closed)

private theorem le_of_presents {x : E → S.X (L.S i)}
    (x' : S.X hM.subring) (hx : Presents S hM u x x') :
    weighted S u x ≤ M := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq]
  refine hM.sum_le (fun d _ => hM.power_le ?_)
  have heq : (fun e => obs S u (x e) d) = (S.coord x' d).val := by
    funext e
    rw [← coord_obs, ← hx e, S.coord_map]
    rfl
  rw [heq]
  exact (S.coord x' d).property

private theorem presents_of_le (hu : L.av u ≤ 1)
    {x : E → S.X (L.S i)} (h : weighted S u x ≤ M) :
    ∃ x', Presents S hM u x x' := by
  let f (d : S.D) : hM.subring :=
    ⟨(fun e => obs S u (x e) d), h (component_le S u x d
      (Leg.mem_power (fun e => int_obs S hu (x e) d)))⟩
  exact ⟨S.coord.symm f, fun e => S.ext fun d => by
    rw [coord_obs, S.coord_map, Equiv.apply_symm_apply]
    rfl⟩

end witness

theorem weighted_neg_le (hu : L.av u ≤ 1) (x : E → S.X (L.S i)) :
    weighted S u (fun e => -(x e)) ≤ weighted S u x := by
  have h := closed_weighted S u x
  obtain ⟨x', hx⟩ := presents_of_le S h hu le_rfl
  refine le_of_presents S h (-x') (fun e => ?_)
  rw [map_neg, hx e, map_neg, map_neg]

theorem weighted_add_le (hu : L.av u ≤ 1) (x y : E → S.X (L.S i)) :
    weighted S u (fun e => x e + y e) ≤ weighted S u x + weighted S u y := by
  have h := (closed_weighted S u x).add (closed_weighted S u y)
  obtain ⟨x', hx⟩ := presents_of_le S h hu (Leg.le_add_left ..)
  obtain ⟨y', hy⟩ := presents_of_le S h hu (Leg.le_add_right ..)
  refine le_of_presents S h (x' + y') (fun e => ?_)
  rw [map_add, hx e, hy e, map_add, map_add]

variable {S T V}
variable {m n : ℕ}

theorem weighted_unary_le (g : Shape.Unary m n S T)
    (hu : L.av u ≤ 1) (x : E → S.X (L.S i)) :
    weighted T (u ^ n) (fun e => g.f (x e)) ≤ weighted S (u ^ m) x := by
  have h := closed_weighted S (u ^ m) x
  obtain ⟨x', hx⟩ := presents_of_le S h (L.int.pow_mem hu m) le_rfl
  refine le_of_presents T h (g.f x') (fun e => ?_)
  rw [g.map_f, hx e, g.f_scale, g.map_f]

theorem weighted_bilin_le (g : Shape.Bilin S T V)
    (hu : L.av u ≤ 1) (hv : L.av v ≤ 1) (x : E → S.X (L.S i)) (y : E → T.X (L.S i)) :
    weighted V (u*v) (fun e => g.f (x e) (y e)) ≤ weighted S u x + weighted T v y := by
  have h := (closed_weighted S u x).add (closed_weighted T v y)
  obtain ⟨x', hx⟩ := presents_of_le S h hu (Leg.le_add_left ..)
  obtain ⟨y', hy⟩ := presents_of_le T h hv (Leg.le_add_right ..)
  refine le_of_presents V h (g.f x' y') (fun e => ?_)
  rw [g.map_f, hx e, hy e, g.scale_l, g.scale_r, g.map_f, V.scale_mul_apply]

theorem le_weighted_unary {g : Shape.Unary m n S T}
    (hg : g.Reflects) (u : B) (x : E → S.X (L.S i)) :
    weighted S (u ^ m) x ≤ weighted T (u ^ n) (fun e => g.f (x e)) := by
  let := Fintype.ofFinite S.D
  rw [weighted_eq]
  refine (closed_weighted T _ _).sum_le (fun d _ => ?_)
  obtain ⟨j, hw, hj⟩ := hg d
  simpa only [obs, ← pow_mul, hj, hw] using
    component_le T (u ^ n) (fun e => g.f (x e)) j

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_PowerBody
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Degree.Lines.act_one _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Cone.Body
open Real

variable {L : PriceModel} {X Y : Type} [Finite X] {f : X → L.K}

/-- Simultaneous movement of the site and score. -/
theorem slide_power_scl {s₀ s₁ sm t : ℝ} {a₀ a₁ am : Plane}
    (hs : sm = (1-t)*s₀ + t*s₁)
    (ha : am = (1-t) • a₀ + t • a₁)
    (h₀ : ∀ x, L.av (f x) ≤ exp s₀)
    (h₁ : ∀ x, L.av (f x) ≤ exp s₁)
    (hm : ∀ x, L.av (f x) ≤ exp sm) :
    Slide t ((Leg.power L (L.scl s₀ • f)).atSite a₀)
      ((Leg.power L (L.scl s₁ • f)).atSite a₁)
      ((Leg.power L (L.scl sm • f)).atSite am) := by
  have int {s : ℝ} (h : ∀ x, L.av (f x) ≤ exp s) (x) : L.av (L.scl s * f x) ≤ 1 := by
    rw [map_mul, L.av_scl, exp_neg]
    exact (inv_mul_le_one₀ (exp_pos _)).mpr (h x)
  subst am
  let c (s : ℝ) (i : Fin (Nat.card X)) := L.scl s ^ i.val
  have ne (s) (i) : c s i ≠ 0 := pow_ne_zero _ (L.scl_ne_zero s)
  refine Slide.leg (fun i : Fin (Nat.card X) => f ^ i.val) (c s₀) (c s₁) (c sm) _ _
    (ne _) (ne _) (ne _) (Leg.gen_power_smul_card (int h₀))
    (Leg.gen_power_smul_card (int h₁)) (Leg.gen_power_smul_card (int hm)) ?_
  intro i
  simp only [c, map_pow, L.av_scl, log_pow, log_exp, hs]
  ring

/-- Sending powers, frame form. -/
theorem wire_power [Costs] {v : X → Y} {s : ℝ}
    (hv : ∀ x y, v x = v y → f x = f y)
    (hs : 0 < s) (hf : ∀ x, L.av (f x) ≤ exp (-s)) (a p : Plane) :
    (tap L a v + (Leg.power L f).atSite p).FrameLE (tap L a v)
      (boseCost (dist a p) s) := by
  by_cases h : a = p
  · subst p
    rw [dist_self, boseCost_zero_left]
    apply frameLE_of_le
    rw [← Leg.tap_atSite, ← Leg.atSite_add]
    exact Leg.atSite_mono ((Leg.closed_tap v).add_le le_rfl (Leg.power_le_tap hv)) _
  have g := Leg.gen_power_card (fun x => (hf x).trans (exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)))
  refine (Costs.wire g v ?_ (fun i => i.val * s) ?_ h).mono ?_
  · intro x y e i
    simp only [Pi.pow_apply, hv x y e]
  · intro i x
    rw [Pi.pow_apply, map_pow, ← mul_neg, exp_nat_mul]
    exact pow_le_pow_left₀ (L.av.nonneg _) (hf x) _
  · simpa only [← Fin.sum_univ_eq_sum_range] using geom_le_boseCost
      (d := dist a p) dist_nonneg hs (Nat.card X)

section
omit [Finite X]

/-- Simultaneous summation under common context, each estimate assuming that context. -/
theorem frameLE_context_sum {I : Type*} (S : Finset I) (b : Body L X)
    {f g : I → Body L X} {e : I → ℝ}
    (h : ∀ i ∈ S, (b + f i).FrameLE (b + g i) (e i)) :
    (b + ∑ i ∈ S, f i).FrameLE (b + ∑ i ∈ S, g i) (∑ i ∈ S, e i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro _ _ _ _ _ _
    simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ← add_assoc,
      ← add_assoc b]
    refine ((h a (Finset.mem_insert_self ..)).add_right _).trans ?_
    rw [add_comm b (g a), add_assoc, add_assoc]
    exact (ih fun i hi => h i (Finset.mem_insert_of_mem hi)).add_left _

/-- Summing simultaneous additions under a common context. -/
theorem frameLE_pay_sum {I : Type*} (S : Finset I) (b : Body L X)
    {f : I → Body L X} {e : I → ℝ}
    (h : ∀ i ∈ S, (b + f i).FrameLE b (e i)) :
    (b + ∑ i ∈ S, f i).FrameLE b (∑ i ∈ S, e i) := by
  simpa using frameLE_context_sum S b (f := f) (e := e) (g := fun _ => 0)
    (fun i hi => (add_zero b).symm ▸ h i hi)
variable [Costs] {a b c d : Body L X} {e : ℝ}

theorem FrameLE.sandwich (h : b.FrameLE c e) (hab : a ≤ b) (hcd : c ≤ d) :
    a.FrameLE d e := by
  simpa using ((frameLE_of_le hab).trans h).trans (frameLE_of_le hcd)

end

end OAI.NumberTheory.Beal.Cone.Body
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ProbeCalculus_Identities
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Filter
attribute [local instance] Cone.costs

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y : ι → Type} {I : Sector} {x : W.Val X}

namespace Read

variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
    {A : ∀ i, Env (X i)} {R S Rm : Read L A}
    {b c bm : ∀ i, Body (L.lab i) (X i)} {t : ℝ}

theorem realizes_add_tap_zero_iff (f : ∀ i, X i → Y i) :
    R.Realizes (fun i => Body.tap (L.lab i) 0 (f i) + b i) ↔ R.Realizes b :=
  Internal.Read.realizes_add_tap_zero_iff f

theorem interp_of_slide
    (h : R.Realizes b) (k : S.Realizes c) (hm : Rm.Realizes bm)
    (he : ∀ᶠ i in u, Body.Slide t (b i) (c i) (bm i)) :
    Interp t R S Rm :=
  Internal.Read.interp_of_slide h k hm he

end Read
end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Shears
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Degree.Lines.act_one _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable {L : LocalModel B p} {i : ι B} {u : B} {s : ℝ}
variable {a c : Plane} {S : Shape} {I : Sector}

theorem int_scl (L : LocalModel B p) (hs : 0 ≤ s) : L.av (L.lab.scl s) ≤ 1 :=
  L.lab.scl_mem_int.mpr hs

theorem av_scl (L : LocalModel B p) (s : ℝ) : L.av (L.lab.scl s) = Real.exp (-s) :=
  L.lab.av_scl s

section

open Real Filter Topology
variable {E F : Type} [Finite E]

private theorem tends_fee (L : LocalModel B p) (S : Shape) (a c : Plane) :
    Tendsto (fee_p0 L S a c) (U B) (𝓝 0) := by
  have h : Tendsto L.threshold (U B) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨L.tendsto_threshold, .of_forall L.threshold_pos⟩
  unfold fee_p0
  simpa only [mul_zero, Function.comp_apply] using ((boseCost_tendsto_atTop (dist a c)).comp
    (tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp h))).const_mul (Nat.card S.D : ℝ)

private theorem cheap_of_zero [Costs] (hu : L.av u ≤ 1)
    {x : E → S.X (L.S i)} (h : ∀ e, S.map (L.π i) (x e) = 0)
    {v : E → F} (hx : ∀ e e', v e = v e' → x e = x e') (a c : Plane) :
    (Body.tap L.lab a v + (weighted S u x).atSite c).FrameLE
      (Body.tap L.lab a v) (fee_p0 L S a c i) := by
  let := Fintype.ofFinite S.D
  have hs : 0 < -log (L.threshold i) :=
    neg_pos.mpr (log_neg (L.threshold_pos i) (L.threshold_lt i))
  rw [weighted_eq, atSite_sum, fee_p0, Nat.card_eq_fintype_card,
    ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Body.frameLE_pay_sum _ _ (fun d _ =>
    Body.wire_power (fun e e' he => by rw [hx e e' he]) hs (fun e => ?_) _ _)
  rw [neg_neg, exp_log (L.threshold_pos i)]
  have hd : L.av (S.coord (x e) d).val ≤ L.threshold i :=
    (L.π_eq_zero _).mp (by rw [← S.coord_map, h e, S.coord_zero])
  change L.av (obs S u (x e) d) ≤ _
  rw [obs, map_mul]
  exact (mul_le_of_le_one_left (L.av.nonneg _) (L.int.pow_mem hu _)).trans hd

private theorem change_lift [Costs] (hu : L.av u ≤ 1)
    {x y : E → S.X (L.S i)} (h : ∀ e, S.map (L.π i) (x e) = S.map (L.π i) (y e))
    {v : E → F} (hx : ∀ e e', v e = v e' → x e = x e')
    (hy : ∀ e e', v e = v e' → y e = y e') (a c : Plane) :
    (Body.tap L.lab a v + (weighted S u x).atSite c).FrameLE
      (Body.tap L.lab a v + (weighted S u y).atSite c) (fee_p0 L S a c i) := by
  have h' : ∀ e, S.map (L.π i) (x e - y e) = 0 :=
    fun e => by rw [map_sub, h e, sub_self]
  have hp := cheap_of_zero hu h' (v := v)
    (fun e e' he => by rw [hx e e' he, hy e e' he]) a c
  refine (hp.add_right _).sandwich ?_ le_rfl
  rw [add_assoc, ← Leg.atSite_add]
  refine add_le_add le_rfl (Leg.atSite_mono ?_ _)
  simpa only [sub_add_cancel] using weighted_add_le S hu (fun e => x e - y e) y

theorem comap_queryBody (hs : 0 ≤ s) (f : E → S.X (L.R i)) :
    (L.queryBody S a c s i).comap f =
      Body.tap L.lab a f + (weighted S (L.lab.scl s) (select S ∘ f)).atSite c := by
  rw [queryBody, queryLeg_eq, Body.comap_add, Body.comap_tap, Leg.comap_atSite,
    comap_weighted S (int_scl L hs), Function.id_comp]

theorem queryBody_le_taps :
    L.queryBody S a c s i ≤ Body.tap L.lab a id + Body.tap L.lab c id := by
  rw [queryBody, queryLeg_eq, ← Leg.tap_atSite c]
  exact add_le_add le_rfl (Leg.atSite_mono (le_tap ..) _)

private theorem good [Costs] (hs : 0 ≤ s) {ε : ℝ} (he : fee_p0 L S a c i ≤ ε) :
    _root_.OAI.NumberTheory.Beal.ProbeCalculus.Good (L.queryBody S a c s i) ε where
  sep := (Body.sep_tap a).add_right _
  taps := by
    classical
    refine ⟨{a} ∪ {c}, ?_⟩
    rw [Body.taps_union, Body.taps_singleton, Body.taps_singleton]
    exact queryBody_le_taps
  neg := by
    rw [comap_queryBody hs, queryBody, queryLeg_eq]
    have h : ∀ e : S.X (L.R i),
        S.map (L.π i) (select S (-e)) = S.map (L.π i) (-(select S e)) := by simp
    refine ((change_lift (int_scl L hs) h (v := id)
      (by simp) (by simp) a c).mono he).sandwich ?_ ?_
    · exact add_le_add (Body.tap_mono _ _ (by simp)) le_rfl
    · exact add_le_add le_rfl (Leg.atSite_mono (weighted_neg_le S (int_scl L hs) _) _)
  shear := by
    rw [comap_queryBody hs, comap_queryBody hs, comap_queryBody hs]
    have h : ∀ e : S.X (L.R i) × S.X (L.R i),
        S.map (L.π i) (select S (e.1 + e.2)) =
          S.map (L.π i) (select S e.1 + select S e.2) := by simp
    let old : Leg L.lab (S.X (L.R i) × S.X (L.R i)) :=
      weighted S (L.lab.scl s) (select S ∘ Prod.fst)
    refine (((change_lift (int_scl L hs) h (v := id)
      (fun x y (e : x = y) => by rw [e]) (fun x y (e : x = y) => by rw [e]) a c).mono he).add_left
        (old.atSite c)).sandwich ?_ ?_
    · rw [add_add_add_comm, ← Body.tap_pair, add_left_comm (old.atSite c)]
      exact add_le_add (Body.tap_mono _ _ (fun x y (h : x = y) => by rw [h])) le_rfl
    · rw [add_add_add_comm (Body.tap L.lab a Prod.fst), ← Body.tap_pair,
        add_left_comm (old.atSite c), ← Leg.atSite_add, ← Leg.atSite_add]
      refine add_le_add le_rfl (Leg.atSite_mono ?_ _)
      exact ((closed_weighted ..).add (closed_weighted ..)).add_le
        (Leg.le_add_left ..) (weighted_add_le S (int_scl L hs) _ _)

end

variable [Costs]

theorem valid_query (hs : 0 ≤ s) : Valid L.series (L.queryBody S a c s) := by
  intro ε he
  filter_upwards [(tends_fee L S a c).eventually (gt_mem_nhds he)] with i hi using good hs hi.le

theorem shift_query (hs : 0 ≤ s) (d : Plane) :
    (L.query I S a c s).shift d = L.query I S (a+d) (c+d) s := by
  rw [query_def, Probe.shift, Probe.shiftSeq_ofBody _ (valid_query hs), query_def]
  congr 1
  funext i
  rw [queryBody, queryBody, Body.add_shift, Body.shift_tap, Leg.shift_atSite]

theorem res_query {J : Sector} (hs : 0 ≤ s) (h : J ≤ I) :
    (L.query I S a c s).res J = L.query J S a c s := by
  rw [query_def, query_def]
  exact Probe.res_ofBody (valid_query hs) h

variable {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {A : ∀ i, Env (X i)} {f : ∀ i, X i → S.X (L.R i)}

theorem realizes_query_body (hs : 0 ≤ s)
    (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    ((L.query I S a c s).read f : Read L.series A).Realizes
      (fun i => (L.queryBody S a c s i).comap (f i)) := by
  rw [query_def]
  exact Probe.realizes_read_ofBody (valid_query hs) hf

variable {x : ∀ i, X i → S.X (L.S i)}

theorem realizes_tap_query (hs : 0 ≤ s) (hu : L.av u = Real.exp (-s))
    (hf : ∀ᶠ i in U B, (A i).Typed I (f i))
    (hx : ∀ᶠ i in U B, ∀ z, S.map (L.π i) (x i z) = f i z)
    {Y : ι B → Type} {v : ∀ i, X i → Y i}
    (hv : ∀ᶠ i in U B, ∀ z w, v i z = v i w → x i z = x i w) :
    (Read.tap a v ⊔ (L.query I S a c s).read f : Read L.series A).Realizes
      (fun i => Body.tap L.lab a (v i) + (weighted S u (x i)).atSite c) := by
  refine ((Read.realizes_tap ..).sup (realizes_query_body hs hf)).of_frame ?_
  intro ε he
  filter_upwards [hx, hv, (tends_fee L S a c).eventually (gt_mem_nhds he)]
    with i hi hvi hfee
  have hvf (z w) (h : v i z = v i w) : f i z = f i w := by
    rw [← hi, ← hi, hvi _ _ h]
  have ha : Body.tap L.lab a (v i) + Body.tap L.lab a (f i) = Body.tap L.lab a (v i) :=
    le_antisymm ((add_le_add le_rfl (Body.tap_mono _ _ hvf)).trans_eq (Body.tap_add_self ..))
      (le_add_of_nonneg_right (Body.nonneg _))
  have eq := weighted_congr S (int_scl L hs) ((av_scl L s).trans hu.symm) (x i)
  rw [comap_queryBody hs, ← add_assoc, ha, ← eq]
  have hs' (z w) (h : v i z = v i w) :
      (select S ∘ f i) z = (select S ∘ f i) w := congrArg (select S) (hvf _ _ h)
  have heq (z) : S.map (L.π i) ((select S ∘ f i) z) = S.map (L.π i) (x i z) :=
    (π_select ..).trans (hi _).symm
  exact ⟨(change_lift (int_scl L hs) heq hs' hvi a c).mono hfee.le,
    (change_lift (int_scl L hs) (fun z => (heq z).symm) hvi hs' a c).mono hfee.le⟩

/-- Realize a reading (floor 0) using weights on any stage lifts. -/
theorem realizes_weighted (hs : 0 ≤ s) (hu : L.av u = Real.exp (-s))
    (hf : ∀ᶠ i in U B, (A i).Typed I (f i))
    (hx : ∀ᶠ i in U B, ∀ z, S.map (L.π i) (x i z) = f i z) :
    ((L.query I S 0 c s).read f : Read L.series A).Realizes
      (fun i => (weighted S u (x i)).atSite c) := by
  rw [← Read.realizes_add_tap_zero_iff x, ← bot_sup_eq ((L.query I S 0 c s).read f),
    ← Read.tap_zero x]
  exact realizes_tap_query hs hu hf hx (.of_forall fun _ _ _ => id)

omit [Costs] in
theorem approxStage_val {y : B} (hy : y ∈ L.S i) :
    (approxStage L i y).val = y := by
  unfold approxStage
  rw [dite_eq_left hy]

omit [Costs] in
theorem π_approxStage {y : B} (hy : y ∈ L.S i) :
    L.π i (approxStage L i y) = L.red i y := by
  rw [← red_coe, approxStage_val hy]

theorem realizes_tap_sup_read_ask {x : ∀ i, X i → B}
    (hx : ∀ᶠ i in U B, (A i).Typed I (x i) ∧ ∀ z, x i z ∈ L.S i)
    (hu : L.av u = Real.exp (-s)) (hs : 0 ≤ s) :
    (Read.tap a x ⊔ (L.ask I a c s).read (fun i z => L.red i (x i z)) :
      Read L.series A).Realizes
        (fun i => Body.tap L.lab a (x i) + (Leg.power L.lab (fun z => u * x i z)).atSite c) := by
  refine (realizes_tap_query (S := Shape.id) hs hu ?_
    (x := fun i z => approxStage L i (x i z)) ?_ ?_).congr ?_
  · exact hx.mono fun i hi => hi.1.post (L.red i)
  · exact hx.mono fun _ hi z => π_approxStage (hi.2 z)
  · exact .of_forall fun _ _ _ => congrArg _
  · filter_upwards [hx] with i hi
    rw [weighted_id]
    simp_rw [approxStage_val (hi.2 _)]

theorem realizes_read_ask {x : ∀ i, X i → B}
    (hx : ∀ᶠ i in U B, (A i).Typed I (x i) ∧ ∀ z, x i z ∈ L.S i)
    (hu : L.av u = Real.exp (-s)) (hs : 0 ≤ s) :
    ((L.ask I 0 c s).read (fun i z => L.red i (x i z)) : Read L.series A).Realizes
      (fun i => (Leg.power L.lab (fun z => u * x i z)).atSite c) := by
  rw [← Read.realizes_add_tap_zero_iff x, ← bot_sup_eq ((L.ask I 0 c s).read _),
    ← Read.tap_zero x]
  exact realizes_tap_sup_read_ask hx hu hs

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Floor
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Cone.PriceAt.scale_int _root_.OAI.NumberTheory.Beal.Degree.Lines.act_one _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

/-! ## Testing at a fresh letter -/

section

variable {ι : Type} {U : Ultrafilter ι} {L : Series U} {I : Sector}
variable {X Y : ι → Type}

theorem etype {f : ∀ i, X i → Y i} :
    ∀ᶠ i in U, (Env.atom I (X i)).Typed I (f i) :=
  .of_forall fun _ => Env.typed_atom

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable {P Q : Probe L I X}

theorem cost_test (hp : Probe.tap 0 ≤ P) : (test P).cost = P.len := by
  rw [test, Probe.cost_read_id, Probe.defect_tap_right hp, Probe.cap_zero]

theorem le_of_test (hq : Probe.tap 0 ≤ Q) (h : test P ≤ test Q) : P ≤ Q := by
  refine Probe.le_iff.mpr fun W x hx => ?_
  have ha := World.assigns_atom.mpr (World.has_tap.mp (hx.mono hq))
  have hs : W.Sees (test Q) x := (World.sees_read etype).mpr ⟨ha, hx⟩
  exact ((World.sees_read etype).mp (hs.mono h)).2

theorem eq_of_test (hp : Probe.tap 0 ≤ P) (hq : Probe.tap 0 ≤ Q)
    (h : test P = test Q) : P = Q :=
  le_antisymm (le_of_test hq h.le) (le_of_test hp h.ge)

theorem test_sup (P Q : Probe L I X) : test (P ⊔ Q) = test P ⊔ test Q :=
  Probe.read_sup etype P Q

theorem test_tap (a : Plane) :
    test (Probe.tap a : Probe L I X) = Read.tap a (fun _ => id) :=
  Probe.read_tap etype a

theorem eq_of_shift {a : Plane} (h : P.shift a = Q.shift a) : P = Q :=
  le_antisymm (Probe.shift_le_shift_iff.mp h.le) (Probe.shift_le_shift_iff.mp h.ge)

variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {Z : ι → Type} [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)] {A : ∀ i, Env (Z i)}

theorem read_pull (P : Probe L I X) (f : ∀ i, Y i →+ X i)
    {g : ∀ i, Z i → Y i} (hg : ∀ᶠ i in U, (A i).Typed I (g i)) :
    ((P.pull 0 f).read g : Read L A) = P.read (fun i z => f i (g i z)) := by
  refine Read.ext fun W x hx => ?_
  rw [World.sees_read hg, World.has_pull, World.has_tap,
    World.sees_read (f := fun i z => f i (g i z)) (hg.mono fun i hi => hi.post (f i))]
  have ht := hx.typed hg
  have ha := hx.zero.map g
  exact and_congr_right' (and_iff_right ⟨ht, ha⟩)

theorem test_pull (P : Probe L I X) (f : ∀ i, Y i →+ X i) :
    test (P.pull 0 f) = P.read (fun i => f i) :=
  read_pull _ _ etype

theorem eq_of_realizes {R S : Read L A} {b c : ∀ i, Body (L.lab i) (Z i)}
    (hr : R.Realizes b) (hs : S.Realizes c) (h : ∀ᶠ i in U, b i = c i) : R = S :=
  le_antisymm (hr.le hs (h.mono fun _ hi => hi.le)) (hs.le hr (h.mono fun _ hi => hi.ge))

end

/-! ## Query and tap -/

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes} [Costs]
variable {L : LocalModel B p} {s : ℝ} {I : Sector} {S : Shape} {a b c d : Plane}

theorem realizes_test (hs : 0 ≤ s) :
    (test (L.query I S a c s)).Realizes (L.queryBody S a c s) :=
  (realizes_query_body hs etype).congr (.of_forall fun _ => Body.comap_id _)

theorem realizes_test_leg (hs : 0 ≤ s) :
    (test (L.query I S 0 c s)).Realizes (fun i => (L.queryLeg S s i).atSite c) :=
  (Read.realizes_add_tap_zero_iff (fun _ => id)).mp (realizes_test hs)

private theorem tap_zero_le (hs : 0 ≤ s) : Probe.tap 0 ≤ L.query I S 0 c s := by
  -- Length is unchanged on adding the tap: the raw leg realizes.
  have h : (L.query I S 0 c s).len = (test (L.query I S 0 c s)).cost := by
    rw [(realizes_test_leg hs).cost, query_def, Probe.len_ofBody _ (valid_query hs)]
    rfl
  rw [test, Probe.cost_read_id, Probe.defect, Probe.len_tap_zero, sub_zero] at h
  exact sup_eq_left.mp (Probe.eq_of_len le_sup_left h).symm

theorem tap_le_query (hs : 0 ≤ s) :
    Probe.tap a ≤ L.query I S a c s := by
  rw [← Probe.shift_le_shift_iff (a := -a), Probe.shift_tap, shift_query hs, add_neg_cancel]
  exact tap_zero_le hs

theorem query_le_taps (hs : 0 ≤ s) :
    L.query I S a c s ≤ Probe.tap a ⊔ Probe.tap c := by
  rw [← Probe.shift_le_shift_iff (a := -a), shift_query hs, Probe.shift_sup, Probe.shift_tap,
    Probe.shift_tap, add_neg_cancel]
  apply le_of_test le_sup_left
  rw [test_sup, test_tap, test_tap]
  exact (realizes_test hs).le ((Read.realizes_tap ..).sup (Read.realizes_tap ..))
    (.of_forall fun _ => queryBody_le_taps)

theorem query_floor (hs : 0 ≤ s) (h : ∀ r ∈ I, temp r a ≤ temp r b) :
    L.query I S a c s ⊔ Probe.tap b = L.query I S b c s := by
  apply eq_of_shift (a := -a)
  rw [Probe.shift_sup, shift_query hs, Probe.shift_tap, shift_query hs, add_neg_cancel]
  have hb (r) (hr : r ∈ I) : temp r 0 ≤ temp r (b + -a) := by
    simpa [← sub_eq_add_neg] using h r hr
  refine eq_of_test ((tap_zero_le hs).trans le_sup_left)
    ((Probe.tap_mono hb).trans (tap_le_query hs)) ?_
  rw [sup_comm, test_sup, test_tap]
  exact eq_of_realizes ((Read.realizes_tap ..).sup (realizes_test_leg hs))
    (realizes_test hs) (.of_forall fun _ => rfl)

private theorem query_score {s' : ℝ} (hs' : 0 ≤ s') (hs : s' ≤ s) :
    L.query I S a c s ≤ L.query I S a c s' := by
  have ht := hs'.trans hs
  rw [← Probe.shift_le_shift_iff (a := -a), shift_query ht, shift_query hs', add_neg_cancel]
  refine le_of_test (tap_le_query hs') ((realizes_test_leg ht).le (realizes_test_leg hs') ?_)
  refine .of_forall fun _ => Leg.atSite_mono ?_ _
  rw [queryLeg_eq, queryLeg_eq]
  exact weighted_mono _ (int_scl L hs') (by simpa [av_scl]) _

theorem query_mono {s' : ℝ} (hs' : 0 ≤ s') (hs : s' ≤ s)
    (h : ∀ r ∈ I, temp r c ≤ temp r d) :
    L.query I S a c s ≤ L.query I S a d s' := by
  have ht (r) (hr : r ∈ I) : temp r (c-d) ≤ temp r 0 := by
    simpa using h r hr
  have ha (r) (hr : r ∈ I) : temp r (a + (c-d)) ≤ temp r a := by
    simpa using h r hr
  have hh := (L.query I S a d s').shift_mono ht
  rw [Probe.shift_zero, shift_query hs', add_sub_cancel] at hh
  refine (query_score hs' hs).trans ?_
  rw [← query_floor hs' ha]
  exact sup_le hh (tap_le_query hs')

theorem cap_shift_query (hs : 0 ≤ s) (d : Plane) :
    (L.query I S (a+d) (c+d) s).cap (a+d) = (L.query I S a c s).cap a := by
  rw [Probe.cap, Probe.cap, ← shift_query hs, ← Probe.shift_tap, Probe.len_shift, Probe.len_shift,
    add_sub_add_right_eq_sub]

theorem has_shift_query {W : World L.series} {x} (hs : 0 ≤ s) :
    W.Has (L.query I S a c s) x ↔ (W.shift (-a)).Has (L.query I S 0 (c + -a) s) x := by
  rw [← World.has_shift (a := -a), shift_query hs, add_neg_cancel]

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Coordinate
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable {L : LocalModel B p} {I : Sector} {S : Shape} {s t : ℝ} {a c : Plane}

open Real

theorem score_mul {u v : B} (hu : L.av u = exp (-s)) (hv : L.av v = exp (-t)) :
    L.av (u * v) = exp (-(s+t)) := by
  rw [map_mul, hu, hv, ← exp_add]
  congr 1
  ring

theorem score_pow {u : B} (hu : L.av u = exp (-s)) (m : ℕ) :
    L.av (u ^ m) = exp (-(m*s)) := by
  rw [map_pow, hu, ← mul_neg, exp_nat_mul]

variable [Costs]

section
variable {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {A : ∀ i, Env (X i)}

theorem realizes_scalar (hs : 0 ≤ s) {u : B} (hu : L.av u = exp (-s))
    {f : ∀ i, X i → L.R i} (hf : ∀ᶠ i in U B, (A i).Typed I (f i))
    {x : ∀ i, X i → L.S i} (hx : ∀ᶠ i in U B, ∀ z, L.π i (x i z) = f i z) :
    ((L.ask I 0 c s).read f : Read L.series A).Realizes (fun i =>
      (Leg.power L.lab (fun z => u * (x i z).val)).atSite c) :=
  (realizes_weighted hs hu hf hx).congr (.of_forall fun _ => by rw [weighted_id])

theorem realizes_select (hs : 0 ≤ s) {u : B} (hu : L.av u = exp (-s))
    {f : ∀ i, X i → S.X (L.R i)} (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    ((L.query I S 0 c s).read f : Read L.series A).Realizes
      (fun i => (weighted S u (fun z => select S (f i z))).atSite c) :=
  realizes_weighted hs hu hf (.of_forall fun _ _ => π_select ..)

theorem read_coord [Fintype S.D] (hs : 0 ≤ s)
    {f : ∀ i, X i → S.X (L.R i)} (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    ((L.query I S 0 c s).read f : Read L.series A) =
      Finset.univ.sup (fun d =>
        (L.ask I 0 c (S.w d * s)).read (fun i z => S.coord (f i z) d)) := by
  refine eq_of_realizes (realizes_select hs (av_scl L s) hf)
    (Read.realizes_finset_sup (fun d _ => realizes_scalar (by positivity)
      (score_pow (av_scl L s) _) ?_
      (x := fun i z => S.coord (select S (f i z)) d) ?_)) ?_
  · exact hf.mono fun _ hi => hi.post (fun x => S.coord x d)
  · exact .of_forall fun _ _ => by rw [← S.coord_map, π_select]
  · exact .of_forall fun _ => by rw [weighted_eq, atSite_sum]; rfl

end

theorem tap_le_ask (hs : 0 ≤ s) : Probe.tap a ≤ L.ask I a c s :=
  tap_le_query (S := Shape.id) hs

private theorem has_coord_zero {W : World L.series} {x} (hs : 0 ≤ s) :
    W.Has (L.query I S 0 c s) x ↔
      ∀ d, W.Has (L.ask I 0 c (S.w d * s)) (fun i z => S.coord (x i z) d) := by
  let := Fintype.ofFinite S.D
  let A (i) := Env.atom I (S.X (L.R i))
  have h (hx : W.Assigns A x) :
      W.Has (L.query I S 0 c s) x ↔
        ∀ d, W.Has (L.ask I 0 c (S.w d * s)) (fun i z => S.coord (x i z) d) := by
    have e : W.Has (L.query I S 0 c s) x ↔ W.Sees (test (L.query I S 0 c s)) x := by
      rw [test, World.sees_read etype, and_iff_right hx]
      rfl
    rw [e, test, read_coord hs etype, World.sees_finset_sup_q852, and_iff_right hx]
    refine forall_congr' fun d => ?_
    rw [imp_iff_right (Finset.mem_univ _), World.sees_read etype, and_iff_right hx]
    rfl
  constructor
  · intro hx
    have ha := World.has_tap.mp (hx.mono (tap_le_query hs))
    exact (h (World.assigns_atom.mpr ha)).mp hx
  · intro hx
    have ha (d) := World.has_tap.mp ((hx d).mono (tap_le_ask (by positivity)))
    refine (h (World.assigns_atom.mpr ?_)).mpr hx
    have ht : W.Typed I (fun i z => S.coord (x i z)) :=
      World.typed_pi.mpr fun d => (ha d).1
    have hu : W.At 0 (fun i z => S.coord (x i z)) :=
      World.at_pi.mpr fun d => (ha d).2
    constructor
    · simpa using ht.map (fun _ => S.coord.symm)
    · simpa using hu.map (fun _ => S.coord.symm)

theorem has_query_coord {W : World L.series} {x} (hs : 0 ≤ s) :
    W.Has (L.query I S a c s) x ↔
      ∀ d, W.Has (L.ask I a c (S.w d * s)) (fun i z => S.coord (x i z) d) := by
  rw [has_shift_query hs, has_coord_zero hs]
  exact forall_congr' fun d =>
    (has_shift_query (S := Shape.id) (show 0 ≤ (S.w d : ℝ) * s by positivity)).symm

section

omit [Costs]
variable {ι : Type} {u : Ultrafilter ι} {K : Series u}
variable {X Y : ι → Type}

theorem iso_atom (I : Sector) (e : ∀ i, X i ≃ Y i) :
    ∀ᶠ i in u, (Env.atom I (X i)).IsIso (Env.atom I (Y i)) (e i) :=
  .of_forall fun i J x y => by simp

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

theorem len_eq_of_equiv {P : Probe K I X} {Q : Probe K I Y}
    (hp : Probe.tap 0 ≤ P) (hq : Probe.tap 0 ≤ Q)
    (e : ∀ i, X i ≃ Y i)
    (h : ∀ (W : World K) (x : W.Val X), W.Has P x ↔ W.Has Q (fun i z => e i (x i z))) :
    P.len = Q.len := by
  rw [← cost_test hp, ← cost_test hq, ← Read.cost_comap (iso_atom I e)]
  congr 1
  rw [test, test, Read.comap_read ((iso_atom I e).mono fun _ hi => hi.local) etype]
  refine Read.ext fun W x _ => ?_
  rw [World.sees_read etype, World.sees_read etype]
  exact and_congr_right' (h W x)

end

private theorem len_coord (S : Shape) [Fintype S.D] (hs : 0 ≤ s) :
    (L.query I S 0 c s).len = ∑ d, (L.ask I 0 c (S.w d * s)).len := by
  rw [← Probe.len_pi]
  refine len_eq_of_equiv (tap_le_query hs) ?_ (fun _ => S.coord) ?_
  · refine Probe.le_iff.mpr fun W y hy => World.has_tap.mpr ⟨hy.typed, World.at_pi.mpr ?_⟩
    intro d
    exact (World.has_tap.mp ((World.has_pi.mp hy d).mono (tap_le_ask (by positivity)))).2
  · intro W x
    rw [has_coord_zero hs, World.has_pi]

theorem cap_eq_len_query (hs : 0 ≤ s) :
    (L.query I S a c s).cap a = (L.query I S 0 (c-a) s).len := by
  rw [← cap_shift_query hs (-a), add_neg_cancel, Probe.cap_zero, sub_eq_add_neg]

theorem cap_eq_len_ask (hs : 0 ≤ s) :
    (L.ask I a c s).cap a = (L.ask I 0 (c-a) s).len :=
  cap_eq_len_query (S := Shape.id) hs

theorem cap_query (S : Shape) [Fintype S.D] (hs : 0 ≤ s) :
    (L.query I S a c s).cap a = ∑ d, (L.ask I a c (S.w d * s)).cap a := by
  rw [cap_eq_len_query hs, len_coord S hs]
  exact Finset.sum_congr rfl fun _ _ => (cap_eq_len_ask (by positivity)).symm

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Laws
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Cone.PriceAt.scale_int _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable [Costs] {L : LocalModel B p} {I : Sector} {S T V : Shape} {a c d : Plane}
variable {s s' t : ℝ}

section Pull

theorem pull_query_scale {k : ℝ} {u : B} (hs : 0 ≤ s)
    (hu : u ∈ L.O) (hk : L.av u = Real.exp (-k)) :
    (L.query I S a c s).pull a (fun i => S.scale (L.red i u)) = L.query I S a c (s+k) := by
  have hk0 : 0 ≤ k := by simpa [hk] using L.av_le_one hu
  have ht := add_nonneg hs hk0
  apply eq_of_shift (a := -a)
  rw [Probe.shift_pull, shift_query hs, shift_query ht, add_neg_cancel]
  refine eq_of_test (Probe.tap_le_pull _ _ _) (tap_le_query ht) ?_
  rw [test_pull]
  refine eq_of_realizes
    (realizes_weighted hs (av_scl L s) etype
      (x := fun i x => S.scale (approxStage L i u) (select S x)) ?_)
    (realizes_select ht (score_mul (av_scl L s) hk) etype) ?_
  · filter_upwards [L.eventually_mem_S hu] with i hi x
    rw [S.map_scale, π_select, π_approxStage hi]
  · filter_upwards [L.eventually_mem_S hu] with i hi
    rw [weighted_scale, approxStage_val hi]
    rfl

variable {m n : ℕ}

private theorem realizes_unary (g : Shape.Unary m n S T) (hs : 0 ≤ s) :
    (test ((L.query I T 0 c (n*s)).pull 0 (fun _ => g.f))).Realizes
      (fun _ => (weighted T (L.lab.scl s ^ n) (fun x => g.f (select S x))).atSite c) := by
  rw [test_pull]
  refine realizes_weighted (by positivity) (score_pow (av_scl L s) n) etype ?_
  exact .of_forall fun i x => by rw [g.map_f, π_select]

theorem pull_query_unary_le (g : Shape.Unary m n S T) (hs : 0 ≤ s) :
    (L.query I T a c (n*s)).pull a (fun _ => g.f) ≤ L.query I S a c (m*s) := by
  have hm : 0 ≤ (m : ℝ)*s := by positivity
  have hn : 0 ≤ (n : ℝ)*s := by positivity
  rw [← Probe.shift_le_shift_iff (a := -a), Probe.shift_pull, shift_query hn,
    shift_query hm, add_neg_cancel]
  refine le_of_test (tap_le_query hm) ((realizes_unary g hs).le
    (realizes_select hm (score_pow (av_scl L s) m) etype) ?_)
  exact .of_forall fun _ => Leg.atSite_mono (weighted_unary_le g (int_scl L hs) _) _

theorem pull_query_unary {g : Shape.Unary m n S T} (hg : g.Reflects) (hs : 0 ≤ s) :
    (L.query I T a c (n*s)).pull a (fun _ => g.f) = L.query I S a c (m*s) := by
  refine le_antisymm (pull_query_unary_le g hs) ?_
  have hm : 0 ≤ (m : ℝ)*s := by positivity
  have hn : 0 ≤ (n : ℝ)*s := by positivity
  rw [← Probe.shift_le_shift_iff (a := -a), Probe.shift_pull, shift_query hn,
    shift_query hm, add_neg_cancel]
  refine le_of_test (Probe.tap_le_pull _ _ _) ((realizes_select hm
    (score_pow (av_scl L s) m) etype).le (realizes_unary g hs) ?_)
  exact .of_forall fun _ => Leg.atSite_mono (le_weighted_unary hg _ _) _

end Pull

private theorem read_bilin (g : Shape.Bilin S T V) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ((L.query I V 0 c (s+t)).read (fun _ z => g.f z.1 z.2) :
      Test L.series I (fun i => S.X (L.R i) × T.X (L.R i))) ≤
        (L.query I S 0 c s).read (fun _ => Prod.fst) ⊔
        (L.query I T 0 c t).read (fun _ => Prod.snd) := by
  refine (realizes_weighted (add_nonneg hs ht) (score_mul (av_scl L s) (av_scl L t)) etype
    (x := fun _ z => g.f (select S z.1) (select T z.2)) ?_).le
      ((realizes_select hs (av_scl L s) etype).sup (realizes_select ht (av_scl L t) etype)) ?_
  · exact .of_forall fun i z => by rw [g.map_f, π_select, π_select]
  · refine .of_forall fun i => ?_
    rw [← Leg.atSite_add]
    exact Leg.atSite_mono (weighted_bilin_le g (int_scl L hs) (int_scl L ht) _ _) _

theorem has_query_bilin {W : World L.series} {x y}
    (g : Shape.Bilin S T V) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hx : W.Has (L.query I S a c s) x)
    (hy : W.Has (L.query I T a c t) y) :
    W.Has (L.query I V a c (s+t)) (fun i z => g.f (x i z) (y i z)) := by
  rw [has_shift_query hs] at hx
  rw [has_shift_query ht] at hy
  rw [has_shift_query (add_nonneg hs ht)]
  have ha := World.assigns_atom.mpr ⟨hx.typed.pair hy.typed,
    (World.has_tap.mp (hx.mono (tap_le_query hs))).2.pair
    (World.has_tap.mp (hy.mono (tap_le_query ht))).2⟩
  have h := Read.le_iff.mp (read_bilin (I := I) (c := c + -a) g hs ht)
    (W.shift (-a)) (fun i z => (x i z, y i z))
  rw [World.sees_sup, World.sees_read etype, World.sees_read etype, World.sees_read etype] at h
  exact (h ⟨⟨ha, hx⟩, ha, hy⟩).2

variable {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable {A : ∀ i, Env (X i)} {f : ∀ i, X i → L.R i}

omit [Costs] in
theorem select_id {i : ι B} (x : L.R i) :
    (select Shape.id x).val = L.lift i x := coord_select Shape.id x ()

theorem realizes_ask_lift (hs : 0 ≤ s) (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    ((L.ask I 0 c s).read f : Read L.series A).Realizes
      (fun i => (Leg.power L.lab (fun z => L.lab.scl s * L.lift i (f i z))).atSite c) :=
  (realizes_select (S := Shape.id) hs (av_scl L s) hf).congr
    (.of_forall fun _ => by rw [weighted_id]; simp_rw [select_id])

omit [Costs] in
theorem mix_nonneg (hs : 0 ≤ s) (hs' : 0 ≤ s') (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (1-t)*s + t*s' :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hs) (mul_nonneg ht.1 hs')

theorem interp_ask (hs : 0 ≤ s) (hs' : 0 ≤ s') (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hf : ∀ᶠ i in U B, (A i).Typed I (f i)) :
    Read.Interp t ((L.ask I 0 c s).read f : Read L.series A) ((L.ask I 0 d s').read f)
      ((L.ask I 0 ((1-t) • c + t • d) ((1-t)*s + t*s')).read f) := by
  have hm := mix_nonneg hs hs' ht
  refine Read.interp_of_slide (realizes_ask_lift hs hf) (realizes_ask_lift hs' hf)
    (realizes_ask_lift hm hf) (.of_forall fun i => ?_)
  have hb {r} (hr : 0 ≤ r) (z) : L.lab.av (L.lift i (f i z)) ≤ Real.exp r :=
    (L.lift_av _).trans (Real.one_le_exp_iff.mpr hr)
  exact Body.slide_power_scl (L := L.lab) (f := fun z => L.lift i (f i z))
    rfl rfl (hb hs) (hb hs') (hb hm)

private theorem interp_test (hs : 0 ≤ s) (hs' : 0 ≤ s') (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Read.Interp t (test (L.query I S 0 c s)) (test (L.query I S 0 d s'))
      (test (L.query I S 0 ((1-t) • c + t • d) ((1-t)*s + t*s'))) := by
  let := Fintype.ofFinite S.D
  unfold test
  rw [read_coord hs etype, read_coord hs' etype, read_coord (mix_nonneg hs hs' ht) etype]
  refine Read.interp_finset_sup (fun j _ => ?_)
  have eq (w : ℝ) : w*((1-t)*s + t*s') = (1-t)*(w*s) + t*(w*s') := by ring
  rw [eq]
  exact interp_ask (by positivity) (by positivity) ht etype

theorem query_interp (hs : 0 ≤ s) (hs' : 0 ≤ s') (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    L.query I S a ((1-t) • c + t • d) ((1-t)*s + t*s') ≤
      L.query I S a c s ⊔ L.query I S a d s' := by
  have eq : (1-t) • c + t • d + -a = (1-t) • (c + -a) + t • (d + -a) := by
    rw [smul_add, smul_add t d, add_add_add_comm _ ((1-t) • -a), ← add_smul,
      sub_add_cancel, one_smul]
  rw [← Probe.shift_le_shift_iff (a := -a), shift_query (mix_nonneg hs hs' ht),
    Probe.shift_sup, shift_query hs, shift_query hs', add_neg_cancel, eq]
  refine le_of_test ((tap_le_query hs).trans le_sup_left) ?_
  rw [test_sup]
  exact (interp_test hs hs' ht).le_sup ht

theorem ub_tap_read_ask {Y : Type} [Finite Y]
    {f : ∀ i, X i → Y} (hf : ∀ᶠ i in U B, (A i).Typed I (f i))
    {x : ∀ i, Y → L.R i}
    (hx : ∀ᶠ i in U B, Pairwise (fun y z => L.av (L.lift i (x i y) - L.lift i (x i z)) = 1))
    (hs : 0 ≤ s) :
    (Read.tap c f : Read L.series A).UB
      ((L.ask I a c s).read (fun i z => x i (f i z)))
      (Asymptotic.const (U B) (((Nat.card Y : ℝ) - 1) * s)) := by
  rw [← Asymptotic.mk_const]
  refine (Read.realizes_tap ..).ub (realizes_query_body (S := Shape.id) hs
    (hf.mono fun i hi => hi.post (x i))) (d := fun _ => ((Nat.card Y : ℝ) - 1) * s) ?_
  filter_upwards [hx] with i hi
  rw [comap_queryBody hs, weighted_id]
  simp_rw [Function.comp_apply, select_id]
  exact (BoseSlice.rescue_label (L := L.lab) c (f i) hs (L.lab.av_scl s)
    (x := fun y => L.lift i (x i y)) (fun _ => L.lift_av _) hi).sandwich le_rfl
      (le_add_of_nonneg_left (Body.nonneg _))

theorem queryLaws (L : LocalModel B p) : L.QueryLaws where
  shift_query := shift_query
  res_query := res_query
  tap_le_query := tap_le_query
  query_le_taps := query_le_taps
  query_floor := query_floor
  query_mono := query_mono
  query_interp := query_interp
  pull_query_scale := pull_query_scale
  pull_query_unary_le := pull_query_unary_le
  pull_query_unary := pull_query_unary
  has_query_coord := has_query_coord
  has_query_bilin := has_query_bilin
  cap_query := cap_query
  realizes_read_ask := realizes_read_ask
  realizes_tap_sup_read_ask := realizes_tap_sup_read_ask
  ub_tap_read_ask := ub_tap_read_ask

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_RadialBounds
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Degree.Lines.act_one _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable (L : LocalModel B p)
variable {X : ι B → Type} [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]

variable [Costs] {h s : ℝ}

section

variable (I : Sector)

theorem radial_of_nonpos (hh : h ≤ 0) (hs : 0 ≤ s) :
    radial L I h s = Probe.tap 0 := by
  refine le_antisymm ?_ (tap_le_ask hs)
  have hle := query_le_taps (L := L) (I := I) (S := Shape.id) (a := 0) (c := up h) hs
  exact hle.trans (sup_le le_rfl (Probe.tap_mono (by simp [hh])))

theorem request_of_nonpos (f : ∀ i, X i → L.R i) (hh : h ≤ 0) (hs : 0 ≤ s) :
    request L I f h s = ⊥ := by
  rw [request, radial_of_nonpos _ _ hh hs, Probe.read_tap etype, Read.tap_zero]

theorem len_le (h : ℝ) (hs : 0 < s) :
    (radial L I h s).len ≤ Asymptotic.const (U B) (boseCost h s) := by
  rcases le_total h 0 with hh|hh
  · rw [radial_of_nonpos _ _ hh hs.le, Probe.len_tap_zero, boseCost_of_nonpos hh, map_zero]
  rw [← cost_test (tap_le_ask hs.le)]
  have hub : (test (radial L I h s)).UB (Read.tap 0 (fun _ => id))
      (Asymptotic.const (U B) (boseCost h s)) := by
    rw [← Asymptotic.mk_const]
    refine ((realizes_ask_lift hs.le etype).add_tap_zero (fun _ => id)).ub
      (Read.realizes_tap ..) (.of_forall fun i => ?_)
    have hd : dist (0 : Plane) (up h) = h := by simp [up, abs_of_nonneg hh]
    rw [← congrArg (fun d => boseCost d s) hd]
    refine Body.wire_power (L := L.lab) (by simp) hs (fun z => ?_) 0 (up h)
    rw [map_mul, PriceModel.av_scl]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (L.lift_av z)
  simpa using hub.cost

theorem len_radial (h : ℝ) (hs : 0 < s) :
    (radial L I h s).len = Asymptotic.const (U B) (L.pot I h s) := by
  rw [pot, Probe.cap_zero]
  refine (Asymptotic.const_st_of_nonneg ?_ (len_le L I h hs)).symm
  rw [← Probe.cap_zero]
  exact Probe.cap_nonneg (tap_le_ask hs.le)

theorem pot_le (h : ℝ) (hs : 0 < s) : L.pot I h s ≤ boseCost h s := by
  have ht := len_le L I h hs
  rwa [len_radial _ _ h hs, Asymptotic.const_le] at ht

theorem cap_ask_eq (a : Plane) (h : ℝ) (hs : 0 < s) :
    (L.ask I a (a + up h) s).cap a = Asymptotic.const (U B) (L.pot I h s) := by
  rw [cap_eq_len_ask hs.le, add_sub_cancel_left]
  exact len_radial _ _ _ hs

variable (f : ∀ i, X i → L.R i)

theorem request_ub (h : ℝ) (hs : 0 < s) :
    (request L I f h s).UB ⊥ (Asymptotic.const (U B) (L.pot I h s)) := by
  rw [← len_radial _ _ _ hs, ← Probe.cap_zero,
    ← Probe.defect_tap_right (tap_le_ask hs.le)]
  exact Probe.read_ub_bot etype _

theorem cost_request_le (h : ℝ) (hs : 0 < s) :
    (request L I f h s).cost ≤ Asymptotic.const (U B) (L.pot I h s) := by
  simpa using (request_ub L I f h hs).cost

theorem cost_request (h : ℝ) (hs : 0 < s) :
    (request L I f h s).cost = Asymptotic.const (U B) (testPrice L I f h s) :=
  (Asymptotic.const_st_of_nonneg (Read.cost_nonneg _) (cost_request_le L I f h hs)).symm

theorem testPrice_le (h : ℝ) (hs : 0 < s) : testPrice L I f h s ≤ L.pot I h s := by
  have ht := cost_request_le L I f h hs
  rwa [cost_request _ _ _ h hs, Asymptotic.const_le] at ht

theorem testPrice_nonneg (h : ℝ) (hs : 0 < s) : 0 ≤ testPrice L I f h s := by
  rw [← Asymptotic.const_nonneg (u := U B), ← cost_request _ _ _ _ hs]
  exact Read.cost_nonneg _

theorem testPrice_id (h : ℝ) (hs : 0 ≤ s) :
    testPrice L I (fun _ => id) h s = L.pot I h s :=
  congrArg Asymptotic.st ((cost_test (tap_le_ask hs)).trans (Probe.cap_zero _).symm)

theorem pot_nonneg (h : ℝ) (hs : 0 < s) : 0 ≤ L.pot I h s := by
  rw [← testPrice_id _ _ _ hs.le]
  exact testPrice_nonneg _ _ _ _ hs

theorem pot_of_nonpos (hh : h ≤ 0) (hs : 0 < s) : L.pot I h s = 0 :=
  le_antisymm ((pot_le _ _ _ hs).trans_eq (boseCost_of_nonpos hh _))
    (pot_nonneg _ _ _ hs)

theorem pot_anti (h : ℝ) {t} (hs : 0 < s) (ht : s ≤ t) :
    L.pot I h t ≤ L.pot I h s := by
  rw [← Asymptotic.const_le (u := U B), ← len_radial _ _ _ hs, ← len_radial _ _ _ (hs.trans_le ht)]
  exact Probe.len_mono (query_mono (S := Shape.id) hs.le ht (fun _ _ => le_rfl))

variable {t : ℝ}

/-- Movement along a ray (using score zero at the origin). -/
theorem testPrice_scale_le (h : ℝ) (hs : 0 < s) (ht : 0 < t) (ht1 : t ≤ 1) :
    testPrice L I f (t*h) (t*s) ≤ t * testPrice L I f h s := by
  have hb : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.le, ht1⟩
  have hh : Read.Interp t (request L I f 0 0) (request L I f h s)
      (request L I f (t*h) (t*s)) := by
    simpa [request, radial, up_mul] using interp_ask (L := L) (I := I)
      (c := up 0) (d := up h) (f := f) (le_refl 0) hs.le hb etype
  have ha := hh.cost hb
  rwa [request_of_nonpos _ _ _ le_rfl le_rfl, Read.cost_bot, smul_zero, zero_add,
    cost_request _ _ _ _ (mul_pos ht hs), cost_request _ _ _ _ hs,
    ← Asymptotic.const_mul, Asymptotic.const_le] at ha

theorem pot_scale_le (h : ℝ) (hs : 0 < s) (ht : 0 < t) (ht1 : t ≤ 1) :
    L.pot I (t*h) (t*s) ≤ t * L.pot I h s := by
  rw [← testPrice_id _ _ _ hs.le, ← testPrice_id _ _ _ (mul_pos ht hs).le]
  exact testPrice_scale_le _ _ _ _ hs ht ht1

/-- Convexity in height. -/
theorem pot_convex (h k : ℝ) (hs : 0 < s) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    L.pot I ((1-t)*h+t*k) s ≤ (1-t)*L.pot I h s + t*L.pot I k s := by
  have hh := (interp_ask (L := L) (I := I) (c := up h) (d := up k)
    (f := fun _ => id) hs.le hs.le ht etype).cost ht
  rw [← up_mul, ← up_mul, ← up_add, show (1-t)*s+t*s=s by ring] at hh
  have eq (x : ℝ) : ((L.ask I 0 (up x) s).read (fun _ => id) : Test _ I L.R).cost =
      Asymptotic.const (U B) (L.pot I x s) :=
    (cost_test (tap_le_ask hs.le)).trans (len_radial _ _ _ hs)
  rwa [eq, eq, eq, ← Asymptotic.const_mul, ← Asymptotic.const_mul, ← map_add, Asymptotic.const_le] at hh

end

variable {I J : Sector}

theorem res_radial (h : ℝ) (hs : 0 ≤ s) (hj : J ≤ I) :
    (radial L I h s).res J = radial L J h s :=
  res_query hs hj

theorem angular_pot (h : ℝ) (hs : 0 < s) :
    Angular (fun I => L.pot I h s) := by
  intro I J K hI
  have he := (radial L I h s).len_split hI
  rw [res_radial _ _ hs.le hI.left_le, res_radial _ _ hs.le hI.right_le] at he
  simp_rw [len_radial _ _ _ hs, ← map_add] at he
  exact Asymptotic.const_inj.mp he

theorem partition_pot {a} (hp : I.Partition a) (h : ℝ) (hs : 0 < s) :
    L.pot I h s = ∑ J ∈ a, L.pot J h s := by
  rw [← Asymptotic.const_inj (u := U B), ← len_radial _ _ _ hs, Probe.len_partition _ hp, map_sum]
  exact Finset.sum_congr rfl fun _ hj => by
    rw [res_radial _ _ hs.le (hp.le hj), len_radial _ _ _ hs]

variable {G : ι B → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable (f : ∀ i, G i →+ L.R i)

/-- If the letter labels are additive, the bill itself computes a
capacity (restricted by pullback). -/
theorem len_pull (I : Sector) (h : ℝ) (hs : 0 < s) :
    ((radial L I h s).pull 0 f).len = Asymptotic.const (U B) (testPrice L I (fun i => f i) h s) := by
  rw [← cost_test (Probe.tap_le_pull _ _ _), test_pull]
  exact cost_request _ _ _ _ hs

theorem angular_testPrice (h : ℝ) (hs : 0 < s) :
    Angular (fun I => testPrice L I (fun i => f i) h s) := by
  intro I J K hI
  have he := ((radial L I h s).pull 0 f).len_split hI
  rw [Probe.res_pull _ _ _ hI.left_le, Probe.res_pull _ _ _ hI.right_le,
    res_radial _ _ hs.le hI.left_le, res_radial _ _ hs.le hI.right_le] at he
  simp_rw [len_pull _ _ _ _ hs, ← map_add] at he
  exact Asymptotic.const_inj.mp he

/-- Thus costs on any alphabet contained in the range are bounded. -/
theorem request_ub_of_range {g : ∀ i, X i → L.R i}
    (hg : ∀ᶠ i in U B, ∀ z, g i z ∈ Set.range (f i)) (h : ℝ) (hs : 0 < s) :
    (request L I g h s).UB ⊥ (Asymptotic.const (U B) (testPrice L I (fun i => f i) h s)) := by
  let x (i z) := Classical.epsilon (fun w => f i w = g i z)
  have hx : ∀ᶠ i in U B, g i = (fun z => f i (x i z)) :=
    hg.mono fun i hi => funext fun z => (Classical.epsilon_spec (hi z)).symm
  rw [request, Probe.read_congr etype hx, ← read_pull _ _ etype,
    ← len_pull _ _ _ _ hs, ← Probe.cap_zero, ← Probe.defect_tap_right (Probe.tap_le_pull _ _ _)]
  exact Probe.read_ub_bot etype _

omit [Costs] in
theorem cost_tap {Y : Type} [Finite Y] [Nonempty Y] (hh : 0 ≤ h) :
    (Read.tap (up h) (fun _ => id) : Test L.series I (fun _ => Y)).cost =
      Asymptotic.const (U B) (I.mass*h*Real.log (Nat.card Y)) := by
  rw [Read.cost_tap_atom]
  simp [hh, Asymptotic.mk_const]

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_ResidueLabels
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Schanuel.Cube.boxPointNonempty _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.PriceAt.scale_int _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.LocalModel.BoseImpl.π_select _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel
open Filter Polynomial

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p)

section split

open Finset
variable {D : Type} [Fintype D] {x : D → B} {P : Polynomial B}

namespace Good
variable {L} (h : Good L P x)
include h

private theorem split : P = ∏ i, (X - C (x i)) := by
  refine eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _) h.monic
    (prod_dvd_of_coprime (Pairwise.set_pairwise (pairwise_coprime_X_sub_C h.inj) _)
      (fun i _ => dvd_iff_isRoot.mpr (h.root i))) ?_
  rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _), h.deg]
  simp

private theorem sep : Pairwise fun i j => L.av (x i - x j) = 1 := by
  intro i j hij
  classical
  have e := h.der i
  rw [h.split, ← mul_prod_erase univ _ (mem_univ i), derivative_mul] at e
  have e' : ∏ k ∈ univ.erase i, L.av (x i - x k) = 1 := by
    simpa [eval_prod] using e
  have le (k : D) : L.av (x i - x k) ≤ 1 :=
    L.av_le_one (L.O.sub_mem (h.mem i) (h.mem k))
  refine le_antisymm (le j) ?_
  rw [← e', ← mul_prod_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
  exact mul_le_of_le_one_right (L.av.nonneg _) (Finset.prod_le_one (fun _ _ => L.av.nonneg _)
    (fun _ _ => le _))

private theorem close {z : B} (hz : L.av (P.eval z) < 1) :
    ∃ i, L.av (z - x i) = L.av (P.eval z) := by
  classical
  have eq : L.av (P.eval z) = ∏ i, L.av (z - x i) := by rw [h.split]; simp [eval_prod]
  rw [eq] at hz ⊢
  obtain ⟨i, hi⟩ : ∃ i, L.av (z - x i) < 1 := by
    by_contra! hn
    exact hz.not_ge (Finset.one_le_prod (fun i _ => hn i))
  use i
  rw [prod_eq_single i]
  · intro j _ hji
    rw [← sub_add_sub_cancel z (x i) (x j),
      L.ultra.add_eq_right_of_lt (by rwa [h.sep hji.symm]), h.sep hji.symm]
  · simp

end Good
end split

section Teich

open Seed
variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
variable (emb : A →+* B) (n : ℕ)

omit [CharZero B] in
private theorem teich_integral' (i : Fin (q p n)) :
    IsIntegral ℤ (emb (teich A i)) :=
  (teich_integral A i).map emb.toIntAlgHom

omit [CharZero B] in
private theorem teich_pow' (i : Fin (q p n)) :
    emb (teich A i) ^ q p n = emb (teich A i) := by
  rw [← map_pow, teich_pow]

private theorem teich_good :
    Good L (X ^ q p n - X) (fun i : Fin (q p n) => emb (teich A i)) where
  monic := (monic_X_pow _).sub_of_left (by simpa using one_lt_q p n)
  deg := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using one_lt_q p n)]
    simp
  inj := emb.injective.comp (teich_injective A)
  root i := by simp [teich_pow']
  mem i := L.mem_O_of_isIntegral (teich_integral' emb n i)
  der i := by
    have hq : L.av (q p n : B) < 1 := by
      rw [q, Nat.cast_pow, map_pow]
      exact pow_lt_one₀ (L.av.nonneg _) L.av_p_lt (Nat.succ_ne_zero _)
    have h := L.av_le_one (L.O.pow_mem
      (L.mem_O_of_isIntegral (teich_integral' emb n i)) (q p n - 1))
    rw [map_sub, derivative_X_pow, derivative_X, eval_sub, eval_one, eval_mul, eval_pow, eval_X,
      eval_C, sub_eq_add_neg, L.ultra.add_eq_right_of_lt]
    · simp
    · rw [map_mul, L.av.map_neg, map_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (L.av.nonneg _) h) hq

theorem teich_mem (i : Fin (q p n)) : emb (teich A i) ∈ L.O :=
  (L.teich_good emb n).mem i

theorem teich_sep :
    Pairwise fun i j : Fin (q p n) => L.av (emb (teich A i) - emb (teich A j)) = 1 :=
  (L.teich_good emb n).sep

private theorem teich_add_aux (i j : Fin (q p n)) :
    let z := emb (teich A i) + emb (teich A j)
    L.av (eval z (X ^ q p n - X)) ≤ L.av p.val := by
  let x : L.O := ⟨_, L.teich_mem emb n i⟩
  let y : L.O := ⟨_, L.teich_mem emb n j⟩
  have hx : x ^ q p n = x := Subtype.ext (teich_pow' emb n i)
  have hy : y ^ q p n = y := Subtype.ext (teich_pow' emb n j)
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq p.property x y (n+1)
  have h : (x + y) ^ q p n - (x + y) = p.val * (x * y * r) := by
    unfold q at *
    rw [hr, hx, hy]; ring
  dsimp only
  rw [eval_sub, eval_pow, eval_X]
  change L.av ((((x + y) ^ q p n - (x + y)) : L.O) : B) ≤ _
  rw [h, Subring.coe_mul, Subring.coe_natCast, map_mul]
  exact mul_le_of_le_one_right (L.av.nonneg _) (L.av_le_one (x*y*r).property)

theorem teich_add (i j : Fin (q p n)) :
    ∃ k : Fin (q p n), ∃ y ∈ L.O,
      emb (teich A i) + emb (teich A j) = emb (teich A k) + p.val * y := by
  let c (i : Fin (q p n)) := emb (teich A i)
  obtain ⟨k, hk⟩ := (L.teich_good emb n).close
    (lt_of_le_of_lt (L.teich_add_aux emb n i j) L.av_p_lt)
  have hv : L.av (c i + c j - c k) ≤ L.av p.val :=
    hk.trans_le (L.teich_add_aux emb n i j)
  have ha (i : Fin (q p n)) : IsAlgebraic ℚ (c i) :=
    (teich_integral' emb n i).tower_top.isAlgebraic
  refine ⟨k, (c i + c j - c k) / p.val, L.mem_O_of_alg ?_ ?_, ?_⟩
  · rw [map_div₀]
    exact (div_le_one L.av_p_pos).mpr hv
  · rw [div_eq_mul_inv]
    exact (((ha i).add (ha j)).sub (ha k)).mul
      (isIntegral_natCast (R := ℚ) _).isAlgebraic.inv
  · rw [mul_div_cancel₀ _ (L.av.pos_iff.mp L.av_p_pos)]
    exact (add_sub_cancel (c k) _).symm

end Teich

/-- Residue-separated roots for the power-root branching argument. -/
theorem branches {m : ℕ} (hm : 0 < m) (h : L.av m = 1) :
    ∃ x : Fin m → B, (∀ i, x i ∈ L.O) ∧ (∀ i, x i ^ m = 1) ∧
      Pairwise (fun i j => L.av (x i - x j) = 1) := by
  obtain ⟨emb⟩ := L.hasQbar
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) m
  let x (i : Fin m) := emb (ζ ^ i.val)
  have hx (i : Fin m) : x i ^ m = 1 := by
    rw [← map_pow, pow_right_comm, hζ.pow_eq_one, one_pow, map_one]
  have hx' (i : Fin m) : L.av (x i) = 1 := by
    apply (pow_left_inj₀ (L.av.nonneg _) zero_le_one hm.ne').mp
    rw [← map_pow, hx, map_one, one_pow]
  have g : Good L (X ^ m - C 1) x := {
    monic := monic_X_pow_sub_C _ hm.ne'
    deg := by rw [natDegree_X_pow_sub_C, Fintype.card_fin]
    inj := fun i j e => Fin.ext (hζ.pow_inj i.isLt j.isLt (emb.injective e))
    root := fun i => by simp [hx]
    mem := fun i => L.mem_O_of_isIntegral <| IsIntegral.of_pow hm (by rw [hx]; exact isIntegral_one)
    der := fun i => by simp [derivative_X_pow, h, hx']
  }
  exact ⟨x, g.mem, hx, g.sep⟩

section

variable {m : ℕ}

private theorem extn_aux {i : ι B} {c : Fin m → L.R i}
    {Z : AddSubgroup (L.R i)} (hz : ∃ j, c j = 0)
    (hadd : ∀ x y, ∃ z, c x + c y - c z ∈ Z)
    (hinj : Pairwise (fun x y => c x - c y ∉ Z))
    (g : Z → L.R i) (hg : ∀ z, p.val * g z = z) :
    ∃ e : Extn (L.R i) m, (∀ j, c j ∈ Set.range e.f) ∧
      ∀ j y, e.f (e.equiv (j, y)) = c j + p.val * e.noise y := by
  let r : Fin m × Z → L.R i := fun p => c p.1 + p.2
  have hr : Function.Injective r := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    change c x + a = c y + b at h
    have : x = y := by
      by_contra ne
      apply hinj ne
      rw [show c x - c y = b.val - a.val by rw [← add_sub_cancel_right (c x) a.val, h]; abel]
      exact Z.sub_mem b.property a.property
    subst y
    exact Prod.ext rfl (Subtype.ext (add_left_cancel h))
  let H : AddSubmonoid (L.R i) := {
    carrier := Set.range r
    zero_mem' := by obtain ⟨j,h⟩ := hz; exact ⟨(j,0), by simp [r,h]⟩
    add_mem' := by
      rintro _ _ ⟨⟨x,a⟩,rfl⟩ ⟨⟨y,b⟩,rfl⟩
      obtain ⟨z,h⟩ := hadd x y
      exact ⟨(z,(⟨_,h⟩ : Z) + a + b), by simp [r]; abel⟩
  }
  let G : AddSubgroup (L.R i) := {
    H with
    neg_mem' := by
      intro a ha
      obtain ⟨b,hb⟩ := Finite.surjective_of_injective
        (add_right_injective (⟨a,ha⟩ : H)) 0
      have e : a + (b : L.R i) = 0 := congrArg Subtype.val hb
      rw [neg_eq_of_add_eq_zero_right e]
      exact b.property
  }
  refine ⟨{ X := G, f := G.subtype, Y := Z, equiv := Equiv.ofInjective r hr, noise := g }, ?_,
    fun j y => (congrArg (c j + ·) (hg y)).symm⟩
  intro j
  exact ⟨⟨c j, ⟨(j,0), by simp [r]⟩⟩, rfl⟩

/-- Distinct residues in the stage subring remain distinct modulo p times the lab. -/
theorem not_red_sub_mem_p {i : ι B} {x y} (hx : x ∈ L.S i) (hy : y ∈ L.S i)
    (h : L.av (x - y) = 1) :
    L.red i x - L.red i y ∉ (AddMonoidHom.mulLeft (p.val : L.R i)).range := by
  rintro ⟨z,hz⟩
  have hmul := L.red_mul (natCast_mem (L.S i) p.val) (L.lift_mem z)
  rw [red_natCast, red_lift] at hmul
  have eq := (L.red_eq_iff ((L.S i).sub_mem hx hy)
    ((L.S i).mul_mem (natCast_mem (L.S i) p.val) (L.lift_mem z))).mp
      (by rw [L.red_sub hx hy, hmul]; exact hz.symm)
  have lt : L.av (-(p.val * L.lift i z)) < L.av (x-y) := by
    rw [L.av.map_neg, map_mul, h]
    exact (mul_le_of_le_one_right (L.av.nonneg _) (L.lift_av z)).trans_lt L.av_p_lt
  rw [sub_eq_add_neg _ (p.val * L.lift i z), L.ultra.add_eq_left_of_lt lt, h] at eq
  exact (L.threshold_lt i).not_ge eq

theorem sep_lift_red {i : ι B} {x y} (hx : x ∈ L.S i) (hy : y ∈ L.S i)
    (h : L.av (x - y) = 1) :
    L.av (L.lift i (L.red i x) - L.lift i (L.red i y)) = 1 := by
  let a := L.lift i (L.red i x)
  let b := L.lift i (L.red i y)
  change L.av (a-b) = 1
  have lt : L.av ((a-x) - (b-y)) < L.av (x-y) := by
    rw [h, sub_eq_add_neg (a-x)]
    exact (L.ultra _ _).trans_lt (by
      rw [L.av.map_neg]
      exact lt_of_le_of_lt (max_le (L.lift_red_sub hx) (L.lift_red_sub hy)) (L.threshold_lt i))
  rw [show a-b = x-y + ((a-x) - (b-y)) by ring, L.ultra.add_eq_left_of_lt lt, h]

private theorem choose_eventually {α : Type*} {u : Filter α} {X : α → Type*}
    [∀ i, Nonempty (X i)] {P : ∀ i, X i → Prop} (h : ∀ᶠ i in u, ∃ x, P i x) :
    ∃ x : ∀ i, X i, ∀ᶠ i in u, P i (x i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ => Classical.epsilon_spec⟩

open Seed

/-- Extend Teichmüller labels by a small noise coordinate. -/
theorem teich_extn {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (emb : A →+* B) (n : ℕ) :
    ∃ e : ∀ i, Extn (L.R i) (q p n), ∀ᶠ i in U B,
      (∀ j : Fin (q p n), L.red i (emb (teich A j)) ∈ Set.range (e i).f) ∧
      ∀ j y, (e i).f ((e i).equiv (j, y)) =
        L.red i (emb (teich A j)) + p.val * (e i).noise y := by
  let c (j : Fin (q p n)) := emb (teich A j)
  apply choose_eventually (P := fun i (e : Extn (L.R i) (q p n)) =>
    (∀ j, L.red i (c j) ∈ Set.range e.f) ∧
    ∀ j y, e.f (e.equiv (j, y)) = L.red i (c j) + p.val * e.noise y)
  choose k z hzo hz using L.teich_add emb n
  have ez : ∀ᶠ i in U B, ∀ j l, z j l ∈ L.S i :=
    eventually_all.mpr fun j => eventually_all.mpr fun l => L.eventually_mem_S (hzo j l)
  have ec : ∀ᶠ i in U B, ∀ j, c j ∈ L.S i :=
    eventually_all.mpr fun j => L.eventually_mem_S (L.teich_mem emb n j)
  filter_upwards [ec, ez] with i hc he
  let Z := (AddMonoidHom.mulLeft (p.val : L.R i)).range
  choose g hg using fun z : Z => z.property
  refine L.extn_aux (c := L.red i ∘ c) ⟨0, by simp [c]⟩ ?_ ?_ g hg
  · intro j l
    refine ⟨k j l, L.red i (z j l), ?_⟩
    change _ = L.red i (c j) + L.red i (c l) - L.red i (c (k j l))
    rw [← L.red_add (hc _) (hc _), show c j + c l = _ from hz j l,
      L.red_add (hc _) ((L.S i).mul_mem (natCast_mem _ _) (he j l)), add_sub_cancel_left,
      L.red_mul (natCast_mem _ _) (he j l), red_natCast]
    rfl
  · exact fun j l h => L.not_red_sub_mem_p (hc j) (hc l) (L.teich_sep emb n h)

end
end OAI.NumberTheory.Beal.LocalModel
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Conservation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Cone.PriceAt.scale_int _root_.OAI.NumberTheory.Beal.Degree.Lines.act_one _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

open Real Topology
variable [Costs] (L : LocalModel B p) {h s : ℝ}
variable {G : ι B → Type} [∀ i, Finite (G i)] [∀ i, AddCommGroup (G i)]
variable {m : ℕ}

section Lower

open BoseSlice Finset

variable (I : Sector) (f : ∀ i, G i →+ L.R i)
variable {x : ∀ i, Fin m → L.R i}
variable (hx : ∀ᶠ i in U B, ∀ j, x i j ∈ Set.range (f i))
variable (hsep : ∀ᶠ i in U B,
  Pairwise fun j k => L.av (L.lift i (x i j) - L.lift i (x i k)) = 1)
include hx hsep

theorem testPrice_lower (hm : 0 < m) (hh : 0 < h) (hs : 0 < s) :
    boseCost (I.mass*h) s - boseCost (I.mass*h) (m*s) ≤ testPrice L I (fun i => f i) h s := by
  refine lower (mul_pos I.mass_pos hh) hs hm (fun n D _ => ?_)
  let lab (j : Fin n) i (w : Slice m n D) := x i (w.val j)
  let r j := request L I (lab j) h s
  have hu (j) : (r j).UB ⊥ (Asymptotic.const (U B) (testPrice L I (fun i => f i) h s)) :=
    request_ub_of_range L f (hx.mono fun _ hi _ => hi _) h hs
  have hup := Read.ub_finset_sup (d := univ) (fun j _ => hu j)
  have ha : (Read.tap (up h) (fun _ => id)).UB (univ.sup r)
      (Asymptotic.const (U B) (D.val*s)) := by
    rw [← Asymptotic.mk_const]
    refine (Read.realizes_tap ..).ub
      (Read.realizes_finset_sup (fun j _ => realizes_ask_lift (f := lab j) hs.le etype)) ?_
    exact hsep.mono fun i hi => rescue_slice (L := L.lab) (up h) hs.le (L.lab.av_scl s)
      (x := fun j => L.lift i (x i j)) (fun _ => L.lift_av _) hi D
  have hfin := (ha.trans hup).cost
  rw [cost_tap L hh.le, sum_const, ← map_nsmul, ← map_add] at hfin
  rw [← Asymptotic.const_le (u := U B)]
  simpa [add_comm] using hfin

end Lower

open Seed

omit [Costs] in
theorem eventually_sep {x : Fin m → B} (hx : ∀ j, x j ∈ L.O)
    (hsep : Pairwise fun j k => L.av (x j - x k) = 1) :
    ∀ᶠ i in U B, Pairwise fun j k =>
      L.av (L.lift i (L.red i (x j)) - L.lift i (L.red i (x k))) = 1 :=
  (eventually_all.mpr (fun j => L.eventually_mem_S (hx j))).mono fun _ hi j k h =>
    L.sep_lift_red (hi j) (hi k) (hsep h)

omit [Costs] in
theorem tends_tail (p : Nat.Primes) (d : ℝ) (hs : 0 < s) :
    Tendsto (fun n => boseCost d (_root_.OAI.NumberTheory.Beal.Seed.q p n * s)) atTop (𝓝 0) :=
  (boseCost_tendsto_atTop d).comp
    ((tendsto_natCast_atTop_atTop.comp (tends_q p)).atTop_mul_const' hs)

theorem pot_lower (I : Sector) (hh : 0 < h) (hs : 0 < s) :
    boseCost (I.mass*h) s ≤ L.pot I h s := by
  obtain ⟨emb⟩ := L.hasQbar
  rw [← testPrice_id _ _ _ hs.le, ← sub_zero (boseCost _ _)]
  refine le_of_tendsto' (tendsto_const_nhds.sub (tends_tail p (I.mass*h) hs)) fun n => ?_
  exact testPrice_lower L I (fun _ => AddMonoidHom.id _)
    (.of_forall fun _ _ => ⟨_, rfl⟩)
    (eventually_sep L (L.teich_mem emb n) (L.teich_sep emb n)) (NeZero.pos _) hh hs

omit [Costs] in
private theorem tends_lower (hh : 0 < h) (hs : 0 < s) :
    Tendsto (fun I : Sector => boseCost (I.mass*h) s) atTop (𝓝 (boseCost h s)) :=
  tendsto_boseCost (by simpa using tends_mass.mul_const h) tendsto_const_nhds hh hs

/-- Semicircle limit: conservation. -/
theorem tends_pot (h : ℝ) (hs : 0 < s) :
    Tendsto (fun I => L.pot I h s) atTop (𝓝 (boseCost h s)) := by
  rcases le_or_gt h 0 with hh|hh
  · rw [boseCost_of_nonpos hh]
    exact tendsto_const_nhds.congr fun I => (pot_of_nonpos L I hh hs).symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (tends_lower hh hs) tendsto_const_nhds
    (fun I => pot_lower L I hh hs) (fun I => pot_le L I h hs)

theorem pot_scale_small (I : Sector) (h : ℝ) (hs : 0 < s) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    L.pot I (t*h) (t*s) = t * L.pot I h s := by
  apply le_antisymm (pot_scale_le L I h hs ht ht1)
  have hs' := mul_pos ht hs
  have hlim := ((tends_pot L h hs).const_mul t).sub (tends_pot L (t*h) hs')
  rw [boseCost_scale ht.le, sub_self] at hlim
  exact sub_nonpos.mp ((((angular_pot L h hs).mul t).sub (angular_pot L (t*h) hs')).le_of_tendsto
    (fun J => sub_nonneg.mpr (pot_scale_le L J h hs ht ht1)) (fun _ => le_rfl) hlim I)

/-- Positive homogeneity. -/
theorem pot_scale (I : Sector) (h : ℝ) (hs : 0 < s) {t : ℝ} (ht : 0 < t) :
    L.pot I (t*h) (t*s) = t * L.pot I h s := by
  rcases le_total t 1 with ht1|ht1
  · exact pot_scale_small L I h hs ht ht1
  have he := pot_scale_small L I (t*h) (mul_pos ht hs) (inv_pos.mpr ht)
    (inv_le_one_of_one_le₀ ht1)
  rw [inv_mul_cancel_left₀ ht.ne', inv_mul_cancel_left₀ ht.ne'] at he
  rw [he, mul_inv_cancel_left₀ ht.ne']

/-- Curvature is dominated by total curvature. -/
theorem pot_curvature (I : Sector) (h k : ℝ) (hs : 0 < s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1-t)*L.pot I h s + t*L.pot I k s - L.pot I ((1-t)*h+t*k) s ≤
      (1-t)*boseCost h s + t*boseCost k s - boseCost ((1-t)*h+t*k) s :=
  ((((angular_pot L h hs).mul _).add ((angular_pot L k hs).mul _)).sub
    (angular_pot L _ hs)).le_of_tendsto (fun J => sub_nonneg.mpr (pot_convex L J h k hs ht))
      (fun _ => le_rfl)
      ((((tends_pot L h hs).const_mul _).add ((tends_pot L k hs).const_mul _)).sub
        (tends_pot L _ hs)) I

/-- Bound for the gap of a pullback containing distinct residue labels. -/
theorem testPrice_gap (I : Sector) (f : ∀ i, G i →+ L.R i)
    {x : ∀ i, Fin m → L.R i}
    (hx : ∀ᶠ i in U B, ∀ j, x i j ∈ Set.range (f i))
    (hsep : ∀ᶠ i in U B, Pairwise fun j k => L.av (L.lift i (x i j) - L.lift i (x i k)) = 1)
    (hm : 0 < m) (hh : 0 < h) (hs : 0 < s) :
    L.pot I h s - testPrice L I (fun i => f i) h s ≤ boseCost h (m*s) := by
  have hs' : 0 < (m : ℝ)*s := by positivity
  have hlim := (tends_pot L h hs).sub ((tends_lower hh hs).sub (tends_lower hh hs'))
  rw [sub_sub_cancel] at hlim
  exact ((angular_pot L h hs).sub (angular_testPrice L f h hs)).le_of_tendsto
    (fun J => sub_nonneg.mpr (testPrice_le L J _ _ hs))
    (fun J => sub_le_sub le_rfl (testPrice_lower L J f hx hsep hm hh hs)) hlim I

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Recovery
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable {L : LocalModel B p} {I : Sector} {h s t : ℝ}
variable {X Y : ι B → Type}
variable [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
variable [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
variable {f g : ∀ i, X i → L.R i} {r : ∀ i, Y i → L.R i}

theorem request_congr (he : ∀ᶠ i in U B, ∀ z, f i z = g i z) :
    request L I f h s = request L I g h s :=
  Probe.read_congr etype (he.mono fun _ hi => funext hi) _

theorem comap_request (L : LocalModel B p) (I : Sector) (f : ∀ i, X i → L.R i) (h s : ℝ)
    (k : ∀ i, Y i → X i) :
    (request L I f h s).comap k = request L I (fun i z => f i (k i z)) h s :=
  Read.comap_read (.of_forall fun _ => Env.local_atom.mpr Env.typed_atom) etype _

theorem testPrice_equiv (e : ∀ i, Y i ≃ X i) (he : ∀ᶠ i in U B, ∀ z, f i (e i z) = r i z) :
    testPrice L I f h s = testPrice L I r h s := by
  rw [testPrice, testPrice, ← Read.cost_comap (iso_atom I e), comap_request, request_congr he]

theorem request_const (x : ∀ i, L.R i) :
    request L I (fun i (_ : X i) => x i) h s = ⊥ := by
  refine Read.ext fun W y hy => ?_
  rw [request, World.sees_read etype, World.sees_bot]
  exact and_iff_left (W.has_const ..)

theorem request_add (f g : ∀ i, X i → L.R i) :
    request L I (fun i z => f i z + g i z) h s ≤ request L I f h s ⊔ request L I g h s := by
  refine Read.le_iff.mpr fun W x => ?_
  unfold request
  rw [World.sees_sup, World.sees_read etype, World.sees_read etype, World.sees_read etype]
  exact fun hx => ⟨hx.1.1, hx.1.2.add hx.2.2⟩

variable [Costs]

theorem request_mul (f g : ∀ i, X i → L.R i) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    request L I (fun i z => f i z * g i z) h (s+t) ≤ request L I f h s ⊔ request L I g h t := by
  refine Read.le_iff.mpr fun W x => ?_
  unfold request
  rw [World.sees_sup, World.sees_read etype, World.sees_read etype, World.sees_read etype]
  exact fun hx => ⟨hx.1.1, has_query_bilin Shape.mul hs ht hx.1.2 hx.2.2⟩

theorem request_pow (f : ∀ i, X i → L.R i) (hs : 0 ≤ s) (n : ℕ) :
    request L I (fun i z => f i z ^ n) h (n*s) ≤ request L I f h s := by
  induction n with
  | zero =>
    simp only [pow_zero]
    rw [request_const]
    exact bot_le
  | succ n ih =>
    simp_rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (request_mul (fun i z => f i z ^ n) f (by positivity) hs).trans
      (sup_le ih le_rfl)

/-- If auxiliary values depend just on a tap at the destination, we can
query them. -/
theorem request_le_tap {Z : ι B → Type} (x : ∀ i, X i → Z i) (y : ∀ i, Z i → L.R i)
    (hs : 0 ≤ s) :
    request L I (fun i z => y i (x i z)) h s ≤ Read.tap (up h) x := by
  refine Read.le_iff.mpr fun W z => ?_
  rw [World.sees_tap, request, World.sees_read etype]
  rintro ⟨hz, ha⟩
  have ht := hz.typed (etype (f := fun i w => y i (x i w)))
  have hle : radial L I h s ≤ Probe.tap 0 ⊔ Probe.tap (up h) :=
    query_le_taps (S := Shape.id) hs
  refine ⟨hz, World.Has.mono ?_ hle⟩
  rw [World.has_sup, World.has_tap, World.has_tap]
  exact ⟨⟨ht, hz.zero.map (fun i w => y i (x i w))⟩, ht, ha.map y⟩

/-- Multiplication by a lab scalar shifts the score. -/
theorem request_scale (f : ∀ i, X i → L.R i) {u : B} (hu : u ∈ L.O)
    (hk : L.av u = Real.exp (-t)) (hs : 0 ≤ s) :
    request L I (fun i z => L.red i u * f i z) h s = request L I f h (s+t) := by
  have hp : (radial L I h s).pull 0 (fun i => AddMonoidHom.mulLeft (L.red i u)) =
      radial L I h (s+t) :=
    pull_query_scale (S := Shape.id) hs hu hk
  unfold request
  rw [← hp, read_pull _ _ etype]
  rfl

section

omit [Costs]

omit [Field B] [CharZero B] [∀ i, Finite (X i)] [∀ i, Nonempty (X i)]
  [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)] in
private theorem atom_prod :
    (fun i => Env.atom I (X i × Y i)) =
      fun i => (Env.atom I (X i)).prod (Env.atom I (Y i)) := by
  funext i
  ext J x y
  simp [Prod.ext_iff, imp_and]

theorem cost_request_fst (f : ∀ i, X i → L.R i) :
    (request L I (fun i (z : X i × Y i) => f i z.1) h s).cost = (request L I f h s).cost := by
  rw [← comap_request _ _ _ _ _ (fun _ => Prod.fst), atom_prod]
  exact Read.cost_left_q852 ..

private theorem decouple {S : Test L.series I X} {T : Test L.series I Y}
    {R : Test L.series I (fun i => X i × Y i)}
    (ht : T.comap (fun _ => Prod.snd) ≤ R) (D : Test L.series I Y)
    (hs : S.comap (fun _ => Prod.fst) ≤ R ⊔ D.comap (fun _ => Prod.snd)) :
    S.cost + T.cost ≤ R.cost := by
  revert R
  unfold Test
  rw [atom_prod]
  exact fun h₁ h₂ => Read.cost_decouple_q852 h₁ D h₂

end

variable {q : ∀ i, X i × Y i → L.R i}

/-- Joint lower bound. Product letter queries recover a second-letter query;
and after adjoining the query on a factor depending on that second letter,
they recover a first-letter query via multiplication. -/
theorem testPrice_joint (hs : 0 < s) (ht : 0 < t)
    (hr : request L I (fun i z => r i z.2) h t ≤ request L I q h s)
    (d : ∀ i, Y i → L.R i)
    (hd : ∀ᶠ i in U B, ∀ z, q i z * d i z.2 = f i z.1) :
    testPrice L I f h s + testPrice L I r h t ≤ testPrice L I q h s := by
  rw [← Asymptotic.const_le (u := U B), map_add, ← cost_request _ _ _ _ hs,
    ← cost_request _ _ _ _ ht, ← cost_request _ _ _ _ hs]
  refine decouple ?_ (request L I d h 0) ?_
  · rwa [comap_request]
  · rw [comap_request, comap_request, ← request_congr hd]
    simpa using request_mul (I := I) (h := h) q (fun i z => d i z.2) hs.le (le_refl 0)

theorem testPrice_recover (hs : 0 < s)
    (d : ∀ i, Y i → L.R i)
    (hd : ∀ᶠ i in U B, ∀ z, q i z * d i z.2 = f i z.1) :
    testPrice L I f h s ≤ testPrice L I q h s := by
  refine (le_add_of_nonneg_right (testPrice_nonneg L I (fun i (_ : Y i) => 0) h hs)).trans
    (testPrice_joint hs hs ?_ d hd)
  rw [request_const]
  exact bot_le

/-- Adding precision noise. -/
theorem testPrice_noise (hs : 0 < s) (ht : 0 < t)
    (g : ∀ i, X i × Y i → L.R i) {u : B}
    (hu : u ∈ L.O) (hk : L.av u = Real.exp (-t))
    (hq : ∀ᶠ i in U B, ∀ z, q i z = f i z.1 + L.red i u * g i z) :
    testPrice L I q h s ≤ testPrice L I f h s + boseCost h t := by
  have ha : request L I q h s ≤
      request L I (fun i z => f i z.1) h s ⊔ request L I g h (s+t) := by
    rw [request_congr hq, ← request_scale g hu hk hs.le]
    exact request_add _ _
  have hb := ((request_ub L I g h (add_pos hs ht)).sup_left_q852 _).mono ha le_rfl
  have hc := hb.cost
  rw [sup_bot_eq, cost_request_fst, cost_request _ _ _ _ hs,
    cost_request _ _ _ _ hs, ← map_add, Asymptotic.const_le] at hc
  exact hc.trans (add_le_add le_rfl ((pot_anti L I h ht (le_add_of_nonneg_left hs.le)).trans
    (pot_le _ _ _ ht)))

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Slot
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

open Real Topology Seed

variable [Costs] (L : LocalModel B p) (I : Sector) {h s : ℝ}
variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
variable (emb : A →+* B) (n : ℕ)

private theorem teich_aux (hh : 0 < h) (hs : 0 < s) :
    L.pot I h s - boseCost h (_root_.OAI.NumberTheory.Beal.Seed.q p n * s) ≤
      testPrice L I (teichLabel L emb n) h s + boseCost h (-log (L.av p.val)) := by
  obtain ⟨e, he⟩ := L.teich_extn emb n
  have ha := testPrice_gap L I (fun i => (e i).f) (x := teichLabel L emb n)
    (he.mono fun _ hi => hi.1)
    (eventually_sep L (L.teich_mem emb n) (L.teich_sep emb n)) (NeZero.pos _) hh hs
  refine (sub_le_comm.mp ha).trans ?_
  rw [testPrice_equiv (fun i => (e i).equiv) (.of_forall fun _ _ => rfl)]
  refine testPrice_noise hs (neg_pos.mpr (log_neg L.av_p_pos L.av_p_lt))
    (fun i z => (e i).noise z.2) (natCast_mem L.O p.val)
    (by rw [neg_neg, exp_log L.av_p_pos]) ?_
  filter_upwards [he] with i hi z
  rw [red_natCast]
  exact hi.2 z.1 z.2

/-- Sharp gap bound for the Teichmüller letter. -/
theorem teich_bound (hh : 0 < h) (hs : 0 < s) :
    L.pot I h s - boseCost h (_root_.OAI.NumberTheory.Beal.Seed.q p n * s) ≤ testPrice L I (teichLabel L emb n) h s := by
  let k := -log (L.av p.val)
  have hk : 0 < k := neg_pos.mpr (log_neg L.av_p_pos L.av_p_lt)
  rw [← add_zero (testPrice ..)]
  apply ge_of_tendsto (tendsto_const_nhds.add (boseCost_tendsto_atTop h))
  filter_upwards [eventually_ge_atTop k] with r hr
  let t := k / r
  have ht : 0 < t := div_pos hk (hk.trans_le hr)
  have ht1 : t ≤ 1 := (div_le_one (hk.trans_le hr)).mpr hr
  have ha := teich_aux L I emb n (mul_pos ht hh) (mul_pos ht hs)
  have ht' : t*r = -log (L.av p.val) := div_mul_cancel₀ _ (hk.trans_le hr).ne'
  rw [pot_scale _ _ _ hs ht, mul_left_comm (_root_.OAI.NumberTheory.Beal.Seed.q p n : ℝ) t, ← ht',
    boseCost_scale ht.le, boseCost_scale ht.le] at ha
  rw [← mul_le_mul_iff_of_pos_left ht, mul_sub, mul_add]
  exact ha.trans (add_le_add (testPrice_scale_le _ _ _ _ hs ht ht1) le_rfl)

section Bit

omit [Costs]
variable {m : ℕ} [NeZero m]

omit [NeZero m] in
private theorem fee_budget (hm : 1 < m) (a : Finset Bool) :
    ∑ b ∈ a, exp (-fee_p1 m b) ≤ 1 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ a)
    (fun _ _ _ => (exp_pos _).le)).trans ?_
  have hm' : 1 < (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by positivity
  have hb : exp (-(1 / ((m : ℝ) - 1))) ≤ ((m : ℝ) - 1) / m := by
    rw [exp_neg, inv_le_comm₀ (by positivity) (div_pos (by linarith) hm0), inv_div]
    refine le_trans ?_ (add_one_le_exp _)
    rw [div_add_one (by linarith)]
    gcongr
    linarith
  rw [Fintype.sum_bool]
  change exp (-log m) + exp (-(1 / ((m : ℝ)-1))) ≤ 1
  rw [exp_neg, exp_log hm0, ← one_div]
  refine (add_le_add le_rfl hb).trans ?_
  rw [← add_div, div_le_one hm0]
  linarith

open Finset

private theorem fee_sum (hm : 1 < m) :
    ∑' (z : Fin m), fee_p1 m (bit z) = log m + 1 := by
  rw [tsum_fintype, ← add_sum_erase _ _ (mem_univ 0)]
  refine congrArg₂ (· + ·) (by simp [bit, fee_p1]) ?_
  rw [sum_congr (g := fun _ => 1 / ((m : ℝ)-1)) rfl
      (fun i hi => by simp [fee_p1, bit, (mem_erase.mp hi).1]),
    sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hm.le, Nat.cast_one, one_div,
    mul_inv_cancel₀ (sub_pos.mpr (by exact_mod_cast hm : 1 < (m : ℝ))).ne']

theorem bitFee_nonneg (m : ℕ) (hm : 1 ≤ m) : 0 ≤ bitFee m := by
  have hl : 0 ≤ log m := log_nonneg (by exact_mod_cast hm)
  unfold bitFee
  positivity

private theorem fee_bound (hm : 1 < m) (hh : 0 ≤ h) :
    (Read.tap (up h) (fun _ => bit) : Test L.series I (fun _ => Fin m)).Bound ⊥
      (Asymptotic.const (U B) (h * bitFee m)) := by
  have ha := Read.tap_bound (L := L.series) (I := I) (f := fun _ => bit (m := m))
    (up h) 0 etype (fun _ => fee_p1 m)
    (.of_forall fun _ a _ => fee_budget hm a)
  simp only [Read.tap_zero, temp_up, temp_zero, sub_zero, max_eq_left hh, Sector.width_const,
    fee_sum hm, Nat.card_fin, Asymptotic.mk_const] at ha
  exact ha.weaken (Asymptotic.const_le.mpr (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left hh I.mass_le_one) (bitFee_nonneg m hm.le)))

end Bit

private theorem recovers_teich (hs : 0 ≤ s) :
    request L I (teichLabel L emb n) h s ≤
      request L I (slotLabel L emb n) h s ⊔ Read.tap (up h) (fun _ => bit) := by
  let mask (i) (b : Bool) : L.R i := if b then 0 else 1
  have hr := request_mul (I := I) (h := h) (slotLabel L emb n)
    (fun i z => mask i (bit z)) hs (le_refl 0)
  have eq (i z) : slotLabel L emb n i z * mask i (bit z) = teichLabel L emb n i z := by
    by_cases hz : z = 0 <;> simp [slotLabel, teichLabel, teich, mask, bit, hz]
  simp_rw [eq, add_zero] at hr
  exact hr.trans (sup_le_sup le_rfl (request_le_tap (fun _ => bit) mask le_rfl))

/-- Gap bound for the slot with a duplicate unit. -/
theorem slot_bound (hh : 0 < h) (hs : 0 < s) :
    L.pot I h s ≤ testPrice L I (slotLabel L emb n) h s +
      (boseCost h (_root_.OAI.NumberTheory.Beal.Seed.q p n * s) + h * bitFee (_root_.OAI.NumberTheory.Beal.Seed.q p n)) := by
  rw [add_comm (boseCost ..), ← add_assoc, ← sub_le_iff_le_add]
  refine (teich_bound L I emb n hh hs).trans ?_
  have hb := (((fee_bound L I (one_lt_q p n) hh.le).sup_left _).mono
    (recovers_teich L I emb n hs.le) le_rfl).cost
  rwa [sup_bot_eq, cost_request _ _ _ _ hs, cost_request _ _ _ _ hs, ← map_add,
    Asymptotic.const_le] at hb

omit [Costs] in
theorem tends_bitFee : Tendsto bitFee atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => (log x + 1) / x) atTop (𝓝 0) := by
    simpa only [add_div, zero_add, id] using isLittleO_log_id_atTop.tendsto_div_nhds_zero.add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_id)
  exact ht.comp tendsto_natCast_atTop_atTop

theorem tends_slot (hh : 0 < h) (hs : 0 < s) :
    Tendsto (fun n => testPrice L I (slotLabel L emb n) h s) atTop (𝓝 (L.pot I h s)) := by
  have ht : Tendsto (fun n => L.pot I h s - (boseCost h (_root_.OAI.NumberTheory.Beal.Seed.q p n * s) + h * bitFee (_root_.OAI.NumberTheory.Beal.Seed.q p n)))
      atTop (𝓝 (L.pot I h s)) := by
    simpa only [mul_zero, zero_add, sub_zero, Function.comp_def] using
      (tendsto_const_nhds (x := L.pot I h s)).sub
        ((tends_tail p h hs).add ((tends_bitFee.comp (tends_q p)).const_mul h))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n => sub_le_iff_le_add.mpr (slot_bound _ _ emb n hh hs))
    (fun _ => testPrice_le _ _ _ _ hs)

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_SeedTest
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

open Seed Real Topology
variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
variable (L : LocalModel B p) (I : Sector) (emb : A →+* B) {h s b : ℝ}

omit [CharZero A] [IsAlgClosed A] in
theorem eventually_root {x : A} (hx : IsOfFinOrder x) :
    ∀ᶠ i in U B, emb x ∈ L.S i := by
  obtain ⟨n,hn,h⟩ := hx.exists_pow_eq_one
  exact L.eventually_mem_S (L.mem_O_of_isIntegral (IsIntegral.of_pow hn
    (by rw [← map_pow, h, map_one]; exact isIntegral_one)))

omit [CharZero A] [IsAlgClosed A] in
theorem inv_finOrder {x : A} (hx : IsOfFinOrder x) : IsOfFinOrder x⁻¹ := by
  obtain ⟨n, hn, he⟩ := hx.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [inv_pow, he, inv_one]⟩

private theorem seed_slot [Costs] (hp : p.val < cutoff b) (h : ℝ) (hs : 0 < s) :
    testPrice L I (slotLabel L emb (cutoff b)) h s ≤ testPrice L I (seedLabel L emb b) h s := by
  classical
  let j : Index b := ⟨p, hp⟩
  let := Fintype.ofFinite (Index b)
  let X (k : Index b) := Fin (_root_.OAI.NumberTheory.Beal.Seed.q k.val (cutoff b))
  let Y := (k : {k // k ≠ j}) → X k.val
  let e : X j × Y ≃ Seed b := (Equiv.piSplitAt j X).symm
  let r (y : Y) := ∏ k, slot A (y k)
  have hr (y : Y) : IsOfFinOrder (r y) :=
    Finset.prod_induction _ IsOfFinOrder (fun _ _ => IsOfFinOrder.mul) (by simp)
      (fun _ _ => slot_finOrder A _)
  have he (z) : Seed.value A (e z) = slot A z.1 * r z.2 := by
    rw [Seed.value_eq, Fintype.prod_eq_mul_prod_subtype_ne _ j]
    have eq : ((e z) j, (fun k : {k // k ≠ j} => (e z) k.val)) = z :=
      (Equiv.piSplitAt j X).apply_symm_apply z
    exact congrArg (fun w => slot A w.1 * r w.2) eq
  rw [testPrice_equiv (fun _ => e) (.of_forall fun _ _ => rfl)]
  refine testPrice_recover hs (Y := fun _ => Y)
    (fun i y => L.red i (emb (r y)⁻¹)) ?_
  apply eventually_all.mpr
  intro z
  filter_upwards [eventually_root L emb (Seed.value_finOrder A (e z)),
    eventually_root L emb (inv_finOrder (hr z.2))] with i hv hu
  rw [seedLabel, slotLabel, ← L.red_mul hv hu, ← map_mul, he z, mul_assoc,
    mul_inv_cancel₀ (hr z.2).isUnit.ne_zero, mul_one]

theorem seed_bound [Costs] (h b : ℝ) (hs : 0 < s) :
    L.pot I h s ≤ testPrice L I (seedLabel L emb b) h s + Seed.loss p h b s := by
  unfold Seed.loss
  split
  next hp =>
    rcases le_or_gt h 0 with hh|hh
    · rw [pot_of_nonpos _ _ hh hs, boseCost_of_nonpos hh, max_eq_right hh, zero_mul, zero_add,
        add_zero]
      exact testPrice_nonneg _ _ _ _ hs
    rw [max_eq_left hh.le]
    exact (slot_bound L I emb (cutoff b) hh hs).trans
      (add_le_add (seed_slot L I emb hp h hs) le_rfl)
  next =>
    exact (pot_le _ _ _ hs).trans (le_add_of_nonneg_left (testPrice_nonneg _ _ _ _ hs))

theorem ask_seed [Costs] (h b : ℝ) (hs : 0 < s) :
    (L.ask I 0 (up h) s).cap 0 ≤
      (request L I (seedLabel L emb b) h s).cost +
        Asymptotic.const (U B) (Seed.loss p h b s) := by
  change (radial L I h s).cap 0 ≤ _
  rw [Probe.cap_zero, len_radial _ _ _ hs, cost_request _ _ _ _ hs,
    ← map_add, Asymptotic.const_le]
  exact seed_bound _ _ emb h b hs

theorem tends_seed_loss {Z : Type} {z : Filter Z} (p : Nat.Primes) (h : ℝ)
    {b s : Z → ℝ} (hb : Tendsto b z atTop)
    {c : ℝ} (hc : 0 < c) (hs : ∀ᶠ i in z, c ≤ b i * s i) :
    Tendsto (fun i => Seed.loss p h (b i) (s i)) z (𝓝 0) := by
  let m i := _root_.OAI.NumberTheory.Beal.Seed.q p (cutoff (b i))
  have hcut := tends_cutoff.comp hb
  have ht : Tendsto (fun i => (m i : ℝ)*s i) z atTop := by
    apply tendsto_atTop.mpr
    intro a
    have h0 : Tendsto (fun i => a*b i / m i) z (𝓝 0) := by
      simpa only [mul_div_assoc, m, Function.comp_def, mul_zero] using
        ((tends_div_q p).comp hb).const_mul a
    filter_upwards [h0.eventually (gt_mem_nhds hc), hs,
      hb.eventually (eventually_gt_atTop 0)] with i hi hsi hbi
    have hm : 0 < (m i : ℝ) := by exact_mod_cast NeZero.pos (_root_.OAI.NumberTheory.Beal.Seed.q p (cutoff (b i)))
    rw [← mul_le_mul_iff_of_pos_right hbi]
    exact ((div_le_iff₀ hm).mp ((show a*b i / m i < c from hi).le.trans hsi)).trans_eq
      (by ring)
  have hz := ((boseCost_tendsto_atTop h).comp ht).add
    ((tends_bitFee.comp ((tends_q p).comp hcut)).const_mul (max h 0))
  rw [mul_zero, zero_add] at hz
  apply hz.congr'
  filter_upwards [hcut.eventually (eventually_gt_atTop p.val)] with i hi
  rw [Seed.loss, ite_eq_left (show p.val < cutoff (b i) from hi)]
  rfl

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Branch
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

open Seed Real Topology

variable [Costs] (L : LocalModel B p) (I : Sector) {m : ℕ} {h s : ℝ}

/-- Elementary branch fee: Vandermonde. -/
private theorem testPrice_vandermonde [NeZero m] (hh : 0 < h) (hs : 0 < s)
    {f : ∀ i, Fin m → L.R i}
    (hf : ∀ᶠ i in U B, Pairwise fun j k => L.av (L.lift i (f i j) - L.lift i (f i k)) = 1) :
    I.mass*h*log m - (m-1 : ℝ)*s ≤ testPrice L I f h s := by
  have ht : (Read.tap (up h) (fun _ => id)).UB (request L I f h s)
      (Asymptotic.const (U B) (((Nat.card (Fin m) : ℝ) - 1) * s)) :=
    ub_tap_read_ask etype hf hs.le
  have he := ht.cost
  rwa [cost_tap _ hh.le, cost_request _ _ _ _ hs, ← map_add, Asymptotic.const_le, Nat.card_fin,
    ← sub_le_iff_le_add] at he

private theorem pot_ge_testPrice_add {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (emb : A →+* B) (n : ℕ)
    (hh : 0 < h) (hs : 0 < s) (hm : 0 < m) (ha : L.av m = 1) :
    I.mass*h*log m - (m-1 : ℝ)*s +
      testPrice L I (slotLabel L emb n) h (m*s) ≤ L.pot I h s := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨x,hx,hxp,hxs⟩ := L.branches hm ha
  choose y hy using fun k : Fin (_root_.OAI.NumberTheory.Beal.Seed.q p n) => IsAlgClosed.exists_pow_nat_eq (slot A k) hm
  have hyo (k) : IsOfFinOrder (y k) := by
    obtain ⟨d, hd, he⟩ := (slot_finOrder A k).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m*d, mul_pos hm hd, by rw [pow_mul, hy, he]⟩

  let g i (z : Fin m × Fin (_root_.OAI.NumberTheory.Beal.Seed.q p n)) := L.red i (x z.1) * L.red i (emb (y z.2))
  have hg : ∀ᶠ i in U B, ∀ z, slotLabel L emb n i z.2 = g i z ^ m := by
    apply eventually_all.mpr
    intro z
    filter_upwards [L.eventually_mem_S (hx z.1), eventually_root L emb (hyo z.2)] with i hx' hy'
    unfold g
    rw [slotLabel, mul_pow, ← L.red_pow hx', hxp, red_one, one_mul, ← L.red_pow hy',
      ← map_pow, hy]
  refine le_trans (add_le_add
    (testPrice_vandermonde L I hh hs (f := fun i j => L.red i (x j)) (eventually_sep L hx hxs))
    le_rfl) ?_
  refine le_trans ?_ (testPrice_le L I g h hs)
  refine testPrice_joint hs (by positivity) ?_ (fun i k => L.red i (emb (y k)⁻¹)) ?_
  · rw [request_congr hg]
    exact request_pow g hs.le m
  · apply eventually_all.mpr
    intro z
    filter_upwards [eventually_root L emb (hyo z.2),
      eventually_root L emb (inv_finOrder (hyo z.2))] with i h₁ h₂
    unfold g
    rw [mul_assoc, ← L.red_mul h₁ h₂, ← map_mul, mul_inv_cancel₀ (hyo z.2).isUnit.ne_zero,
      map_one, red_one, mul_one]

theorem ratio_lower (hh : 0 < h) (hs : 0 < s) (hm : 0 < m) (ha : L.av m = 1) :
    I.mass*h*log m - (m-1 : ℝ)*s ≤ L.pot I h s - L.pot I h (m*s) := by
  obtain ⟨emb⟩ := L.hasQbar
  rw [le_sub_iff_add_le]
  exact le_of_tendsto' (tendsto_const_nhds.add (tends_slot L I emb hh (by positivity)))
    (fun n => pot_ge_testPrice_add L I emb n hh hs hm ha)

theorem ratio_upper (hh : 0 < h) (hs : 0 < s) (hm : 0 < m) (ha : L.av m = 1) :
    L.pot I h s - L.pot I h (m*s) ≤ I.mass*h*log m + 2*((m-1 : ℝ)*s) := by
  let d J := L.pot J h s - L.pot J h (m*s)
  have hs' : 0 < (m : ℝ)*s := by positivity
  have hd : Angular d := (angular_pot L h hs).sub (angular_pot L h hs')
  have hlo (J) : J.mass*h*log m - (m-1 : ℝ)*s ≤ d J := ratio_lower L J hh hs hm ha
  let g D := d D - D.mass*h*log m
  have glim : Tendsto g atTop (𝓝 (boseCost h s - boseCost h (m*s) - 1*h*log m)) :=
    ((tends_pot L h hs).sub (tends_pot L h hs')).sub ((tends_mass.mul_const h).mul_const _)
  suffices g I - 2*((m-1 : ℝ)*s) ≤ 0 by
    dsimp only [g,d] at this
    linarith
  refine le_trans (ge_of_tendsto glim ?_) (sub_nonpos.mpr (by
    rw [one_mul]; exact boseCost_sub_nat_le hh.le hs hm))
  filter_upwards [eventually_split I] with D hD
  obtain ⟨J,K,E,h₁,h₂⟩ := hD
  dsimp only [g]
  rw [hd h₁, hd h₂, angular_mass h₁, angular_mass h₂]
  linarith [hlo J, hlo K]

omit [Costs] in
private theorem good_int (k : ℕ) : L.av ((p.val*k+1 : ℕ) : B) = 1 := by
  have hk : L.av (k : B) ≤ 1 := L.av_le_one (natCast_mem L.O _)
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, L.ultra.add_eq_right_of_lt, map_one]
  rw [map_mul, map_one]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (L.av.nonneg _) hk) L.av_p_lt

private theorem corr_mul_low (hh : 0 < h) (hs : 0 < s)
    (hm : 0 < m) (ha : L.av m = 1) :
    corr L I h s - 2*(m*s) ≤ corr L I h (m*s) := by
  unfold corr
  rw [log_mul (by positivity) hs.ne']
  linarith [ratio_upper L I hh hs hm ha]

private theorem corr_mul_up (hh : 0 < h) (hs : 0 < s)
    (hm : 0 < m) (ha : L.av m = 1) :
    corr L I h (m*s) ≤ corr L I h s + m*s := by
  unfold corr
  rw [log_mul (by positivity) hs.ne']
  linarith [ratio_lower L I hh hs hm ha]

omit [Costs] in
private theorem bounds (a t : ℝ) (ha : 0 < a) (hat : a ≤ t) :
    let k := ⌊(t/a - 1) / p.val⌋₊
    let m := p.val*k + 1
    t - p.val*a ≤ m*a ∧ m*a ≤ t := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  let b := (t/a - 1) / p.val
  have h₁ := (le_div_iff₀ hp).mp (Nat.floor_le (a := b)
    (div_nonneg (sub_nonneg.mpr ((one_le_div ha).mpr hat)) hp.le))
  have h₂ := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one b)
  dsimp only
  push_cast
  rw [sub_le_iff_le_add, ← add_mul, ← div_le_iff₀ ha, ← le_div_iff₀ ha]
  unfold b at *
  constructor <;> linarith

/-- A useful uniform quantitative version, comparing two positive
scores by taking prime-to-p multiples of a much smaller score. -/
theorem ratio_bound {t : ℝ} (hh : 0 < h) (hs : 0 < s) (ht : 0 < t) :
    L.pot I h t + I.mass*h*log t ≤ L.pot I h s + I.mass*h*log s + 2*s + t := by
  let n (i : ℕ) := p.val*i + 1
  let a i := s / (n i : ℝ)
  let m i := n ⌊(t/a i - 1) / p.val⌋₊
  let r i := (m i : ℝ) * a i
  have hn (i) : 0 < n i := Nat.succ_pos _
  have hn' (i) : 0 < (n i : ℝ) := by exact_mod_cast hn i
  have ha (i) : 0 < a i := div_pos hs (hn' _)
  have hr (i) : 0 < r i := mul_pos (hn' _) (ha i)
  have hnTop : Tendsto n atTop atTop :=
    tendsto_atTop_mono (f := id) (fun i => by dsimp [n] <;> nlinarith [p.property.pos]) tendsto_id
  have ha0 : Tendsto a atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hnTop)
  have he : ∀ᶠ i in atTop, t-p.val*a i ≤ r i ∧ r i ≤ t :=
    (ha0.eventually (ge_mem_nhds ht)).mono fun i => bounds _ _ (ha i)
  have hlo := (tendsto_const_nhds (x := t)).sub (ha0.const_mul (p.val : ℝ))
  rw [mul_zero, sub_zero] at hlo
  have hlim : Tendsto r atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
      (he.mono fun _ hi => hi.1) (he.mono fun _ hi => hi.2)
  refine le_of_tendsto (tendsto_const_nhds.add ((hlim.log ht.ne').const_mul _)) ?_
  filter_upwards [he] with i hi
  have hlow := corr_mul_low L I hh (ha i) (hn i) (good_int L i)
  have eq : (n i : ℝ)*a i = s := mul_div_cancel₀ _ (hn' i).ne'
  rw [eq] at hlow
  calc
    _ ≤ corr L I h (r i) := add_le_add (pot_anti L I h (hr i) hi.2) le_rfl
    _ ≤ corr L I h (a i) + r i := corr_mul_up L I hh (ha i) (hn _) (good_int L _)
    _ ≤ _ := add_le_add (sub_le_iff_le_add.mp hlow) hi.2

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_PriceAt
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.add_map _root_.OAI.NumberTheory.Beal.Cone.Body.add_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_map _root_.OAI.NumberTheory.Beal.Cone.Body.comap_shift _root_.OAI.NumberTheory.Beal.Cone.Body.comap_tap _root_.OAI.NumberTheory.Beal.Cone.Body.comap_taps _root_.OAI.NumberTheory.Beal.Cone.Body.comap_view _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_id _root_.OAI.NumberTheory.Beal.Cone.Body.map_map _root_.OAI.NumberTheory.Beal.Cone.Body.map_tap _root_.OAI.NumberTheory.Beal.Cone.Body.map_taps _root_.OAI.NumberTheory.Beal.Cone.Body.map_view _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_shift _root_.OAI.NumberTheory.Beal.Cone.Body.shift_tap _root_.OAI.NumberTheory.Beal.Cone.Body.shift_taps _root_.OAI.NumberTheory.Beal.Cone.Body.shift_view _root_.OAI.NumberTheory.Beal.Cone.Body.shift_zero _root_.OAI.NumberTheory.Beal.Cone.Body.sum_map _root_.OAI.NumberTheory.Beal.Cone.Body.sum_shift _root_.OAI.NumberTheory.Beal.Cone.Body.tap_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.tap_const _root_.OAI.NumberTheory.Beal.Cone.Body.taps_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.taps_empty _root_.OAI.NumberTheory.Beal.Cone.Body.taps_singleton _root_.OAI.NumberTheory.Beal.Cone.Body.view_add_self _root_.OAI.NumberTheory.Beal.Cone.Body.view_bot _root_.OAI.NumberTheory.Beal.Cone.Body.zero_map _root_.OAI.NumberTheory.Beal.Cone.Body.zero_shift _root_.OAI.NumberTheory.Beal.Cone.Leg.atSite_add _root_.OAI.NumberTheory.Beal.Cone.Leg.atSite_zero _root_.OAI.NumberTheory.Beal.Cone.Leg.comap_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.map_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.shift_atSite _root_.OAI.NumberTheory.Beal.Cone.Leg.tap_atSite _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.temp_add _root_.OAI.NumberTheory.Beal.Cone.temp_neg _root_.OAI.NumberTheory.Beal.Cone.temp_smul _root_.OAI.NumberTheory.Beal.Cone.temp_sub _root_.OAI.NumberTheory.Beal.Cone.temp_zero _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Cone.up_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K]

namespace Cone.PriceAt
variable (p : PriceAt K) {g : ℝ} (hg : 0 < g)

variable {X : Type} [Finite X] (L : Layout Plane X) (T : X → K)

theorem scale_val : (p.scale hg).price.val L T =
    scaleBot g⁻¹ (p.price.val (L.map (g • ·)) T) := by unfold scale; rfl

theorem scale_real : (p.scale hg).price.real L T =
    g⁻¹ * p.price.real (L.map (g • ·)) T := by
  rw [FlexPrice.real, scale_val, FlexPrice.real]
  cases p.price.val _ T <;> simp [scaleBot_coe]

end Cone.PriceAt
end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Beal_Mean_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section

namespace OAI.NumberTheory.Beal

namespace Mean

variable {X Y : Type*}

variable (m : Mean X)

lemma const_le {f : X → ℝ} {c : ℝ} (hf : Bdd f) (h : ∀ x, c ≤ f x) : c ≤ m f :=
  (m.const c).ge.trans (m.mono (.const c) hf h)

include m in
lemma nonempty : Nonempty X := by
  by_contra h
  have hz : (0 : ℝ) < 1 := zero_lt_one
  have hg : ∀ x : X, (1:ℝ) ≤ 0 := fun x => (h ⟨x⟩).elim
  exact hz.not_ge ((m.const_le (.const _) hg).trans (m.const 0).le)

/-! Helper forms of linearity for rewriting expressions under binders. -/

lemma sub (f g : X → ℝ) : m (fun x => f x - g x) = m f - m g := map_sub m f g

end Mean
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_System
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Gauss

open OAI.NumberTheory.Transcendence.Arith Cone Filter Topology

variable {K A B : Type} [Field K] [NumberField K] [Field A] [Field B]

namespace Arena
variable (a : Arena A B)

theorem scale_var (g r : ℝ) (n : ℕ) : (a.scale g).var r n = a.var (g*r) n := rfl

variable {ν : Type} [Finite ν]

theorem Generic.av_x {a : Arena A B} {p : PriceAt B} (h : a.Generic p)
    (w : ν → ℝ) (j : ν) : p.av (a.x w j) = Real.exp (-w j) := h _ _

theorem Generic.scale {a : Arena A B} {p : PriceAt B} (h : a.Generic p)
    {g : ℝ} (hg : 0 < g) : (a.scale g).Generic (p.scale hg) := by
  intro r n
  rw [scale_var, PriceAt.scale_av, h, ← Real.exp_mul]
  congr 1
  field_simp

end Arena

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Trial
attribute [-instance] _root_.OAI.NumberTheory.Beal.Cone.Body.instAdd _root_.OAI.NumberTheory.Beal.Cone.Body.instAddCommMonoid _root_.OAI.NumberTheory.Beal.Cone.Body.instIsOrderedAddMonoid _root_.OAI.NumberTheory.Beal.Cone.Body.instPartialOrder _root_.OAI.NumberTheory.Beal.Cone.Body.instZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss

open OAI.NumberTheory.Transcendence.Arith Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators

namespace Trial

variable {A B K ν X : Type} [Field A] [Field B] [Field K]
variable (T : Trial A ν X)

variable [Finite ν] (a : Arena A B) (p : PriceAt B) (w : ν → ℝ) (s : T.S)

theorem gen_leg : (T.leg a p w s).Gen (fun k x => a.eval w (T.coeff s k x)) := rfl

end Trial
end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Valid
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Arith Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators

variable {K A B : Type} [Field K] [NumberField K] [Field A] [Field B] {i : K →+* A}
variable {ν X : Type} [Finite ν] [Finite X]

namespace Trial

variable (T : Trial A ν X) (a : Arena A B) (p : PriceAt B) (w : ν → ℝ)

theorem body_sep : (T.body a p w).Sep :=
  (Body.sep_view (V := T.tap) (fun _ _ => T.sep _ _)).add_right _

end Trial

end OAI.NumberTheory.Beal.Gauss
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Mean_Refine
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Beal.Mean
open Filter Topology

section Barrier

variable {I : Type} (U : Ultrafilter I) {X : I → Type}

private theorem barrier
    (m : ∀ i, Mean (X i)) (B : ∀ i, X i → ℝ) (hb : ∀ i, Bdd (B i))
    (hn : ∀ i x, 0 ≤ B i x)
    (h0 : Tendsto (fun i => m i (B i)) U (𝓝 0)) :
    ∃ M : Mean (Space U B),
      ∀ (f : ∀ i, X i → ℝ), (∀ i, Bdd (f i)) → (∀ i x, 0 ≤ f i x) →
      ∀ g : Space U B → ℝ, Bdd g →
      (∀ z, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, g z ≤ f i (z.val i) + ε) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, M g ≤ m i (f i) + ε := by
  let S : Set (Space U B → ℝ) :=
    {h | Bdd h ∧ ∃ (f : ∀ i, X i → ℝ) (c : ℝ),
      (∀ i, Bdd (f i)) ∧ (∀ i x, 0 ≤ f i x) ∧
      (∀ᶠ i in U, m i (f i) ≤ c) ∧
      (∀ z, ∀ᶠ i in U, c ≤ h z + f i (z.val i))}
  have hz : 0 ∈ S := by
    refine ⟨Bdd.const _, fun i => 0, 0, fun i => Bdd.const _, fun i x => le_rfl, ?_, ?_⟩
    · exact Eventually.of_forall (fun i => (map_zero _).le)
    · simp
  have ha : ∀ h ∈ S, ∀ h' ∈ S, h + h' ∈ S := by
    rintro h ⟨bh,f,c,b,n,l,r⟩ h' ⟨bh',f',c',b',n',l',r'⟩
    refine ⟨bh.add bh', fun i => f i + f' i, c+c', fun i => (b i).add (b' i),
      fun i x => add_nonneg (n i x) (n' i x), ?_, ?_⟩
    · filter_upwards [l,l'] with i hi hi'
      rw [map_add]
      exact add_le_add hi hi'
    · intro z
      filter_upwards [r z, r' z] with i hi hi'
      exact (add_le_add hi hi').trans (add_add_add_comm ..).le
  have hw : ∀ h ∈ S, ∀ ε : ℝ, 0 < ε → ∃ z, 0 ≤ h z + ε := by
    rintro h ⟨-,f,c,b,n,l,r⟩ ε hε
    have pick (i) : ∃ x, f i x + B i x < m i (f i) + m i (B i) + ε/2 := by
      by_contra! h
      have hle := (m i).const_le ((b i).add (hb i)) h
      rw [map_add] at hle
      linarith only [hle,hε]
    choose x hx using pick
    have bd : ∀ᶠ i in U, f i (x i) + B i (x i) ≤ c+ε := by
      filter_upwards [l, h0.eventually (ge_mem_nhds (half_pos hε))] with i hi hb
      linarith only [hx i, hi, show m i (B i) ≤ ε/2 from hb]
    let z : Space U B := ⟨x,c+ε,bd.mono fun i h =>
      (le_add_of_nonneg_left (n i _)).trans h⟩
    obtain ⟨i,hi,ri⟩ := (bd.and (r z)).exists
    refine ⟨z, ?_⟩
    change c ≤ h z + f i (x i) at ri
    linarith only [hi,ri,hn i (x i)]
  obtain ⟨M,hM⟩ := solve S hz
    (fun _ h _ h' => ⟨_,ha _ h _ h',fun _ => le_rfl⟩) hw (fun _ h => h.1)
  refine ⟨M, fun f b n g bg r ε hε => ?_⟩
  by_contra h
  have freq : ∃ᶠ i in U, ¬ M g ≤ m i (f i) + ε := not_eventually.mp h
  have low : ∀ᶠ i in U, m i (f i) ≤ M g - ε :=
    (Ultrafilter.frequently_iff_eventually.mp freq).mono fun i hi =>
      le_sub_iff_add_le.mpr (not_le.mp hi).le
  have hh : (fun z => (M g - ε/2) - g z) ∈ S := by
    refine ⟨(Bdd.const _).sub bg, f, M g - ε, b, n, low, ?_⟩
    intro z
    filter_upwards [r z _ (half_pos hε)] with i hi
    linarith only [hi]
  have hle := hM _ hh
  rw [M.sub, M.const] at hle
  linarith only [hle,hε]

end Barrier

variable {J P : Type} {Y : P → J → Type}

theorem curry_neBot (F : Filter J) (G : Filter P) [F.NeBot] [G.NeBot] :
    (F.curry G).NeBot := by
  apply Filter.neBot_iff.mpr
  intro h
  have hf : ∀ᶠ _ in F.curry G, False := by rw [h]; simp
  obtain ⟨_,he⟩ := (eventually_curry_iff.mp hf).exists
  obtain ⟨_,hne⟩ := he.exists
  exact hne

theorem exists_refinement (F : Filter J) (m : ∀ p j, Mean (Y p j)) [F.NeBot] :
    Nonempty (Refinement F m) := by
  classical
  let Q (p) := {f : ∀ j, Y p j → ℝ //
    (∀ j, Bdd (f j)) ∧ (∀ j y, 0 ≤ f j y) ∧ Tendsto (fun j => m p j (f j)) F (𝓝 0)}
  have qne (p) : Nonempty (Q p) :=
    ⟨fun j => 0, fun j => Bdd.const _, fun j y => le_rfl, by simp⟩
  have qdir (p) : IsDirectedOrder (Q p) := by
    constructor
    rintro ⟨f,b,n,h⟩ ⟨g,c,n',k⟩
    refine ⟨⟨f+g, fun j => (b j).add (c j),
      fun j y => add_nonneg (n j y) (n' j y), ?_⟩,
      fun j y => le_add_of_nonneg_right (n' j y), fun j y => le_add_of_nonneg_left (n j y)⟩
    simpa only [Pi.add_apply,map_add,add_zero] using h.add k
  have qd : IsDirectedOrder (∀ p, Q p) := by
    constructor
    intro x y
    choose z hx hy using fun p => exists_ge_ge (x p) (y p)
    exact ⟨z,hx,hy⟩
  let I := (∀ p, Q p) × J
  let G : Filter I := atTop.curry F
  have : G.NeBot := curry_neBot _ _
  let U := Ultrafilter.of G
  have hu : (U : Filter I) ≤ G := Ultrafilter.of_le _
  have t₁ : Tendsto Prod.fst (U : Filter ((∀ p, Q p) × J)) atTop :=
    tendsto_fst.mono_left (hu.trans curry_le_prod)
  have t₂ : Tendsto Prod.snd (U : Filter ((∀ p, Q p) × J)) F :=
    tendsto_snd.mono_left (hu.trans curry_le_prod)
  let B (p) (i : I) := (i.1 p).val i.2
  have hB (p) : Tendsto (fun i => m p _ (B p i)) U (𝓝 0) := by
    intro s hs
    apply hu
    apply mem_curry_iff.mpr
    exact Eventually.of_forall fun q => (q p).property.2.2 hs
  choose M hM using fun p => barrier U (fun i => m p _) (B p)
    (fun i => (i.1 p).property.1 i.2) (fun i => (i.1 p).property.2.1 i.2) (hB p)
  refine ⟨⟨I,U, Prod.snd, t₂, (fun p => Space U (B p)), (fun z => z.val), M, ?_, hM _⟩⟩
  rintro p ⟨z,c,hc⟩ f b n h
  change Tendsto (fun i => f _ (z i)) U (𝓝 0)
  refine tendsto_order.2 ⟨fun _ hn => Eventually.of_forall fun i => lt_of_lt_of_le hn (n _ _), ?_⟩
  intro ε hε
  obtain ⟨a,ha,hac⟩ : ∃ a : ℝ, 0 < a ∧ c < a * ε := by
    obtain ⟨a,ha⟩ := exists_gt (max 0 (c/ε))
    exact ⟨a,(max_lt_iff.mp ha).1, (div_lt_iff₀ hε).mp (max_lt_iff.mp ha).2⟩
  let g : Q p := ⟨fun j => a • f j, fun j => (b j).smul a,
    fun j y => mul_nonneg ha.le (n j y), by
      simpa only [map_smul,smul_eq_mul,mul_zero] using h.const_mul a⟩
  let q := Function.update (Classical.arbitrary (∀ p, Q p)) p g
  filter_upwards [t₁.eventually (eventually_ge_atTop q), hc] with i hi he
  have hgi := hi p
  rw [show q p = g from Function.update_self ..] at hgi
  exact lt_of_mul_lt_mul_left (((hgi i.2 (z i)).trans he).trans_lt hac) ha.le

end OAI.NumberTheory.Beal.Mean
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Zoom
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Existence of a simultaneous zoom

An abstract refinement lemma applied to all laws (thermal and cold-simulating)
simultaneously, over an iterated-limit filter.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Arith Filter Topology

theorem exists_zoom {K A : Type} [Field K] [NumberField K] [Field A]
    {i : K →+* A} (S : System i) : Nonempty (Zoom S) := by
  let F : Filter (ℕ × ℕ) := atTop.curry atTop
  have : F.NeBot := Mean.curry_neBot _ _
  let b (x : ℕ × ℕ) := x.1 + 1
  let t (m : ℕ) : ℝ := 1 / (m+1 : ℝ)
  have tp (m) : 0 < t m := by unfold t; positivity
  have tt : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have tt' : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tt, Eventually.of_forall tp⟩
  have tb : Tendsto b F atTop :=
    (tendsto_add_atTop_nat 1).comp (tendsto_fst.mono_left curry_le_prod)
  have prod : Tendsto (fun x => b x * t x.2) F (𝓝 0) := by
    intro s hs
    apply mem_curry_iff.mpr
    refine Eventually.of_forall fun n => ?_
    have h := tt.const_mul (↑(n+1) : ℝ)
    rw [mul_zero] at h
    exact h hs
  let r (o : Option ℝ) (x : ℕ × ℕ) := o.elim (t x.2) (fun κ => κ / b x)
  obtain ⟨R⟩ := Mean.exists_refinement F
    (fun (p : FinPlace K × Option ℝ) x => S.mean p.1 (r p.2 x))
  let z (v) := Classical.choice (R.mean (v, none)).nonempty
  refine ⟨{
    I := R.I
    U := R.U
    b := b ∘ R.index
    b_pos := fun _ => Nat.succ_pos _
    tendsto_b := tb.comp R.tendsto
    t := fun j => t (R.index j).2
    t_pos := fun _ => tp _
    tendsto_t := prod.comp R.tendsto
    cold := fun v => R.pr (z v)
    calm_cold := ?_
    Z := fun v κ => R.Z (v,some κ)
    pr := fun {v κ} => R.pr (p := (v,some κ))
    mean := fun v κ => R.mean (v,some κ)
    calm := ?_
    fatou := fun {v κ} f hb hn {g} hg h =>
      R.fatou (p := (v,some κ)) f hb hn g hg h
  }⟩
  · intro v f hb hn h
    refine R.calm (z v) (fun x => f (b x) (t x.2))
      (fun x => hb _ (Nat.succ_pos _) _ (tp _))
      (fun x => hn _ (Nat.succ_pos _) _ (tp _)) ?_
    intro s hs
    apply mem_curry_iff.mpr
    exact Eventually.of_forall fun n => ((h _ (Nat.succ_pos n)).comp tt') hs
  · intro v κ y f hb hn h
    exact R.calm (p := (v,some κ)) y (fun x => f (b x))
      (fun x => hb _ (Nat.succ_pos _))
      (fun x => hn _ (Nat.succ_pos _)) (h.comp tb)

end OAI.NumberTheory.Beal.Gauss
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Calm
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Calm comparison consequences for integral trials. -/

set_option autoImplicit false
section

namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Arith Filter Topology

variable {K A : Type} [Field K] [NumberField K] [Field A] {i : K →+* A}
variable {S : System i}

namespace System.Valid

variable {ν X : Type} [Finite ν] [Finite X] [Nonempty X]
variable (h : S.Valid)
include h

theorem dominated (T : Trial A ν X) (w : ν → ℝ) {v t} (ht : 0 < t) (s : S.Ω v t) :
    T.price S.arena (S.lab s) w ≤ S.coldPrice T w :=
  sub_nonneg.mp (h.nonneg T w ht s)

theorem mean_tendsto {D : Type*} {l : Filter D}
    (T : Trial A ν X) (v : FinPlace K) (w : D → ν → ℝ)
    {t : D → ℝ} (ht : Tendsto t l (𝓝[>] 0)) :
    Tendsto (fun d => S.mean v (t d) (S.loss T (w d))) l (𝓝 0) := by
  obtain ⟨c,hc⟩ := h.bound T v
  obtain ⟨ht,hpos⟩ := tendsto_nhdsWithin_iff.mp ht
  have hub := ht.mul_const c
  rw [zero_mul] at hub
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
  · filter_upwards [hpos] with d hd
    exact (S.mean v _).nonneg (h.bdd T _ _ hd) (h.nonneg T _ hd)
  · exact hpos.mono fun d hd => hc _ _ hd

end System.Valid

namespace Zoom

variable (Q : Zoom S)

theorem loss_cold (h : S.Valid) (v : FinPlace K)
    {ν X : ℕ → Type} [∀ n, Finite (ν n)] [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
    (T : ∀ n, Trial A (ν n) (X n)) (w : ∀ n, ν n → ℝ) :
    Tendsto (fun j => S.loss (T (Q.b j)) (w (Q.b j)) (Q.cold v j)) Q.U (𝓝 0) :=
  Q.calm_cold (v := v) (fun n _ => S.loss (T n) (w n))
    (fun _ _ _ ht => h.bdd _ _ _ ht) (fun _ _ _ ht => h.nonneg _ _ ht)
    (fun n _ => h.mean_tendsto _ _ (fun _ => w n) tendsto_id)

end Zoom
end OAI.NumberTheory.Beal.Gauss
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_LocalModel
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## ZLabs for Gauss zooms

Links empirical product formula prices to zoom laboratories.
-/

set_option autoImplicit false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open OAI.NumberTheory.Transcendence.Arith Filter Topology

variable {K : Type} [Field K] [NumberField K]

namespace Gauss
variable {A : Type} [Field A] {i : K →+* A}

variable [CharZero A] [IsAlgClosed A]

namespace Zoom
variable {S : System i} (Q : Zoom S)

theorem coldLab_price (v : FinPlace K) (j : Q.I) :
    ((Q.coldLab v).lab j).toPriceAt = S.lab (Q.cold v j) := rfl

end Zoom
end Gauss

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Gauss_Scale
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_power _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_tap _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.Leg.power_const _root_.OAI.NumberTheory.Beal.Cone.Leg.power_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero _root_.OAI.NumberTheory.Beal.Degree.Lines.act_one _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## Scaling trials
-/

set_option autoImplicit false

section
namespace OAI.NumberTheory.Beal.Gauss
open OAI.NumberTheory.Transcendence.Tensor Cone OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology

variable {A B ν X : Type} [Field A] [Field B]

namespace MatchBody

variable {p q : PriceAt B}

theorem add {b b' : Body p.lab X} {c c' : Body q.lab X} :
    MatchBody b c → MatchBody b' c' → MatchBody (b+b') (c+c') := by
  rintro ⟨t,h,k⟩ ⟨t',h',k'⟩
  exact ⟨_,h.add h',k.add k'⟩

theorem sum {J : Type*} {b : J → Body p.lab X} {c : J → Body q.lab X}
    (s : Finset J) (h : ∀ j ∈ s, MatchBody (b j) (c j)) :
    MatchBody (∑ j ∈ s, b j) (∑ j ∈ s, c j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨_,Body.zero_gen,Body.zero_gen⟩
  | insert j s hn ih =>
    rw [Finset.sum_insert hn, Finset.sum_insert hn]
    exact (h j (by simp)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem leg {J : Type} [Finite J] {m : Leg p.lab X} {n : Leg q.lab X}
    {f : J → X → B} (hm : m.Gen f) (hn : n.Gen f) (a : Plane) :
    MatchBody (m.atSite a) (n.atSite a) :=
  ⟨_,hm.atSite a,hn.atSite a⟩

variable [Finite X]

theorem view (V : View Plane X) : MatchBody (Body.view p.lab V) (Body.view q.lab V) :=
  ⟨_,Body.view_gen _ _,Body.view_gen _ _⟩

variable [Costs] {g : ℝ} {hg : 0 < g}

theorem ord_scale {b : Body (p.scale hg).lab X} {c : Body p.lab X}
    (h : MatchBody b c) : b.ord = g⁻¹ * (c.map (g • ·)).ord := by
  obtain ⟨t,h,k⟩ := h
  rw [Costs.ord_eq h, Costs.ord_eq (k.map _)]
  exact PriceAt.scale_real _ _ _ _

theorem cost_scale [Nonempty X] {b : Body (p.scale hg).lab X} {c : Body p.lab X}
    (h : MatchBody b c) (hb : b.Sep) (hc : c.Sep) (E : Env X) :
    b.cost E = g⁻¹ * (c.map (g • ·)).cost E := by
  obtain ⟨R,rfl⟩ := E.rows_exists
  have ht : Tendsto (fun r => g*r) atTop atTop := tendsto_id.const_mul_atTop hg
  refine tendsto_nhds_unique (Costs.tendsto_cost R hb) ?_
  refine (((Costs.tendsto_cost R (hc.map _)).comp ht).const_mul g⁻¹).congr (fun r => ?_)
  have h' : MatchBody (b.backed R r) (c.backed R r) := h.add (view _)
  have e : (R.backs r).map (g • ·) = R.backs (g*r) := by
    simp only [Rows.backs, View.map_map, Function.comp_def, smul_smul]
  dsimp only [Function.comp_apply]
  rw [h'.ord_scale]
  simp only [Body.backed, Body.add_map, Body.map_view, e]
  rw [mul_sub, mul_assoc g r, inv_mul_cancel_left₀ hg.ne']

end MatchBody

variable [Costs] [Finite X] [Nonempty X]

theorem Trial.price_scale [Finite ν]
    (T : Trial A ν X) (a : Arena A B) (p : PriceAt B) (w : ν → ℝ)
    {g : ℝ} (hg : 0 < g) :
    T.price (a.scale g) (p.scale hg) w = g⁻¹ * (T.scale g).price a p (g • w) := by
  have h : MatchBody (T.body (a.scale g) (p.scale hg) w) (T.body a p (g • w)) := by
    unfold body
    refine (MatchBody.view T.tap).add (MatchBody.sum _ fun s _ => ?_)
    exact MatchBody.leg (T.gen_leg _ _ _ _) (T.gen_leg _ _ _ _) _
  have e : (T.body a p (g • w)).map (g • ·) = (T.scale g).body a p (g • w) := by
    simp only [body, Body.add_map, Body.sum_map, Body.map_view, Leg.map_atSite]; rfl
  rw [Trial.price, h.cost_scale (T.body_sep ..) (T.body_sep ..), e]
  rfl

end OAI.NumberTheory.Beal.Gauss
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Universality
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Degree.Lines.act_one _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter Gauss
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Topology

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]

theorem trial_scale (I : Sector) (b h g : ℝ) :
    (trial A I b h).scale g = trial A I b (g*h) := by
  unfold trial Trial.scale
  simp [up_mul, View.map_copy]

variable [Costs] {s : ℝ}

theorem trial_bounds (L : LocalModel B p) {P : PriceAt B} (e : L.toPriceAt = P)
    {a : Arena A B} (ha : a.Generic P) (I : Sector) (b h : ℝ) (hs : 0 < s) :
    L.pot I h s - Seed.loss p h b s ≤
      (trial A I b h).price a P (fun _ => s) ∧
    (trial A I b h).price a P (fun _ => s) ≤ L.pot I h s := by
  subst P
  let T := trial A I b h
  let w (_ : Unit) := s
  let u := a.x w ()
  let c (x : Seed b) := a.emb (Seed.value A x)
  have hu : L.av u = Real.exp (-s) := ha.av_x _ _
  have hc (x) : c x ∈ L.O :=
    L.mem_O_of_isIntegral ((Seed.value_integral A x).map a.emb.toIntAlgHom)
  have leg : T.leg a L.toPriceAt w () = Leg.power L.lab (fun x => u * c x) := by
    refine (T.gen_leg ..).unique ?_
    have ev : (fun k x => a.eval w (T.coeff () k x)) =
        (fun k : Fin (Nat.card (Seed b)) => (fun x => u * c x) ^ k.val) := by
      funext k x
      simp [T, trial, u, c]
    rw [ev]
    refine Leg.gen_power_card (fun x => ?_)
    change L.av (u * c x) ≤ 1
    rw [map_mul, hu]
    exact (mul_le_of_le_one_left (L.av.nonneg _) (Real.exp_le_one_iff.mpr (by linarith))).trans (L.av_le_one (hc x))
  have body : T.body a L.toPriceAt w = Body.tap L.lab 0 id +
      (Leg.power L.lab (fun x => u * c x)).atSite (up h) := by
    unfold Trial.body
    let : Unique T.S := (inferInstance : Unique Unit)
    rw [Fintype.sum_unique]
    erw [leg]
    rfl
  have eq : (request L I (seedLabel L a.emb b) h s).cost =
      Asymptotic.const (U B) (T.price a L.toPriceAt w) := by
    rw [Trial.price, body, ← Asymptotic.mk_const]
    exact ((queryLaws L).realizes_read_ask (x := fun _ => c)
      (etype.and (eventually_all.mpr fun x => L.eventually_mem_S (hc x))) hu hs.le).cost
  constructor
  · have hq := ask_seed L I a.emb h b hs
    rw [eq, ← map_add, ← zero_add (up h), cap_ask_eq L I 0 h hs, Asymptotic.const_le] at hq
    exact sub_le_iff_le_add.mpr hq
  · have hq := cost_request_le L I (seedLabel L a.emb b) h hs
    rw [eq, Asymptotic.const_le] at hq
    exact hq

theorem trial_limit (L : LocalModel B p) {P : PriceAt B} (e : L.toPriceAt = P)
    {a : Arena A B} (ha : a.Generic P) (I : Sector) (h : ℝ) (hs : 0 < s) :
    Tendsto (fun b => (trial A I b h).price a P (fun _ => s)) atTop (𝓝 (L.pot I h s)) := by
  have lo : Tendsto (fun b => L.pot I h s - Seed.loss p h b s) atTop (𝓝 (L.pot I h s - 0)) := by
    refine tendsto_const_nhds.sub (tends_seed_loss p h tendsto_id hs ?_)
    filter_upwards [eventually_ge_atTop 1] with b hb
    exact le_mul_of_one_le_left hs.le hb
  rw [sub_zero] at lo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo tendsto_const_nhds
    (fun b => (trial_bounds L e ha I b h hs).1) (fun b => (trial_bounds L e ha I b h hs).2)

theorem scale_eq {p'} (L : LocalModel B p) (L' : LocalModel B p') {g} (hg : 0 < g)
    (e : L'.toPriceAt = L.toPriceAt.scale hg) : L.μ = L'.μ := by
  funext I
  rw [μ_def, μ_def]
  congr 1
  funext h
  obtain ⟨emb⟩ := L.hasQbar
  let a : Arena (AlgebraicClosure ℚ) B := ⟨emb, fun r _ => L.lab.scl r⟩
  have ha : a.Generic L.toPriceAt := fun r _ => L.lab.av_scl r
  have hlim := (trial_limit L rfl ha I (g*h) (mul_pos hg one_pos)).const_mul g⁻¹
  rw [pot_scale L I h one_pos hg, inv_mul_cancel_left₀ hg.ne'] at hlim
  have hlim' := trial_limit L' e (ha.scale hg) I h one_pos
  simp_rw [Trial.price_scale, trial_scale] at hlim'
  exact tendsto_nhds_unique hlim hlim'

variable {K : Type} [Field K] [NumberField K] {i : K →+* A} {S : System i}
    (Q : Zoom S) (v : FinPlace K)

theorem tends_limitPot (I : Sector) (h : ℝ) (hs : 0 < s) :
    Tendsto (fun j => (colder Q v j).pot I h s) Q.U (𝓝 (limitPot Q v I h s)) := by
  apply tendsto_nhds_limUnder
  exact ((isCompact_Icc (a := 0) (b := boseCost h s)).ultrafilter_le_nhds'
    (Q.U.map fun j => (colder Q v j).pot I h s)
    (show ∀ᶠ j in Q.U.toFilter, (colder Q v j).pot I h s ∈ Set.Icc 0 (boseCost h s) from .of_forall fun j =>
      ⟨pot_nonneg (colder Q v j) I h hs, pot_le _ _ _ hs⟩)).imp fun _ => And.right

theorem angular_limitPot (h : ℝ) (hs : 0 < s) :
    Angular (fun I => limitPot Q v I h s) := by
  intro I J R he
  apply tendsto_nhds_unique (tends_limitPot Q v I h hs)
  exact ((tends_limitPot Q v J h hs).add (tends_limitPot Q v R h hs)).congr
    fun j => (angular_pot (colder Q v j) h hs he).symm

variable (hv : S.Valid) {v' : FinPlace K} {t : ℝ} (ht : 0 < t)
    (z : S.Ω v' t) (L : LocalModel S.B p) (e : L.toPriceAt = S.lab z)
include hv ht z e

/-- Every potential in this Gauss system is under this limiting potential:
use domination for trials and the cold-emulation property. -/
theorem le_limitPot (I : Sector) (h : ℝ) (hs : 0 < s) :
    L.pot I h s ≤ limitPot Q v I h s := by
  let T (n : ℕ) := trial A I n h
  let w (_ : Unit) := s
  have lhs := (trial_limit L e (S.generic_lab z) I h hs).comp Q.tendsto_b_real
  have rhs := (tends_limitPot Q v I h hs).add (Q.loss_cold hv v T (fun _ => w))
  rw [add_zero] at rhs
  refine le_of_tendsto_of_tendsto' lhs rhs (fun j => ?_)
  apply (hv.dominated (T (Q.b j)) w ht z).trans
  rw [System.loss, ← add_sub_assoc, add_sub_right_comm, le_add_iff_nonneg_left, sub_nonneg]
  exact (trial_bounds (colder Q v j) (Q.coldLab_price v j) (S.generic_lab _) I _ h hs).2

/-- Domination forces equality by semicircle conservation. -/
theorem μ_eq_limit : L.μ = fun I => BoseDist.zoom (fun h => limitPot Q v I h 1) := by
  funext I
  rw [μ_def]
  congr 1
  funext h
  have hlo (J) := le_limitPot Q v hv ht z L e J h one_pos
  refine le_antisymm (hlo I) (sub_nonpos.mp ?_)
  have hlim := (tendsto_const_nhds (x := boseCost h 1)).sub (tends_pot L h one_pos)
  rw [sub_self] at hlim
  refine ((angular_limitPot Q v h one_pos).sub (angular_pot L h one_pos)).le_of_tendsto
    (fun J => sub_nonneg.mpr (hlo J)) (fun J => ?_) hlim I
  exact sub_le_sub (le_of_tendsto' (tends_limitPot Q v J h one_pos)
    (fun _ => pot_le _ _ _ one_pos)) le_rfl

end OAI.NumberTheory.Beal.LocalModel.BoseImpl

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

theorem universality [Cone.Costs] : UnivBose where
  μ_eq_of_scale := scale_eq
  μ_eq := by
    intro _ _ _ _ _ _ _ _ S hv v _ _ _ ht ht' z z' _ _ L L' e e'
    obtain ⟨Q⟩ := Gauss.exists_zoom S
    rw [μ_eq_limit Q v hv ht z L e, μ_eq_limit Q v hv ht' z' L' e']

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Regular
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Set Filter Real
open scoped Topology

variable {F G : ℝ → ℝ} {x : ℝ}

private theorem diff_of_sum (hF : ConvexOn ℝ univ F) (hG : ConvexOn ℝ univ G)
    (h : Differentiable ℝ (F + G)) : Differentiable ℝ F := by
  intro x
  have hx : x ∈ interior (univ : Set ℝ) := by simp
  have l := hF.hasDerivWithinAt_leftDeriv_of_mem_interior hx
  have r := hF.hasDerivWithinAt_rightDeriv_of_mem_interior hx
  have dl := (uniqueDiffWithinAt_Iio x).eq_deriv _
    ((h x).hasDerivAt.hasDerivWithinAt)
    (l.add (hG.hasDerivWithinAt_leftDeriv_of_mem_interior hx))
  have dr := (uniqueDiffWithinAt_Ioi x).eq_deriv _
    ((h x).hasDerivAt.hasDerivWithinAt)
    (r.add (hG.hasDerivWithinAt_rightDeriv_of_mem_interior hx))
  have e : derivWithin F (Iio x) x = derivWithin F (Ioi x) x := by
    linarith [hF.leftDeriv_le_rightDeriv_of_mem_interior hx,
      hG.leftDeriv_le_rightDeriv_of_mem_interior hx]
  refine HasDerivAt.differentiableAt (hasDerivAt_iff_tendsto_slope_left_right.mpr
    ⟨(hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp l, ?_⟩)
  rw [e]
  exact (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp r

/-- Convergence of derivatives by secant squeezing. -/
theorem deriv_limit {Z : Type*} {l : Filter Z} {f : Z → ℝ → ℝ} {d y : Z → ℝ} {a : ℝ}
    (hf : ∀ᶠ i in l, ConvexOn ℝ univ (f i) ∧ HasDerivAt (f i) (d i) (y i))
    (hF : HasDerivAt F a x)
    (h : ∀ᶠ t in 𝓝 x, Tendsto (fun i => f i t) l (𝓝 (F t)))
    (hy : Tendsto y l (𝓝 x))
    (hv : Tendsto (fun i => f i (y i)) l (𝓝 (F x))) :
    Tendsto d l (𝓝 a) := by
  obtain ⟨L,R⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hF
  have slopes : ∀ᶠ t in 𝓝 x, t ≠ x →
      Tendsto (fun i => slope (f i) (y i) t) l (𝓝 (slope F x t)) := by
    filter_upwards [h] with t ht ne
    simp_rw [slope_def_field]
    exact (ht.sub hv).div (tendsto_const_nhds.sub hy) (sub_ne_zero.mpr ne)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨t,st,bt,tx⟩ := ((slopes.filter_mono nhdsWithin_le_nhds).and
      ((L.eventually (lt_mem_nhds hb)).and self_mem_nhdsWithin)).exists
    filter_upwards [hf, hy.eventually (lt_mem_nhds tx), (st tx.ne).eventually (lt_mem_nhds bt)]
      with i hi yi si
    apply si.trans_le
    rw [slope_comm]
    exact hi.1.slope_le_of_hasDerivAt trivial trivial yi hi.2
  · intro b hb
    obtain ⟨t,st,tb,xt⟩ := ((slopes.filter_mono nhdsWithin_le_nhds).and
      ((R.eventually (gt_mem_nhds hb)).and self_mem_nhdsWithin)).exists
    filter_upwards [hf, hy.eventually (gt_mem_nhds xt), (st xt.ne').eventually (gt_mem_nhds tb)]
      with i hi yi si
    exact (hi.1.le_slope_of_hasDerivAt trivial trivial yi hi.2).trans_lt si

theorem Radial.mono_deriv (h : Radial F) : Monotone (deriv F) :=
  fun _ _ => h.convex.monotoneOn_deriv (fun x _ => h.diff x) trivial trivial

theorem Radial.cont_deriv (h : Radial F) : Continuous (deriv F) :=
  continuous_iff_continuousAt.mpr fun x =>
    deriv_limit (f := fun _ => F)
      (Eventually.of_forall fun y => ⟨h.convex, (h.diff y).hasDerivAt⟩)
      (h.diff x).hasDerivAt
      (Eventually.of_forall fun _ => tendsto_const_nhds) tendsto_id
      (h.diff x).continuousAt

theorem Radial.deriv_zero (h : Radial F) (hx : x ≤ 0) : deriv F x = 0 :=
  (uniqueDiffWithinAt_Iio x).eq_deriv _ (h.diff x).hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const x (Iio x) (0 : ℝ)).congr
      (fun _ hy => h.nonpos (le_trans hy.le hx)) (h.nonpos hx))

private theorem gap (hx : 0 < x) : 0 < 1 - q x :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr hx)))

private theorem dq (hx : 0 < x) : HasDerivAt q (q x * x⁻¹ ^ 2) x := by
  unfold q
  simpa using (hasDerivAt_inv hx.ne').neg.exp

private theorem dc (hx : 0 < x) : HasDerivAt cost (d x) x := by
  have l := ((dq hx).const_sub 1).log (gap hx).ne'
  refine (((hasDerivAt_id' x).neg.mul l).congr_deriv ?_).congr_of_eventuallyEq ?_
  · have := gap hx
    dsimp [d]
    field_simp
  · filter_upwards [lt_mem_nhds hx] with t ht
    rw [cost, boseCost_of_nonneg ht.le]
    simp [q, neg_div]

private theorem dd (hx : 0 < x) : HasDerivAt d (q x / (x ^ 3 * (1 - q x)^2)) x := by
  have q' := (dq hx).const_sub 1
  have := gap hx
  refine ((q'.log this.ne').neg.add
    ((dq hx).div ((hasDerivAt_id' x).mul q') (mul_pos hx this).ne')).congr_deriv ?_
  dsimp
  field_simp
  ring

private theorem bound_dd (hx : 0 < x) : q x / (x ^ 3 * (1 - q x)^2) * x ≤ 1 := by
  let t := x⁻¹ / 2
  have h := self_le_sinh_iff.mpr (show 0 ≤ t by unfold t; positivity)
  have id : exp (-t) ^ 2 = q x := by
    rw [sq, ← exp_add, q]; congr 1; unfold t; ring
  have h' : exp (-t) ≤ x * (1 - q x) := by
    rw [sinh_eq] at h
    rw [← id]
    calc
      exp (-t) = x * exp (-t) * (2*t) := by unfold t; field_simp
      _ ≤ x * exp (-t) * (exp t - exp (-t)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by rw [mul_assoc, mul_sub (exp (-t)), ← exp_add, neg_add_cancel, exp_zero, sq]
  have h2 := pow_le_pow_left₀ (exp_pos _).le h' 2
  rw [id, mul_pow] at h2
  have := gap hx
  field_simp
  exact h2

private theorem mono_d : Monotone (fun x => x - d (exp x)) :=
  monotone_of_hasDerivAt_nonneg
    (fun x => (hasDerivAt_id' x).sub ((dd (exp_pos x)).comp x (hasDerivAt_exp x)))
    (fun x => sub_nonneg.mpr (bound_dd (exp_pos x)))

private theorem cost_diff : Differentiable ℝ cost := by
  intro x
  rcases lt_trichotomy x 0 with hn|rfl|hp
  · refine DifferentiableAt.congr_of_eventuallyEq
      (differentiableAt_const (0 : ℝ)) ?_
    filter_upwards [gt_mem_nhds hn] with t ht
    exact boseCost_of_nonpos ht.le _
  · apply HasDerivAt.differentiableAt (f' := (0:ℝ))
    rw [hasDerivAt_iff_tendsto_slope_left_right, slope_fun_def_field]
    simp only [cost, boseCost_zero_left, sub_zero]
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [boseCost_of_nonpos hx.le]
    · have h : Tendsto q (𝓝[>] 0) (𝓝 0) :=
        tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)
      have h2 := (((tendsto_const_nhds (x := (1:ℝ))).sub h).log (by simp)).neg
      simp only [sub_zero, log_one, neg_zero] at h2
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [boseCost_of_nonneg hx.le, neg_div, one_div, q]
      have : 0 < x := hx
      field_simp
  · exact (dc hp).differentiableAt

theorem radial_of_convex (hz : ∀ x ≤ 0, F x = 0) (hF : ConvexOn ℝ univ F)
    (hG : ConvexOn ℝ univ (fun x => boseCost x 1 - F x)) : Radial F := by
  change ConvexOn ℝ univ (cost - F) at hG
  have df := diff_of_sum hF hG (by simpa using cost_diff)
  refine ⟨fun {x} => hz x, hF, df, ?_⟩
  intro a b hab
  have r (x : ℝ) := ((dc (exp_pos x)).sub (df _).hasDerivAt).deriv
  have k := hG.monotoneOn_deriv (fun x _ => (cost_diff x).sub (df x)) trivial trivial
    (exp_le_exp.mpr hab)
  rw [r, r] at k
  linarith [mono_d hab]

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Measure
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Set Filter Real
open scoped Topology

open BoseDist Profile MeasureTheory
open scoped ENNReal

variable {F : ℝ → ℝ} {b s : ℝ}

namespace Radial

private theorem cdf_eq (h : Radial F) (x : ℝ) : cdf F x = deriv F x := by
  rw [cdf, dite_eq_left h.mono_deriv, Monotone.stieltjesFunction_eq]
  exact h.cont_deriv.continuousAt.continuousWithinAt.rightLim_eq

private theorem Ioc_eq (h : Radial F) (x y : ℝ) :
    (cdf F).measure (Ioc x y) = ENNReal.ofReal (deriv F y - deriv F x) := by
  rw [StieltjesFunction.measure_Ioc, h.cdf_eq, h.cdf_eq]

theorem zoom_sum (h : Radial F) {ι : Type*} {G : ι → ℝ → ℝ}
    (hg : ∀ i, Radial (G i)) {s : Finset ι} (e : ∀ x, F x = ∑ i ∈ s, G i x) (b : ℝ) :
    zoom F b = ∑ i ∈ s, zoom (G i) b := by
  have ed (x) : deriv F x = ∑ i ∈ s, deriv (G i) x := by
    rw [funext e]
    exact (HasDerivAt.fun_sum fun i _ => ((hg i).diff x).hasDerivAt).deriv
  have em : (cdf F).measure = ∑ i ∈ s, (cdf (G i)).measure := by
    refine Measure.ext_of_Ioc _ _ (fun x y hxy => ?_)
    simp_rw [Measure.finsetSum_apply, h.Ioc_eq, fun i => (hg i).Ioc_eq]
    rw [ed, ed, ← Finset.sum_sub_distrib]
    exact ENNReal.ofReal_sum_of_nonneg fun i _ => sub_nonneg.mpr ((hg i).mono_deriv hxy.le)
  unfold zoom
  split
  · rw [em, Measure.map_finset_sum (by fun_prop)]
  · simp

theorem zoom_add (h : Radial F) {G H : ℝ → ℝ} (hg : Radial G) (hh : Radial H)
    (e : ∀ x, F x = G x + H x) (b : ℝ) :
    zoom F b = zoom G b + zoom H b := by
  let g (i : Bool) := if i then G else H
  have r (i) : Radial (g i) := by cases i; exact hh; exact hg
  simpa [g] using h.zoom_sum (s := Finset.univ) r (by simp [g, e]) b

theorem zoom_mul (F : ℝ → ℝ) (b : ℝ) {t : ℝ} (ht : 0 < t) :
    zoom F (b*t) = (zoom F b).map (fun r => t*r) := by
  unfold zoom
  simp only [mul_pos_iff_of_pos_right ht]
  split
  · rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, ← mul_div_assoc, mul_comm t b]
  · simp

private theorem Iic_eq (h : Radial F) (x : ℝ) :
    (cdf F).measure (Iic x) = ENNReal.ofReal (deriv F x) := by
  rw [StieltjesFunction.measure_Iic (l := 0), sub_zero, h.cdf_eq]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot 0] with t ht
  rw [h.cdf_eq, h.deriv_zero ht]

private theorem pos (h : Radial F) : ∀ᵐ x ∂(cdf F).measure, 0 < x := by
  simp only [ae_iff, not_lt]
  change (cdf F).measure (Iic 0) = 0
  rw [h.Iic_eq, h.deriv_zero le_rfl, ENNReal.ofReal_zero]

theorem zoom_tail (h : Radial F) (b : ℝ) {r : ℝ} (hr : 0 < r) :
    zoom F b (Ici r) < ∞ := by
  unfold zoom
  split
  · rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
    refine lt_of_le_of_lt (measure_mono_ae (t := Iic (b/r)) ?_) (by rw [h.Iic_eq]; simp)
    filter_upwards [h.pos] with x hx hrx
    change x ≤ b/r
    rw [le_div_iff₀ hr, mul_comm]
    exact (le_div_iff₀ hx).mp hrx
  · simp

private theorem hinge_int (h : Radial F) (a : ℝ) :
    Integrable (fun x => max (a - x) 0) (cdf F).measure := by
  apply IntegrableOn.integrable_of_ae_notMem_eq_zero (s := Icc 0 a)
  · exact ContinuousOn.integrableOn_Icc (by fun_prop)
  filter_upwards [h.pos] with x hx ha
  have : a < x := lt_of_not_ge fun e => ha ⟨hx.le, e⟩
  exact max_eq_right (sub_nonpos.mpr this.le)

private theorem hinge_eq (h : Radial F) (a : ℝ) :
    ∫ x, max (a - x) 0 ∂(cdf F).measure = F a := by
  rw [(h.hinge_int a).integral_eq_integral_Ioc_meas_le (M := max a 0)
    (.of_forall fun _ => le_max_right ..) (h.pos.mono fun x hx =>
      max_le_max (sub_le_self a hx.le) le_rfl)]
  have hd (t) : HasDerivAt (fun x => -F (a - x)) (deriv F (a - t)) t := by
    simpa using! ((h.diff _).hasDerivAt.comp t ((hasDerivAt_id' t).const_sub a)).neg
  calc
    _ = ∫ t in Ioc 0 (max a 0), deriv F (a - t) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      have n (x) : 0 ≤ deriv F x := by
        rw [← h.deriv_zero (min_le_right x 0)]; exact h.mono_deriv (min_le_left x 0)
      rw [show {x | t ≤ max (a-x) 0} = Iic (a-t) by
        ext; simp [not_le.mpr ht.1, le_sub_comm]]
      rw [Measure.real, h.Iic_eq, ENNReal.toReal_ofReal (n _)]
    _ = F a := by
      have hc := h.cont_deriv.comp (continuous_const.sub continuous_id' : Continuous (a - ·))
      rw [← intervalIntegral.integral_of_le (le_max_right ..),
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
            (hc.intervalIntegrable ..)]
      rw [h.nonpos (sub_nonpos.mpr (le_max_left ..))]
      simp

private theorem hinge_id (a x : ℝ) (ht : 0 < s / b) :
    max (a - s / (b/x)) 0 = (s/b) * max (a / (s/b) - x) 0 := by
  rw [mul_max_of_nonneg _ _ ht.le, mul_zero, mul_sub, mul_div_cancel₀ _ ht.ne',
    div_div_eq_mul_div, mul_div_right_comm]

theorem integrable_hinge (h : Radial F) (a b : ℝ) (hs : 0 < s) :
    Integrable (fun r => max (a - s / r) 0) (zoom F b) := by
  unfold zoom
  split
  next hb =>
    rw [integrable_map_measure (by fun_prop) (by fun_prop), Function.comp_def]
    simp_rw [fun x => hinge_id a x (div_pos hs hb)]
    exact (h.hinge_int _).const_mul _
  · simp

theorem integral_hinge (h : Radial F) (a : ℝ) (hb : 0 < b) (hs : 0 < s) :
    ∫ r, max (a - s / r) 0 ∂(zoom F b) = (s/b) * F (a / (s/b)) := by
  rw [zoom, ite_eq_left hb, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [fun x => hinge_id a x (div_pos hs hb)]
  rw [integral_const_mul, h.hinge_eq]

theorem zoom_eq (h : Radial F) (hb : 0 < b) :
    zoom F b = (ν F b).map (fun x => exp (-x)) := by
  rw [zoom, ite_eq_left hb, ν, Measure.map_map (by fun_prop) (by fun_prop)]
  apply Measure.map_congr
  filter_upwards [h.pos] with x hx
  rw [Function.comp_apply, exp_neg, exp_log (div_pos hx hb), inv_div]

private theorem ν_Ioc (h : Radial F) (hb : 0 < b) (x y : ℝ) :
    ν F b (Ioc x y) = ENNReal.ofReal (deriv F (b * exp y) - deriv F (b * exp x)) := by
  rw [ν, Measure.map_apply (by fun_prop) measurableSet_Ioc, ← h.Ioc_eq]
  apply measure_congr
  filter_upwards [h.pos] with z hz
  apply propext
  change log (z / b) ∈ Ioc x y ↔ z ∈ Ioc (b * exp x) (b * exp y)
  rw [mem_Ioc, mem_Ioc, lt_log_iff_exp_lt (div_pos hz hb), log_le_iff_le_exp (div_pos hz hb),
    lt_div_iff₀' hb, div_le_iff₀' hb]

theorem ν_real (h : Radial F) (hb : 0 < b) {x y} (hxy : x ≤ y) :
    (ν F b).real (Ioc x y) = deriv F (b * exp y) - deriv F (b * exp x) := by
  rw [Measure.real, h.ν_Ioc hb, ENNReal.toReal_ofReal]
  apply sub_nonneg.mpr
  apply h.mono_deriv
  gcongr

theorem ν_le (h : Radial F) (hb : 0 < b) : ν F b ≤ volume := by
  let g x := x - deriv F (b * exp x)
  have gm : Monotone g := by
    intro x y hxy
    have k := h.bound (add_le_add_right hxy (log b))
    rw [exp_add, exp_add, exp_log hb] at k
    unfold g
    linarith
  have gc := continuous_id'.sub (h.cont_deriv.comp (continuous_const.mul continuous_exp :
    Continuous (fun x => b * exp x)))
  let G : StieltjesFunction ℝ :=
    ⟨g, gm, fun _ => gc.continuousAt.continuousWithinAt⟩
  have e : volume = ν F b + G.measure := by
    refine Measure.ext_of_Ioc _ _ fun x y hxy => ?_
    have k := h.mono_deriv (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hxy.le) hb.le)
    rw [volume_Ioc, Measure.add_apply, h.ν_Ioc hb, G.measure_Ioc,
      ← ENNReal.ofReal_add (sub_nonneg.mpr k) (sub_nonneg.mpr (G.mono hxy.le))]
    congr 1
    change y - x = _ + (g y - g x)
    unfold g
    ring
  rw [e]
  intro s
  rw [Measure.add_apply]
  exact le_self_add

theorem negExp_me : MeasurableEmbedding (fun x => exp (-x)) :=
  (continuous_exp.comp continuous_neg).measurableEmbedding
    (exp_injective.comp neg_injective)

theorem negExp_eq : logHaar = volume.map (fun x => exp (-x)) := by
  change volume.map exp = volume.map (exp ∘ Neg.neg)
  rw [← Measure.map_map measurable_exp measurable_neg, Measure.map_neg_eq_self]

theorem zoom_le (h : Radial F) (b : ℝ) : zoom F b ≤ logHaar := by
  by_cases hb : 0 < b
  · rw [h.zoom_eq hb, negExp_eq]
    exact Measure.map_mono (h.ν_le hb) negExp_me.measurable
  · rw [zoom, ite_eq_right hb]
    exact bot_le

end Radial
end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Weak
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Set Filter Real
open scoped Topology

open MeasureTheory
open scoped ENNReal

variable {Z : Type*} {l : Filter Z} {ν : Z → Measure ℝ} {ρ : Measure ℝ} {f : ℝ → ℝ}

private theorem cell (hf : Integrable f) (hρ : ρ ≤ volume)
    {a b ε : ℝ} (hab : a ≤ b) (he : 0 ≤ ε) (hm : ∀ x ∈ Ioc a b, dist (f x) (f a) ≤ ε) :
    dist (∫ x in a..b, f x ∂ρ) (ρ.real (Ioc a b) * f a) ≤ ε * (b - a) := by
  have hvol : volume (Ioc a b) < ∞ := by simp
  have hfin := lt_of_le_of_lt (hρ _) hvol
  rw [intervalIntegral.integral_of_le hab, dist_eq_norm, ← smul_eq_mul, ← setIntegral_const,
    ← integral_sub (hf.mono_measure hρ).integrableOn (integrableOn_const hfin.ne)]
  simp only [dist_eq_norm] at hm
  refine (norm_setIntegral_le_of_norm_le_const hfin hm).trans
    (mul_le_mul_of_nonneg_left ?_ he)
  calc
    _ ≤ volume.real (Ioc a b) := ENNReal.toReal_mono hvol.ne (hρ _)
    _ = b - a := volume_real_Ioc.trans (max_eq_left (sub_nonneg.mpr hab))

variable (hν : ∀ᶠ i in l, ν i ≤ volume) (hρ : ρ ≤ volume)
    (h : ∀ a b : ℝ, a < b →
      Tendsto (fun i => (ν i).real (Ioc a b)) l (𝓝 (ρ.real (Ioc a b))))

include hν hρ h

private theorem interval (hf : Integrable f) (hc : UniformContinuous f)
    {a b ε : ℝ} (hab : a < b) (he : 0 < ε) :
    ∀ᶠ i in l, dist (∫ x in a..b, f x ∂(ν i)) (∫ x in a..b, f x ∂ρ) < ε * (b-a) := by
  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp hc _ he3
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((b-a)/δ) (show (1:ℝ) < 2 by norm_num)
  rw [div_lt_iff₀ hδ] at hn
  induction n generalizing a b with
  | zero =>
    rw [pow_zero, one_mul] at hn
    have hm (x : ℝ) (hx : x ∈ Ioc a b) : dist (f x) (f a) ≤ ε / 3 := by
      apply le_of_lt; apply hcont
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      linarith [hx.2]
    filter_upwards [hν, (Metric.tendsto_nhds.mp ((h a b hab).mul_const (f a))) _
      (mul_pos he3 (sub_pos.mpr hab))] with i hi hsmall
    apply (dist_triangle4 _ ((ν i).real (Ioc a b) * f a) (ρ.real (Ioc a b) * f a) _).trans_lt
    rw [dist_comm _ (∫ x in a..b, f x ∂ρ)]
    linarith [cell hf hi hab.le he3.le hm, cell hf hρ hab.le he3.le hm]
  | succ n ih =>
    let m := (a+b)/2
    rw [pow_succ] at hn
    filter_upwards [hν,
      ih (show a < m by dsimp [m] <;> linarith) (by dsimp [m] <;> linarith),
      ih (show m < b by dsimp [m] <;> linarith) (by dsimp [m] <;> linarith)]
      with i hi hi₁ hi₂
    have add {μ : Measure ℝ} (hμ : μ ≤ volume) :=
      intervalIntegral.integral_add_adjacent_intervals (a := a) (b := m) (c := b)
        (hf.mono_measure hμ).intervalIntegrable (hf.mono_measure hμ).intervalIntegrable
    rw [← add hi, ← add hρ]
    apply (dist_add_add_le ..).trans_lt
    calc
      _ < _ := add_lt_add hi₁ hi₂
      _ = _ := by ring

private theorem compact (hf : Integrable f) (hc : Continuous f) (hk : HasCompactSupport f)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, dist (∫ x, f x ∂(ν i)) (∫ x, f x ∂ρ) < ε := by
  obtain ⟨r, hr, hs⟩ := hk.isCompact.isBounded.subset_ball_lt 0 0
  have lt : -r < r := by linarith
  have e (μ : Measure ℝ) : (∫ x in (-r)..r, f x ∂μ) = ∫ x, f x ∂μ := by
    rw [intervalIntegral.integral_of_le lt.le]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    by_contra hfx
    have := hs (subset_tsupport _ hfx)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at this
    exact hx ⟨this.1, this.2.le⟩
  simpa only [e, div_mul_cancel₀ _ (sub_pos.mpr lt).ne'] using
    interval hν hρ h hf (hk.uniformContinuous_of_continuous hc) lt
      (div_pos he (sub_pos.mpr lt))

/-- Extend convergence of interval measures, under domination by volume,
to all L¹ test functions. -/
theorem weak_of_Ioc (hf : Integrable f) :
    Tendsto (fun i => ∫ x, f x ∂(ν i)) l (𝓝 (∫ x, f x ∂ρ)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have he3 : 0 < ε / 3 := by positivity
  obtain ⟨g,hk,herr,hc,hg⟩ := hf.exists_hasCompactSupport_integral_sub_le he3
  have err {μ : Measure ℝ} (hμ : μ ≤ volume) :
      dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ ε / 3 := by
    rw [dist_eq_norm, ← integral_sub (hf.mono_measure hμ) (hg.mono_measure hμ)]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_measure hμ (.of_forall fun _ => norm_nonneg _) (hf.sub hg).norm).trans herr)
  filter_upwards [hν, compact hν hρ h hg hc hk he3] with i hi hsmall
  apply (dist_triangle4 _ (∫ x, g x ∂(ν i)) (∫ x, g x ∂ρ) _).trans_lt
  rw [dist_comm _ (∫ x, f x ∂ρ)]
  linarith [err hi, err hρ]

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Zoom
attribute [-instance] _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.LocalModel.BoseImpl

open Cone ProbeCalculus Profile Filter Real MeasureTheory
open scoped Topology

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable [Costs] (L : LocalModel B p) (I : Sector)

private theorem convex_pot {s : ℝ} (hs : 0 < s) :
    ConvexOn ℝ Set.univ (fun x => L.pot I x s) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  rw [show a = 1-b by linarith]
  exact pot_convex L I x y hs ⟨hb, by linarith⟩

private theorem regular : Radial (F L I) := by
  unfold F
  refine radial_of_convex (fun _ hx => pot_of_nonpos L I hx one_pos)
    (convex_pot L I one_pos) ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  rw [show a = 1-b by linarith]
  simp only [smul_eq_mul]
  linarith [pot_curvature L I x y one_pos ⟨hb, by linarith⟩]

omit [Costs] in
private theorem μ_eq : L.μ I = BoseDist.zoom (F L I) := L.μ_def I

theorem boseLaws : L.BoseLaws where
  toQueryLaws := queryLaws L
  μ_le_logHaar I b := by
    rw [μ_eq]; exact (regular L I).zoom_le b
  μ_Ici_lt_top I b _ hr := by
    rw [μ_eq]; exact (regular L I).zoom_tail b hr
  μ_mul I b _ ht := by
    rw [μ_eq]; exact Radial.zoom_mul _ b ht
  μ_split {I J K} h b := by
    simp only [μ_eq]
    exact (regular L I).zoom_add (regular L J) (regular L K)
      (fun x => angular_pot L x one_pos h) b
  μ_partition {I} _ h b := by
    simp only [μ_eq]
    exact (regular L I).zoom_sum (regular L) (fun x => partition_pot L h x one_pos) b
  integrable_hinge I b h _ hs := by
    rw [μ_eq]; exact (regular L I).integrable_hinge h b hs
  cap_ask I a h {s b} hb hs := by
    have hp := div_pos hs hb
    rw [cap_ask_eq L I a h hp, μ_eq, (regular L I).integral_hinge h hb hs,
      F, ← pot_scale L I _ one_pos hp, mul_one, mul_div_cancel₀ _ hp.ne']
  cap_ask_le I a h _ hs := by
    rw [cap_ask_eq L I a h hs]
    exact Asymptotic.const_le.mpr (pot_le L I h hs)
  ask_seed I h b _ _ _ _ _ emb hs := ask_seed L I emb h b hs

private theorem shape_c1 {b : ℝ} (hb : 0 < b) (x : ℝ) :
    ConvexOn ℝ Set.univ (shape L I b) ∧
    HasDerivAt (shape L I b) (deriv (F L I) (b*x) - L.pot I 1 b⁻¹) x := by
  unfold shape
  constructor
  · refine (convex_pot L I (inv_pos.mpr hb)).sub
      (g := fun y => y * L.pot I 1 b⁻¹) ⟨convex_univ, ?_⟩
    intros
    simp only [smul_eq_mul]
    apply le_of_eq; ring
  · apply HasDerivAt.fun_sub
    · have e (y) : L.pot I y b⁻¹ = (F L I) (b*y) / b := by
        have h := pot_scale L I y (inv_pos.mpr hb) hb
        rw [mul_inv_cancel₀ hb.ne'] at h
        rw [F, h, mul_div_cancel_left₀ _ hb.ne']
      simp_rw [e]
      simpa [hb.ne'] using!
        (((regular L I).diff _).hasDerivAt.comp x ((hasDerivAt_id' x).const_mul b)).div_const b
    · simpa using! (hasDerivAt_id' x).mul_const (L.pot I 1 b⁻¹)

variable {Z : Type} {l : Filter Z} {b : Z → ℝ} (M : Z → LocalModel B p)

private theorem tends_shape (hb : Tendsto b l atTop) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun i => shape (M i) I (b i) x) l (𝓝 (I.mass * (x * log x))) := by
  have hlim := (tendsto_inv_atTop_zero.comp hb).const_mul (2 * (1+x))
  rw [mul_zero] at hlim
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero_norm' ?_ hlim)
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi
  have hs := inv_pos.mpr hi
  have ht := mul_pos hx hs
  have up := ratio_bound (M i) I hx ht hs
  have lo := ratio_bound (M i) I hx hs ht
  have e := pot_scale (M i) I 1 hs hx
  rw [mul_one] at e
  rw [e, log_mul hx.ne' hs.ne'] at up lo
  simp only [shape, Function.comp_apply, Real.dist_eq, Real.norm_eq_abs, abs_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem tends_d (hb : Tendsto b l atTop) (y : ℝ) :
    Tendsto (fun i => deriv (F (M i) I) (b i * exp y) - (M i).pot I 1 (b i)⁻¹) l
      (𝓝 (I.mass * (y + 1))) := by
  have hd : HasDerivAt (fun x => I.mass * (x * log x)) (I.mass * (y+1)) (exp y) := by
    simpa [(exp_pos y).ne'] using!
      ((hasDerivAt_id' _).mul (hasDerivAt_log (exp_pos y).ne')).const_mul I.mass
  refine deriv_limit (f := fun i => shape (M i) I (b i)) ?_ hd ?_ tendsto_const_nhds
    (tends_shape I M hb (exp_pos y))
  · filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi using shape_c1 (M i) I hi _
  · filter_upwards [lt_mem_nhds (exp_pos y)] with x hx using tends_shape I M hb hx

open _root_.OAI.NumberTheory.Beal.LocalModel.BoseImpl.Radial

private theorem tends_log (hb : Tendsto b l atTop) {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun i => ∫ x, f x ∂ν (F (M i) I) (b i)) l
      (𝓝 (I.mass * ∫ x, f x)) := by
  let c := ENNReal.ofReal I.mass
  have hc : c.toReal = I.mass := ENNReal.toReal_ofReal I.mass_pos.le
  rw [← hc, ← smul_eq_mul, ← integral_smul_measure]
  have pos := hb.eventually (eventually_gt_atTop 0)
  refine weak_of_Ioc (pos.mono fun i hi => (regular (M i) I).ν_le hi) ?_ ?_ hf
  · intro s
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left bot_le
      (by simpa [c] using ENNReal.ofReal_le_ofReal I.mass_le_one)
  · intro x y hxy
    rw [Measure.real, Measure.smul_apply, smul_eq_mul, volume_Ioc, ENNReal.toReal_mul, hc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxy.le)]
    have h := (tends_d I M hb y).sub (tends_d I M hb x)
    rw [← mul_sub, add_sub_add_right_eq_sub] at h
    apply h.congr'
    filter_upwards [pos] with i hi
    rw [sub_sub_sub_cancel_right, (regular (M i) I).ν_real hi hxy.le]

theorem tends_μ (hb : Tendsto b l atTop) {f : ℝ → ℝ} (hf : Integrable f logHaar) :
    Tendsto (fun i => ∫ x, f x ∂(M i).μ I (b i)) l
      (𝓝 (I.mass * ∫ x, f x ∂logHaar)) := by
  rw [negExp_eq, negExp_me.integrable_map_iff] at hf
  rw [negExp_eq, negExp_me.integral_map]
  apply (tends_log I M hb hf).congr'
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi
  rw [μ_eq, (regular (M i) I).zoom_eq hi, negExp_me.integral_map]
  rfl

end OAI.NumberTheory.Beal.LocalModel.BoseImpl
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Bose_Existence
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
namespace OAI.NumberTheory.Beal

open LocalModel.BoseImpl

theorem bose [Cone.Costs] : Bose where
  laws := boseLaws
  tends_μ L I hb _ hf := tends_μ I L hb hf
  tends_seed_loss := tends_seed_loss

theorem univBose [Cone.Costs] : UnivBose := universality

end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_MatrixApprox_PiKronecker
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite Kronecker products

Basic API for Kronecker products indexed by a finite type.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix Function

variable {ι : Type*} [Fintype ι] {μ ν κ : ι → Type*} {R S : Type*}

section
variable [CommMonoidWithZero R]

theorem piKronecker_diagonal [∀ i, DecidableEq (μ i)] (v : ∀ i, μ i → R) :
    piKronecker (fun i => diagonal (v i)) = diagonal (piKVec v) := by
  ext
  simp only [piKronecker_apply, diagonal_apply, Fintype.prod_ite_zero, ← funext_iff,
    piKVec_apply]

end

section
variable [CommSemiring R]

variable [DecidableEq ι]

theorem piKronecker_mulVec [∀ i, Fintype (ν i)]
    (A : ∀ i, Matrix (μ i) (ν i) R) (v : ∀ i, ν i → R) :
    piKronecker A *ᵥ piKVec v = piKVec (fun i => A i *ᵥ v i) := by
  funext x
  exact piKVec_dotProduct (fun i => A i (x i)) v

end

/-! ## Tensor coordinates -/

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ852BL.Transcendence_Shared_PolyAction_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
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

variable {out inp f}

variable [Fintype J]

lemma ClosedOn.sum_monomial (h : ClosedOn out inp f) (hi : Function.Injective inp) (i : I) :
    ∑ j, monomial (inp j) (subMat out inp f i j) = monoEval (out i) f :=
  sum_monomial_coeff_on inp hi _ (h i)

lemma map_subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (φ : R →+* S) (x : σ → S) :
    (subMat out inp f).map φ *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval₂Hom φ x (f k)) := by
  funext i
  rw [← map_monoEval, ← h.sum_monomial hi i, map_sum]
  simp_rw [eval₂Hom_monomial]
  rfl

lemma subMat_mulVec_monoEval (hi : Function.Injective inp)
    (h : ClosedOn out inp f) (x : σ → R) :
    subMat out inp f *ᵥ (fun j => monoEval (inp j) x) =
      fun i => monoEval (out i) (fun k => eval x (f k)) :=
  map_subMat_mulVec_monoEval hi h (.id R) x

end subMat

section affine

variable [Fintype σ] (M : Matrix τ σ R) (b : τ → R)

lemma eval_affine (x : σ → R) (i : τ) :
    eval x (affine M b i) = (M *ᵥ x + b) i :=
  eval₂Hom_affine M b (.id R) x i

lemma map_affine (φ : R →+* S) (i : τ) :
    map φ (affine M b i) = affine (M.map φ) (φ ∘ b) i := by
  simp [affine]

lemma affine_diagonal [DecidableEq σ] (a : σ → R) :
    affine (Matrix.diagonal a) 0 = (C ∘ a) * X := by
  funext i
  simp [affine, Matrix.diagonal_apply, apply_ite C]

lemma monoEval_affine_diagonal [DecidableEq σ] (a : σ → R) (m : σ →₀ ℕ) :
    monoEval m (affine (Matrix.diagonal a) 0) = monomial m (monoEval m a) := by
  rw [affine_diagonal, monoEval_mul, Function.comp_def, ← map_monoEval, monoEval_X,
    C_mul_monomial, mul_one]

end affine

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
-- module Solutions.OAIQ852BL.WeakComposition
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open Finset Real
open scoped BigOperators

namespace OAI.Combinatorics

namespace WeakComposition

variable {n d : ℕ}

lemma sum_val (k : WeakComposition n d) : ∑ j, (k.val j : ℝ) = d := by
  exact_mod_cast k.property

end WeakComposition
end OAI.Combinatorics
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Action
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open OAI.Combinatorics

open OAI.NumberTheory.Transcendence.PolyAction Matrix

variable {n : ℕ}
variable {R S : Type} [CommSemiring R] [CommSemiring S]

namespace Homog

variable {d : ℕ}

variable (d) (A B : Matrix (Fin n) (Fin n) R)

theorem mat_map (φ : R →+* S) : (mat d A).map φ = mat d (A.map φ) := by
  simp [mat, map_subMat, map_affine, Function.comp_def]
  rfl

theorem monoEval_idx (x : Fin n → R) (m : WeakComposition n d) :
    monoEval (idx m) x = mon d x m := monoEval_prod _ _

theorem action (x : Fin n → R) : mat d A *ᵥ mon d x = mon d (A *ᵥ x) := by
  have e := subMat_mulVec_monoEval idx_inj (closed d A) x
  simp_rw [monoEval_idx, eval_affine, add_zero] at e
  exact e

theorem mat_diagonal (x : Fin n → R) :
    mat d (diagonal x) = diagonal (mon d x) := by
  ext a b
  simp [mat, subMat_apply, monoEval_affine_diagonal, monoEval_idx,
    MvPolynomial.coeff_monomial, idx_inj.eq_iff, diagonal_apply]

variable [NeZero n]

theorem mon_zero (x : Fin n → R) : mon d x (hub d) = x 0 ^ d := by
  simp [mon, hub, Pi.single_apply]

theorem mon_single : mon d (Pi.single (0 : Fin n) (1 : R)) = Pi.single (hub d) 1 := by
  funext m
  by_cases hm : m = hub d
  · rw [hm, Pi.single_eq_same, mon_zero, Pi.single_eq_same, one_pow]
  rw [Pi.single_eq_of_ne hm]
  obtain ⟨i, hi, hp⟩ : ∃ i ≠ 0, m.val i ≠ 0 := by
    by_contra! h
    apply hm
    have e : m.val 0 = d :=
      (Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (fun _ _ hi => h _ hi)).symm.trans m.2
    exact Subtype.ext (funext fun i => by
      by_cases hi : i = 0 <;> simp [hub, hi, e, h])
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Pi.single_eq_of_ne hi, zero_pow hp])

theorem toHub (h : ∀ i, A i 0 = 1) (m : WeakComposition n d) :
    mat d A m (hub d) = 1 := by
  have e := congrFun (action d A (Pi.single 0 1)) m
  rw [mon_single] at e
  simpa [mon, h] using e

open MvPolynomial in
theorem fromHub (h : ∀ i, A 0 i = 1) (m : WeakComposition n d) :
    mat d A (hub d) m = (Nat.multinomial Finset.univ m.val : R) := by
  have ha : affine A 0 0 = ∑ i, X i := by simp [affine, h]
  rw [mat, subMat_apply, monoEval_idx, mon_zero, ha]
  rw [coeff_sum_X_pow_of_fintype,
    Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [idx_apply, m.property, ↓reduceIte]
  rw [← Finsupp.multinomial_of_support_subset (Finset.subset_univ _)]
  rfl

end Homog

open OAI.NumberTheory.Transcendence.MatrixApprox

variable {I : Type} [Fintype I] (d : I → ℕ)
variable (G : I → GL (Fin n) R)

variable [DecidableEq I]

theorem rep_apply (m l : Keys n d) :
    rep d G m l = ∏ i, Homog.mat (d i) (G i).val (m i) (l i) := rfl

theorem rep_action (x : I → Fin n → R) :
    (rep d G).val *ᵥ blockMon d x = blockMon d (fun i => (G i).val *ᵥ x i) := by
  have e := piKronecker_mulVec (fun i => Homog.mat (d i) (G i).val)
    (fun i => Homog.mon (d i) (x i))
  simp_rw [Homog.action] at e
  exact e

theorem rep_diagonal (x : I → Fin n → R) (hg : ∀ i, (G i).val = diagonal (x i)) :
    (rep d G).val = diagonal (blockMon d x) := by
  change piKronecker (fun i => Homog.mat (d i) (G i).val) = _
  simp_rw [hg, Homog.mat_diagonal]
  exact piKronecker_diagonal _

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_LegSum
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Body.encodes_tap _root_.OAI.NumberTheory.Beal.Cone.Body.sep_tap _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_power _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_tap _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.Leg.power_const _root_.OAI.NumberTheory.Beal.Cone.Leg.power_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero _root_.OAI.NumberTheory.Beal.Degree.Lines.act_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
namespace OAI.NumberTheory.Beal.Cone.Leg

variable {L : PriceModel} {X Y : Type} {ι : Type*}

theorem space_sum (s : Finset ι) (M : ι → Leg L X) :
    (∑ i ∈ s, M i).space = ∏ i ∈ s, (M i).space := by
  classical
  induction s using Finset.induction_on <;> simp [*]

-- See also `BoseSlice.atSite_sum`.
theorem place_sum (s : Finset ι) (M : ι → Leg L X) (a : Plane) :
    (∑ i ∈ s, M i).atSite a = ∑ i ∈ s, (M i).atSite a :=
  map_sum (⟨⟨fun m : Leg L X => m.atSite a, atSite_zero _⟩,
    fun _ _ => atSite_add ..⟩ : Leg L X →+ Body L X) M s

theorem prod_mem_sum (s : Finset ι) {M : ι → Leg L X} {f : ι → X → L.K}
    (hf : ∀ i ∈ s, f i ∈ (M i).space) :
    ∏ i ∈ s, f i ∈ (∑ i ∈ s, M i).space := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one _
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, space_add]
    exact Submodule.mul_mem_mul (hf a (Finset.mem_insert_self ..))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

open scoped Pointwise in
theorem gen_sum {I : Type} [Fintype I] {M : I → Leg L X} {D : I → Type}
    {f : ∀ i, D i → X → L.K}
    (h : ∀ i, (M i).Gen (f i)) :
    (∑ i, M i).Gen (fun k : ∀ i, D i => ∏ i, f i (k i)) := by
  rw [Gen, space_sum]
  unfold Gen at h
  simp_rw [← h]
  rw [Submodule.prod_span]
  congr 1
  ext u
  rw [Set.mem_finsetProd]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨fun i => f i (k i), fun _ => ⟨_,rfl⟩, rfl⟩
  · rintro ⟨g,hg,rfl⟩
    choose k hk using fun i => Set.mem_range.mp (hg (Finset.mem_univ i))
    exact ⟨k, Finset.prod_congr rfl (fun i _ => hk i)⟩

end OAI.NumberTheory.Beal.Cone.Leg
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_SingularValues
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree

open Real Matrix

variable {K n : Type} [Field K]

/-- Finite sum version of the ultrametric bound. -/
theorem av_sum_le {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {s : Finset n} {f : n → K} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i ∈ s, v (f i) ≤ r) :
    v (∑ i ∈ s, f i) ≤ r := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa
  · exact (hv.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

variable (v : AbsoluteValue K ℝ)

section log

theorem exp_sp (x : Kˣ) : exp (sp v x) = v x := exp_log (v.pos x.ne_zero)

theorem sp_mul (x y : Kˣ) : sp v (x*y) = sp v x + sp v y := by
  apply exp_injective
  rw [exp_add, exp_sp, exp_sp, exp_sp, Units.val_mul, map_mul]

theorem sp_inv (x : Kˣ) : sp v x⁻¹ = -sp v x :=
  eq_neg_of_add_eq_zero_left (by rw [← sp_mul, inv_mul_cancel, sp_one])

theorem sp_prod (s : Finset n) (d : n → Kˣ) : sp v (∏ i ∈ s, d i) = ∑ i ∈ s, sp v (d i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, sp_one]
  | @insert i s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, sp_mul, ih]

theorem sp_surjective (h : ∀ x : ℝ, 0 < x → ∃ a, v a = x) :
    Function.Surjective (sp v) := by
  intro x
  obtain ⟨a, ha⟩ := h _ (exp_pos x)
  exact ⟨Units.mk0 a (v.pos_iff.mp <| ha.symm ▸ exp_pos x), exp_injective ((exp_sp ..).trans ha)⟩

end log

variable [DecidableEq n] [Fintype n]

theorem exp_lcd (A : GL n K) : exp (lcd v A) = v A.val.det := exp_sp ..

theorem lcd_mul (A B : GL n K) : lcd v (A*B) = lcd v A + lcd v B := by
  unfold lcd
  rw [map_mul, sp_mul]

theorem lcd_inv (A : GL n K) : lcd v A⁻¹ = -lcd v A := by
  unfold lcd
  rw [map_inv, sp_inv]

theorem dia_val (d : n → Kˣ) : (dia d).val = diagonal (fun i => (d i : K)) := rfl

theorem dia_mul (d : n → Kˣ) (A : GL n K) (i j : n) :
    (dia d * A) i j = d i * A i j :=
  diagonal_mul ..

theorem mul_dia (A : GL n K) (d : n → Kˣ) (i j : n) :
    (A * dia d) i j = A i j * d j :=
  mul_diagonal ..

theorem lcd_dia (d : n → Kˣ) : lcd v (dia d) = ∑ i, sp v (d i) := by
  apply exp_injective
  rw [exp_lcd, dia_val, det_diagonal, map_prod, exp_sum]
  exact Finset.prod_congr rfl fun i _ => (exp_sp ..).symm

/-- Column Hadamard bound. -/
theorem av_det_le (hv : IsNonarchimedean v) (A : Matrix n n K)
    (b : n → ℝ) (h : ∀ i j, v (A i j) ≤ b j) :
    v A.det ≤ ∏ j, b j := by
  rw [det_apply']
  apply av_sum_le hv (Finset.prod_nonneg fun i _ => (v.nonneg _).trans (h i i))
  intro σ _
  have : v (σ.sign : ℤ) = 1 := by
    rcases Int.units_eq_one_or (σ.sign) with h | h <;> rw [h] <;> simp [v.map_neg]
  rw [map_mul, this, one_mul, map_prod]
  exact Finset.prod_le_prod (fun i _ => v.nonneg _) fun i _ => h _ _

variable {v} {A B : GL n K} {a b : ℝ}

theorem Size.det_le (hA : Size v A a) (hv : IsNonarchimedean v) :
    exp (lcd v A) ≤ a ^ Fintype.card n := by
  rw [exp_lcd]
  simpa only [Finset.prod_const, Finset.card_univ] using av_det_le v hv _ (fun _ => a) hA

theorem Size.mul (hA : Size v A a) (hv : IsNonarchimedean v) (hB : Size v B b) :
    Size v (A * B) (a * b) := by
  intro i j
  rw [Units.val_mul, Matrix.mul_apply]
  have ha : 0 ≤ a := (v.nonneg _).trans (hA i j)
  have hb : 0 ≤ b := (v.nonneg _).trans (hB i j)
  apply av_sum_le hv (mul_nonneg ha hb)
  intro k _
  rw [map_mul]
  exact mul_le_mul (hA i k) (hB k j) (v.nonneg _) ha

theorem size_one : Size v (1 : GL n K) 1 := by
  intro i j
  rw [Units.val_one, Matrix.one_apply]
  split <;> simp

theorem size_dia (d : n → Kˣ) (h : ∀ i, sp v (d i) ≤ b) :
    Size v (dia d) (exp b) := by
  intro i j
  rw [dia_val, diagonal_apply]
  split
  · rw [← exp_sp, exp_le_exp]
    exact h i
  · rw [map_zero]; exact (exp_pos _).le

theorem iso_one : Iso v (1 : GL n K) := ⟨size_one, inv_one (G := GL n K) ▸ size_one⟩

theorem Iso.inv (hA : Iso v A) : Iso v A⁻¹ := ⟨hA.2, inv_inv A ▸ hA.1⟩

theorem Iso.mul (hA : Iso v A) (hv : IsNonarchimedean v) (hB : Iso v B) : Iso v (A * B) := by
  constructor
  · simpa only [one_mul] using hA.1.mul hv hB.1
  · rw [_root_.mul_inv_rev]
    simpa only [one_mul] using hB.2.mul hv hA.2

theorem Iso.lcd_zero (hA : Iso v A) (hv : IsNonarchimedean v) : lcd v A = 0 :=
  le_antisymm (by simpa only [one_pow, exp_le_one_iff] using hA.1.det_le hv)
    (by simpa only [one_pow, exp_le_one_iff, lcd_inv, neg_nonpos] using hA.2.det_le hv)

theorem Iso.mk (hv : IsNonarchimedean v) (hA : Size v A 1) (h : v A.val.det = 1) : Iso v A := by
  refine ⟨hA, ?_⟩
  intro i j
  rw [← mul_one (v _), ← h, ← map_mul]
  have Hd := det_updateCol_sum A.val i (fun k => (A⁻¹) k j)
  rw [← smul_eq_mul, ← Hd]
  rw [h, ← Finset.prod_const_one (s := Finset.univ (α := n))]
  apply av_det_le v hv _ (fun _ => 1)
  intro k l
  rw [updateCol_apply]
  split
  · have hone : (A * A⁻¹) k j = ∑ i, (A⁻¹) i j • A k i := by
      rw [Units.val_mul, Matrix.mul_apply]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm ..)
    rw [← hone, mul_inv_cancel]
    exact size_one k j
  · exact hA k l

theorem Tri.det {ρ : n → ℕ} {M : Matrix n n K} (h : Tri ρ M) :
    M.det = ∏ i, M i i := by
  rw [det_apply', Finset.sum_eq_single_of_mem (1 : Equiv.Perm n) (Finset.mem_univ _) ?_]
  · simp
  intro σ _ hσ
  apply mul_eq_zero_of_right
  by_contra! hn
  apply hσ
  have hm (i) := h (σ i) i (Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ _))
  ext i
  change σ i = i
  by_contra hi
  apply (Equiv.sum_comp σ ρ).not_lt
  exact Finset.sum_lt_sum
    (fun i _ => (hm i).elim (fun e => le_of_eq (congrArg ρ e)) le_of_lt)
    ⟨i, Finset.mem_univ _, (hm i).resolve_left hi⟩

section echelon

private theorem mul_swap_col (A : GL n K) (i j k l : n) :
    (A * GeneralLinearGroup.swap K i j) k l = A k (Equiv.swap i j l) :=
  congrFun (vecMul_swap i j (A k)) l

private theorem iso_swap (i j : n) : Iso v (GeneralLinearGroup.swap K i j) := by
  have H : Size v (GeneralLinearGroup.swap K i j) 1 := by
    intro k l
    rw [← one_mul (GeneralLinearGroup.swap K i j), mul_swap_col]
    exact size_one k _
  exact ⟨H, H⟩

/-- Add multiples of column i to each column. -/
private theorem shear (hv : IsNonarchimedean v) (i : n) (x : n → K)
    (h : ∀ j, v (x j) ≤ 1) (h0 : x i = 0) :
    ∃ Q : GL n K, Iso v Q ∧ ∀ (A : GL n K) k l, (A*Q) k l = A k l + A k i * x l := by
  let Y : Matrix n n K := .of fun k l => if k = i then x l else 0
  let M : Matrix n n K := 1 + Y
  have hd : M.det = 1 := by
    have ht : Tri (fun j => if j = i then 0 else 1) M := by
      intro k l hn
      refine or_iff_not_imp_left.mpr fun hkl => ?_
      by_cases hk : k = i
      · subst k; simp [Ne.symm hkl]
      · exact (hn (by simp [M, Y, hkl, hk])).elim
    rw [ht.det]
    exact Finset.prod_eq_one fun k _ => by
      by_cases hk : k = i
      · subst k; simp [M, Y, h0]
      · simp [M, Y, hk]
  let Q := GeneralLinearGroup.mkOfDetNeZero M (hd ▸ one_ne_zero)
  refine ⟨Q, Iso.mk hv ?_ ?_, ?_⟩
  · intro k l
    have hY : v (Y k l) ≤ 1 := by
      dsimp [Y]
      split
      · exact h _
      · simp
    exact (hv _ _).trans (max_le (@size_one _ _ _ v _ _ k l) hY)
  · change v M.det = 1
    rw [hd, map_one]
  · intro A k l
    change (A.val * (1 + Y)) k l = _
    rw [mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply]
    simp [Y]

/-- One pivot on a trailing square s, not affecting earlier columns. -/
private theorem pivot (hv : IsNonarchimedean v) (A : GL n K)
    (s : Finset n) (hs : s.Nonempty)
    (hzero : ∀ k l, k ∉ s → l ∈ s → A k l = 0) :
    ∃ i ∈ s, ∃ Q : GL n K, Iso v Q ∧
      (∀ k l, l ∉ s → (A*Q) k l = A k l) ∧
      (∀ k l, k ∉ s → l ∈ s → (A*Q) k l = 0) ∧
      (∀ l ∈ s, i ≠ l → (A*Q) i l = 0) ∧
      (∀ k, v ((A*Q) k i) ≤ v ((A*Q) i i)) := by
  obtain ⟨⟨i,j⟩, hij, hmax⟩ :=
    Finset.exists_max_image _ (fun r : n × n => v (A r.1 r.2)) (hs.product hs)
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
  have perm {l} (hl : l ∈ s) : Equiv.swap i j l ∈ s := by
    by_cases hil : l = i
    · rw [hil, Equiv.swap_apply_left]; exact hj
    by_cases hjl : l = j
    · rw [hjl, Equiv.swap_apply_right]; exact hi
    rwa [Equiv.swap_apply_of_ne_of_ne hil hjl]
  let W := GeneralLinearGroup.swap K i j
  let B := A * W
  have b k l : B k l = A k (Equiv.swap i j l) := mul_swap_col ..
  have bz k l hk hl : B k l = 0 := (b k l).trans (hzero _ _ hk (perm hl))
  have bm k l (hl : l ∈ s) : v (B k l) ≤ v (B i i) := by
    by_cases hk : k ∈ s
    · rw [b, b, Equiv.swap_apply_left]
      exact hmax (k,Equiv.swap i j l) (Finset.mem_product.mpr ⟨hk, perm hl⟩)
    rw [bz k l hk hl, map_zero]
    exact v.nonneg _
  let x l := if l ∈ s ∧ i ≠ l then -(B i l / B i i) else 0
  have hx l : v (x l) ≤ 1 := by
    unfold x
    split
    · rename_i hl
      rw [v.map_neg, map_div₀]
      exact div_le_one_of_le₀ (bm _ _ hl.1) (v.nonneg _)
    · simp
  have xi : x i = 0 := ite_eq_right (fun h => h.2 rfl)
  obtain ⟨Y, iy, Hy⟩ := shear hv i x hx xi
  have col k l : (A*(W*Y)) k l = B k l + B k i * x l := by
    rw [← mul_assoc]; exact Hy ..
  refine ⟨i, hi, W*Y, (iso_swap ..).mul hv iy, ?_, ?_, ?_, ?_⟩
  · intro k l hl
    have : x l = 0 := ite_eq_right (fun h => hl h.1)
    rw [col, this, mul_zero, add_zero, b, Equiv.swap_apply_of_ne_of_ne]
    · exact ne_of_mem_of_not_mem hi hl |>.symm
    · exact ne_of_mem_of_not_mem hj hl |>.symm
  · intro k l hk hl
    rw [col, bz _ _ hk hl, bz _ _ hk hi, zero_mul, add_zero]
  · intro l hl hil
    rw [col]
    by_cases h : B i i = 0
    · have hm := bm i l hl
      rw [h, map_zero] at hm
      rw [h, zero_mul, add_zero]
      exact not_not.mp fun h' => (v.pos h').not_ge hm
    · dsimp only [x]
      rw [ite_eq_left (And.intro hl hil), mul_neg, mul_div_cancel₀ _ h, add_neg_cancel]
  · intro k
    rw [col, col i, xi, mul_zero, add_zero, mul_zero, add_zero]
    exact bm _ _ hi

private theorem echelon (hv : IsNonarchimedean v) (A : GL n K)
    (s : Finset n) (hzero : ∀ k l, k ∉ s → l ∈ s → A k l = 0) :
    ∃ (Q : GL n K) (ρ : n → ℕ), Iso v Q ∧ (∀ k, ρ k ≤ s.card) ∧
      (∀ k l, l ∉ s → (A*Q) k l = A k l) ∧
      (∀ k l, l ∈ s → v ((A*Q) k l) ≤ v ((A*Q) l l)) ∧
      (∀ k l, l ∈ s → (A*Q) k l ≠ 0 → k ∈ s ∧ (k = l ∨ ρ k < ρ l)) := by
  induction s using Finset.strongInductionOn generalizing A with | _ s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine ⟨1, fun _ => 0, iso_one, ?_⟩; simp
  obtain ⟨i,hi,Y,iy,yoff,yz,yz',yi⟩ := pivot hv A s hs hzero
  have hz k l (hk : k ∉ s.erase i) (hl : l ∈ s.erase i) : (A*Y) k l = 0 := by
    obtain ⟨hli,hls⟩ := Finset.mem_erase.mp hl
    by_cases e : k = i
    · subst k; exact yz' _ hls hli.symm
    · exact yz _ _ (fun h => hk (Finset.mem_erase.mpr ⟨e,h⟩)) hls
  obtain ⟨Z,ρ,iz,hρ,zoff,zb,zt⟩ := ih _ (Finset.erase_ssubset hi) (A*Y) hz
  have ρlt k : ρ k < s.card := (hρ k).trans_lt (Finset.card_erase_lt_of_mem hi)
  have ci k := zoff k i (Finset.notMem_erase _ _)
  refine ⟨Y*Z, fun k => if k=i then s.card else ρ k, iy.mul hv iz, ?_⟩
  rw [← mul_assoc]
  refine ⟨fun k => ?_, fun k l hl => ?_, fun k l hl => ?_, fun k l hl hn => ?_⟩
  · beta_reduce
    split
    · exact le_rfl
    · exact (ρlt k).le
  · exact (zoff k l (fun h => hl (Finset.mem_erase.mp h).2)).trans (yoff k l hl)
  · by_cases h : l = i
    · subst l; rw [ci, ci]; exact yi k
    · exact zb _ _ (Finset.mem_erase.mpr ⟨h,hl⟩)
  · by_cases h : l = i
    · subst l
      rw [ci] at hn
      have hk : k ∈ s := not_not.mp fun h => hn (yz _ _ h hi)
      refine ⟨hk, or_iff_not_imp_left.mpr fun h => ?_⟩
      simpa only [ite_eq_right h, ite_eq_left] using ρlt k
    · obtain ⟨hk,r⟩ := zt _ _ (Finset.mem_erase.mpr ⟨h,hl⟩) hn
      obtain ⟨hki,hks⟩ := Finset.mem_erase.mp hk
      exact ⟨hks, by simpa only [ite_eq_right hki, ite_eq_right h] using r⟩

end echelon

theorem exists_sing_tri (hv : IsNonarchimedean v) (A : GL n K) :
    ∃ d, Sing v A d ∧ TDiag v A d := by
  obtain ⟨Q,ρ,iq,_,_,hb,ht⟩ := echelon hv A Finset.univ (by simp)
  let B := A*Q
  have t : Tri ρ B.val := fun i j h => (ht i j (Finset.mem_univ _) h).2
  have hb' i j : v (B i j) ≤ v (B j j) := hb i j (Finset.mem_univ _)
  have nd : B.val.det ≠ 0 := (GeneralLinearGroup.det B).ne_zero
  rw [t.det, Finset.prod_ne_zero_iff] at nd
  let d i := Units.mk0 (B i i) (nd i (Finset.mem_univ _))
  refine ⟨d, ?_, Q, ρ, iq, t, fun _ => rfl⟩
  let P := B * dia (d⁻¹)
  have bp : P * dia d = B := by dsimp only [P]; rw [map_inv, inv_mul_cancel_right]
  have pd : P.val.det = 1 := by
    apply mul_right_cancel₀ (show (dia d).val.det ≠ 0 from (GeneralLinearGroup.det (dia d)).ne_zero)
    rw [one_mul, ← det_mul, ← Units.val_mul, bp, t.det, dia_val, det_diagonal]
    rfl
  refine ⟨P,Q⁻¹,Iso.mk hv ?_ (by rw [pd,map_one]),iq.inv,?_⟩
  · intro i j
    apply le_of_mul_le_mul_right _ (v.pos (d j).ne_zero)
    rw [one_mul, ← map_mul, ← mul_dia, bp]
    exact hb' i j
  · rw [bp]
    exact (mul_inv_cancel_right A Q).symm

variable {d : n → Kˣ}

theorem exists_sing (hv : IsNonarchimedean v) (A : GL n K) : ∃ d, Sing v A d :=
  (exists_sing_tri hv A).imp fun _ h => h.1

theorem Sing.sum (h : Sing v A d) (hv : IsNonarchimedean v) :
    ∑ i, sp v (d i) = lcd v A := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := h
  rw [lcd_mul, lcd_mul, hp.lcd_zero hv, hq.lcd_zero hv, add_zero, zero_add, lcd_dia]

theorem Sing.size (h : Sing v A d) (hv : IsNonarchimedean v)
    (hbound : ∀ i, sp v (d i) ≤ b) : Size v A (exp b) := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := h
  simpa only [one_mul, mul_one] using (hp.1.mul hv (size_dia d hbound)).mul hv hq.1

theorem Sing.left (h : Sing v A d) (hv : IsNonarchimedean v) (hB : Iso v B) :
    Sing v (B*A) d := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := h
  exact ⟨_, Q, hB.mul hv hp, hq, by simp only [mul_assoc]⟩

theorem Sing.right (h : Sing v A d) (hv : IsNonarchimedean v) (hB : Iso v B) :
    Sing v (A*B) d := by
  obtain ⟨P,Q,hp,hq,rfl⟩ := h
  exact ⟨P, _, hp, hq.mul hv hB, mul_assoc ..⟩

theorem TDiag.left (h : TDiag v A d) (e : n → Kˣ) : TDiag v (dia e * A) (e*d) := by
  obtain ⟨Q,ρ,hq,t,hd⟩ := h
  refine ⟨Q,ρ,hq,?_,?_⟩
  · intro i j hn
    rw [mul_assoc, dia_mul] at hn
    exact t _ _ (right_ne_zero_of_mul hn)
  · intro i
    rw [mul_assoc, dia_mul, hd]
    rfl

theorem TDiag.sum (h : TDiag v A d) (hv : IsNonarchimedean v) :
    ∑ i, sp v (d i) = lcd v A := by
  obtain ⟨Q,ρ,hq,t,hd⟩ := h
  have : lcd v (A*Q) = lcd v A := by rw [lcd_mul, hq.lcd_zero hv, add_zero]
  apply exp_injective
  rw [← this, exp_sum, exp_lcd, t.det, map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [exp_sp, hd]

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Determinant
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree

open Real Matrix

section hinge

variable {K n : Type} [Field K] [Fintype n] [DecidableEq n]
variable {v : AbsoluteValue K ℝ}
variable {A B : GL n K} {d e : n → Kˣ}

/--
The diagonal of a triangular representative is majorized (in log-price) by the
singular values. Replace low-price rows with diagonal rows at a price threshold
to witness the left-hand side as a determinant. After an isometric column
change the entries have column bounds giving the right-hand side.
-/
private theorem hinge_max (hv : IsNonarchimedean v)
    (hs : Sing v A d) (he : TDiag v A e) (u : Kˣ) :
    ∑ i, max (sp v (e i)) (sp v u) ≤ ∑ i, max (sp v (d i)) (sp v u) := by
  obtain ⟨R,ρ,ir,t,td⟩ := he
  let M : Matrix n n K := .of fun i j =>
    if sp v u ≤ sp v (e i) then (A*R) i j else if i=j then (u : K) else 0
  have mt : Tri ρ M := by
    intro i j
    unfold M; rw [of_apply]
    split
    · exact t i j
    · split
      · exact fun _ => Or.inl ‹_›
      · exact fun h => (h rfl).elim
  have md : v M.det = exp (∑ i, max (sp v (e i)) (sp v u)) := by
    rw [mt.det, map_prod, exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold M; rw [of_apply]
    split
    · rw [td, max_eq_left ‹_›, exp_sp]
    · rename_i h
      rw [ite_eq_left rfl, max_eq_right (le_of_not_ge h), exp_sp]
  obtain ⟨P,Q,hp,hq,hA⟩ := hs.right hv ir
  rw [← exp_le_exp, ← md, exp_sum]
  have md' : v (M * (Q⁻¹).val).det = v M.det := by
    rw [det_mul, map_mul, ← exp_lcd, hq.inv.lcd_zero hv, exp_zero, mul_one]
  rw [← md']
  apply av_det_le v hv
  intro i j
  by_cases hi : sp v u ≤ sp v (e i)
  · have heq : (M * (Q⁻¹).val) i j = (P * dia d) i j := by
      calc
        _ = (A * R * Q⁻¹) i j := by
          rw [Matrix.mul_apply, Units.val_mul, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun _ _ => by unfold M; rw [of_apply, ite_eq_left hi]
        _ = _ := by rw [hA, mul_inv_cancel_right]
    rw [heq, mul_dia, map_mul]
    apply le_trans (mul_le_of_le_one_left (v.nonneg _) (hp.1 i j))
    rw [← exp_sp]
    exact exp_le_exp.mpr (le_max_left ..)
  · have heq : (M * (Q⁻¹).val) i j = (u : K) * (Q⁻¹) i j := by
      rw [Matrix.mul_apply]
      simp [M, hi, ite_mul]
    rw [heq, map_mul]
    apply le_trans (mul_le_of_le_one_right (v.nonneg _) (hq.2 i j))
    rw [← exp_sp]
    exact exp_le_exp.mpr (le_max_right ..)

private theorem hinge (hv : IsNonarchimedean v)
    (hs : Sing v A d) (he : TDiag v A e) (u : Kˣ) :
    ∑ i, |sp v (e i) - sp v u| ≤ ∑ i, |sp v (d i) - sp v u| := by
  have h (x y : ℝ) : |x-y| = max x y + max x y - x - y := by
    rcases le_total y x with hy | hy
    · rw [abs_of_nonneg (sub_nonneg.mpr hy), max_eq_left hy]
      abel
    · rw [abs_of_nonpos (sub_nonpos.mpr hy), max_eq_right hy]
      abel
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [he.sum hv, hs.sum hv]
  have H := hinge_max hv hs he u
  exact sub_le_sub_right (sub_le_sub_right (add_le_add H H) _) _

private theorem absmid (x y z t : ℝ) (h : x + y = z + z) :
    |z-t| ≤ (|x-t| + |y-t|) / 2 := by
  rw [le_div_iff₀' (by norm_num), ← abs_of_pos (show (0 : ℝ) < 2 from zero_lt_two), ← abs_mul]
  rw [two_mul, sub_add_sub_comm, ← h, ← sub_add_sub_comm]
  exact abs_add_le ..

/-- Main energy comparison. At $u=e_j$ the midpoint hinge saves the jth shift,
so summing hinges there gains the sum of absolute shifts over all indices.
-/
private theorem mid_energy (hv : IsNonarchimedean v)
    (hs : Sing v A d) (r m : n → Kˣ) (hr : Sing v (dia r * A) d)
    (hm : ∀ i, sp v (m i) = sp v (r i) / 2)
    (he : TDiag v (dia m * A) e) :
    energy v e + ∑ i, |sp v (m i)| ≤ energy v d := by
  let a := m⁻¹ * e
  let b := r * a
  have ha := he.left m⁻¹
  rw [map_inv, inv_mul_cancel_left] at ha
  have hb := ha.left r
  let F (u : Kˣ) i := (|sp v (a i) - sp v u| + |sp v (b i) - sp v u|) / 2
  have ea i : sp v (a i) = -sp v (m i) + sp v (e i) := by
    rw [← sp_inv, ← sp_mul]; rfl
  have eb i : sp v (b i) = sp v (m i) + sp v (e i) := by
    rw [show b i = r i * a i from rfl, sp_mul, ea, hm]; ring
  have low u i : |sp v (e i) - sp v u| ≤ F u i :=
    absmid _ _ _ _ (by rw [ea, eb]; abel)
  have spike i : F (e i) i = |sp v (m i)| := by
    unfold F
    rw [ea, eb, add_sub_cancel_right, add_sub_cancel_right, abs_neg, add_self_div_two]
  have high u : ∑ i, F u i ≤ ∑ i, |sp v (d i) - sp v u| := by
    unfold F
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    exact (div_le_div_of_nonneg_right
      (add_le_add (hinge hv hs ha u) (hinge hv hr hb u)) (by norm_num)).trans_eq (add_self_div_two _)
  unfold energy
  calc
    _ ≤ ∑ j, ∑ i, F (e j) i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← le_sub_iff_add_le', ← Finset.sum_sub_distrib]
      apply le_trans _ (Finset.single_le_sum (fun i _ => sub_nonneg.mpr (low (e j) i))
        (Finset.mem_univ j))
      rw [sub_self, abs_zero, sub_zero, spike]
    _ ≤ ∑ j, ∑ i, |sp v (d i) - sp v (e j)| := Finset.sum_le_sum fun j _ => high (e j)
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun j _ =>
        le_trans (Finset.sum_le_sum fun i _ =>
          (abs_sub_comm (sp v (d j)) _).le.trans (low (d j) i)) (high (d j))

end hinge

section SAT

variable {J K : Type} [Fintype J] [Field K]
variable {D : J → Type} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

variable {v : AbsoluteValue K ℝ} {f : (∀ j, GL (D j) K) → ℝ}

theorem MatrixPrice.iso (hf : MatrixPrice v f) (A B : ∀ j, GL (D j) K) (ha : ∀ j, Iso v (A j)) :
    f (A * B) ≤ f B := by
  simpa using hf.left A B (fun _ => 0) (fun j => exp_zero ▸ (ha j).1)

private theorem min_energy (hv : IsNonarchimedean v) (f : (∀ j, GL (D j) K) → ℝ)
    (A : ∀ j, GL (D j) K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B d, f B ≤ f A ∧ (∀ j, lcd v (B j) = lcd v (A j)) ∧
      (∀ j, Sing v (B j) (d j)) ∧
      ∀ C e, f C ≤ f B → (∀ j, lcd v (C j) = lcd v (B j)) →
        (∀ j, Sing v (C j) (e j)) → total v d ≤ total v e + δ := by
  let S : Set ℝ := {x | ∃ B d, f B ≤ f A ∧ (∀ j, lcd v (B j) = lcd v (A j)) ∧
    (∀ j, Sing v (B j) (d j)) ∧ x = total v d}
  have hn : S.Nonempty := by
    choose d hd using fun j => exists_sing hv (A j)
    exact ⟨total v d,A,d,le_rfl,fun _ => rfl,hd,rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, d, _, _, _, rfl⟩
    unfold total energy
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨_,⟨B,d,hf,hl,hd,rfl⟩,h⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right _ hδ)
  refine ⟨B,d,hf,hl,hd,fun C e hc hl' he => ?_⟩
  have heS : total v e ∈ S :=
    ⟨C,e,hc.trans hf,fun j => (hl' j).trans (hl j),he,rfl⟩
  exact h.le.trans (add_le_add_left (csInf_le hb heS) _)

/-- There is a tuple B in the given price sublevel and with fixed determinant prices that
conjugates every allowed symmetry into the exp(2δ)-ball.
-/
private theorem near_center (hv : IsNonarchimedean v) (ho : Function.Surjective (sp v))
    (hf : MatrixPrice v f) (A : ∀ j, GL (D j) K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B, f B ≤ f A ∧ (∀ j, lcd v (B j) = lcd v (A j)) ∧
      ∀ U, (∀ j, Iso v (U j)) → f (B * U) ≤ f B →
      ∀ j, Size v (B j * U j * (B j)⁻¹) (exp (2 * δ)) := by
  obtain ⟨B,d,hBA,hBl,hBd,hmin⟩ := min_energy hv f A hδ
  refine ⟨B,hBA,hBl,?_⟩
  intro U hu hu'
  choose r hr using fun j => exists_sing hv (B j * U j * (B j)⁻¹)
  choose P Q hp hq heq using hr
  choose m hm using fun j i => ho (sp v (r j i) / 2)
  let C j := dia (m j) * (Q j * B j)
  have hr j : Sing v (B j * U j * (B j)⁻¹) (r j) := ⟨_,_,hp j,hq j,heq j⟩
  have endpoint j : dia (r j) * (Q j * B j) = (P j)⁻¹ * (B j * U j) := by
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, ← heq, inv_mul_cancel_right]
  have hc : f C ≤ f B := by
    apply (hf.mid (Q*B) r m hm).trans
    refine max_le (hf.iso Q B hq) ?_
    rw [show (fun j => dia (r j) * (Q*B) j) = P⁻¹ * (B*U) from funext endpoint]
    exact (hf.iso P⁻¹ (B*U) (fun j => (hp j).inv)).trans hu'
  have hcl j : lcd v (C j) = lcd v (B j) := by
    have m0 : lcd v (dia (m j)) = 0 := by
      rw [lcd_dia]
      simp_rw [hm j]
      rw [← Finset.sum_div, (hr j).sum hv, lcd_mul, lcd_mul, lcd_inv, (hu j).lcd_zero hv,
        add_zero, add_neg_cancel, zero_div]
    unfold C
    rw [lcd_mul, lcd_mul, m0, (hq j).lcd_zero hv, zero_add, zero_add]
  choose e he het using fun j => exists_sing_tri hv (C j)
  let Dm j := ∑ i, |sp v (m j i)|
  have energy_ok : total v e + ∑ j, Dm j ≤ total v d := by
    unfold total
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    refine mid_energy hv ((hBd j).left hv (hq j)) (r j) (m j) ?_ (hm j) (het j)
    rw [endpoint]
    exact ((hBd j).right hv (hu j)).left hv (hp j).inv
  have cost : ∑ j, Dm j ≤ δ := by
    have := energy_ok.trans (hmin C e hc hcl he)
    exact le_of_add_le_add_left this
  intro j
  have cj : Dm j ≤ δ :=
    (Finset.single_le_sum (f := Dm)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ j)).trans cost
  refine (hr j).size hv (fun i => ?_)
  rw [← div_le_iff₀' (by norm_num), ← hm j i]
  exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |sp v (m j i)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans cj)

private theorem inv_of_span {n Γ : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (hv : IsNonarchimedean v)
    {U : Γ → GL n K} {loss : ℝ}
    (hs : SpanTest v U loss) (B : GL n K) (b : ℝ)
    (h : ∀ g, Size v (B * U g * B⁻¹) (exp b)) :
    Size v B⁻¹ (exp (b + loss - lcd v B / Fintype.card n)) := by
  obtain ⟨⟨j,i⟩,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun p : n × n => v (B p.1 p.2)) Finset.univ_nonempty
  have hbm : Size v B (v (B j i)) := fun j i => hm (j,i) (Finset.mem_univ _)
  have lb : exp (lcd v B / Fintype.card n) ≤ v (B j i) := by
    have hn : Fintype.card n ≠ 0 := Fintype.card_ne_zero
    apply le_of_pow_le_pow_left₀ hn (v.nonneg _)
    rw [← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
    exact hbm.det_le hv
  intro k l
  rw [exp_sub, le_div_iff₀' (exp_pos _)]
  apply (mul_le_mul_of_nonneg_right lb (v.nonneg _)).trans
  rw [← map_mul]
  refine hs (fun i k => B j i * (B⁻¹) k l) b ?_ i k
  intro g
  apply le_trans _ (h g j l)
  refine (congrArg v ?_).le
  rw [mul_assoc, Units.val_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Units.val_mul, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, mul_comm _ (U g i k)]

open Filter Topology

theorem det_bound [∀ j, Nonempty (D j)]
    (hv : IsNonarchimedean v) (ho : Function.Surjective (sp v)) (hf : MatrixPrice v f)
    {Γ : Type} (U : Γ → ∀ j, GL (D j) K)
    (hu : ∀ g j, Iso v (U g j)) (hi : ∀ B g, f (B * U g) ≤ f B)
    (loss : J → ℝ) (hs : ∀ j, SpanTest v (fun g => U g j) (loss j))
    (A : ∀ j, GL (D j) K) :
    f 1 + ∑ j, (lcd v (A j) / Fintype.card (D j) - loss j) ≤ f A := by
  let fees δ j := 2*δ + loss j - lcd v (A j) / Fintype.card (D j)
  let bound δ := f A + ∑ j, fees δ j
  have ct : Continuous bound :=
    continuous_const.add (continuous_finsetSum _ fun _ _ =>
      ((continuous_const.mul continuous_id').add continuous_const).sub continuous_const)
  have pos (δ : ℝ) (hδ : 0 < δ) : f 1 ≤ bound δ := by
    obtain ⟨B,hBA,hBl,hconj⟩ := near_center hv ho hf A hδ
    rw [← inv_mul_cancel B]
    refine (hf.left _ _ (fees δ) ?_).trans (add_le_add_left hBA _)
    intro j
    unfold fees
    rw [← hBl]
    apply inv_of_span hv (hs j)
    exact fun g => hconj _ (hu g) (hi B g) j
  have clim : Tendsto bound (𝓝[>] 0) (𝓝 (bound 0)) :=
    (ct.tendsto 0).mono_left nhdsWithin_le_nhds
  have atZero : f 1 ≤ bound 0 := ge_of_tendsto clim (eventually_nhdsWithin_of_forall pos)
  rw [← le_sub_iff_add_le, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simpa only [bound, fees, mul_zero, zero_add, neg_sub] using atZero

end SAT

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Tensor
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subalgebra _root_.OAI.NumberTheory.Beal.Cone.Leg.Closed.mem_subring _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_power _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_tap _root_.OAI.NumberTheory.Beal.Cone.Leg.closed_zero _root_.OAI.NumberTheory.Beal.Cone.Leg.power_const _root_.OAI.NumberTheory.Beal.Cone.Leg.power_zero _root_.OAI.NumberTheory.Beal.Cone.PriceAt.scale_int _root_.OAI.NumberTheory.Beal.Cone.PriceModel.av_scl _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_ne_zero _root_.OAI.NumberTheory.Beal.Cone.PriceModel.scl_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open Cone Real Matrix OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

variable {L : PriceModel} {X J : Type} {D E : J → Type}

section
variable [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)] (f : Lines L X D)

theorem Lines.act_mul (A B : ∀ j, GL (D j) L.K) : f.act (A*B) = (f.act B).act A := by
  funext j x
  simp [act]

theorem Lines.act_dia (r : ∀ j, D j → L.Kˣ) (j : J) (x : X) (k : D j) :
    f.act (fun j => dia (r j)) j x k = r j k * f j x k := by
  simp [act, dia, mulVec_diagonal]

end

namespace Stage

variable [Fintype J] (S : Stage L X J)

section basic
variable [∀ j, Finite (D j)]

theorem total_apply [Fintype X] (f : Lines L X D) (p : S.c.idx × (∀ j, D j)) :
    (S.fam f).total p = ∑ x, S.c.coeff x p.1 * ∏ j, f j x (p.2 j) :=
  Fam.total_apply _ _

variable [Finite X] {f : Lines L X D}

theorem val_scale (f g : Lines L X D) (a : J → L.K) (ha : ∀ j, a j ≠ 0)
    (he : ∀ j x k, g j x k = a j * f j x k) :
    S.val g = S.val f + ↑(∑ j, log (L.av (a j))) := by
  let := Fintype.ofFinite X
  have e : (S.fam g).total = (∏ j, a j) • (S.fam f).total := by
    funext p
    simp [total_apply, he, Finset.prod_mul_distrib, Finset.mul_sum, mul_left_comm]
  rw [val, e, FlexPrice.val_smul, add_comm]
  congr 1
  rw [map_prod, logBot_prod, WithBot.coe_sum]
  exact Finset.sum_congr rfl fun j _ => logBot_of_ne_zero (L.av.pos (ha j)).ne'

theorem val_eq_ord [Nonempty X]
    (M : J → Leg L X) {b : Body L X} (hc : b.Gen S.c) (hb : b.Sep)
    (hf : ∀ j, (M j).Gen (fun k x => f j x k)) :
    S.val f = ↑(b + ∑ j, (M j).atSite (S.h j)).ord := by
  have g := hc.add (Body.gen_sum (fun j => (hf j).atSite (S.h j)))
  exact Proof.val_ord g (hb.add_right _)

-- Adapts (modified) `Leg.Gen.sim` to legs without unit.
theorem val_mono [∀ j, Finite (E j)] {g : Lines L X E}
    (h : ∀ j k, (fun x => f j x k) ∈
      Submodule.span L.int (Set.range (fun i x => g j x i))) :
    S.val f ≤ S.val g := by
  refine Proof.val_le_of_sim ((Fam.sim_refl S.c).tmul (Fam.Sim.tpi fun j => ?_))
  let := Fintype.ofFinite (E j)
  choose a ha using fun k => (Submodule.mem_span_range_iff_exists_fun _).mp (h j k)
  refine Fam.sim_iff.mpr ⟨(fun p => a p.2 p.1), Layout.At.pure (s := S.h j) ?_, ?_⟩
  · intro p q h; dsimp only; rw [h.1 rfl, h.2 rfl]
  · intro x k
    refine (congrFun (ha k).symm x).trans ?_
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem val_le_ord [Nonempty X]
    (M : J → Leg L X) {b : Body L X} (hc : b.Gen S.c) (hb : b.Sep)
    (hf : ∀ j k, (fun x => f j x k) ∈ (M j).space) :
    S.val f ≤ ↑(b + ∑ j, (M j).atSite (S.h j)).ord := by
  choose n g hg using fun j => (M j).exists_gen
  rw [← S.val_eq_ord (f := fun j x k => g j k x) M hc hb hg]
  exact S.val_mono (fun j k => (hg j).symm.le (hf j k))

theorem val_le_reindex {g : Lines L X D}
    (e : Equiv.Perm X)
    (hc : (S.c.comap e).Sim L.int S.c)
    (hf : ∀ j x, f j x = g j (e x)) :
    S.val f ≤ S.val g := by
  have hs : ((S.fam g).comap e).Sim L.int (S.fam f) := by
    rw [show f = fun j x => g j (e x) from funext fun j => funext (hf j)]
    exact hc.tmul (Fam.sim_refl (Fam.tpi (fun j => Fam.atom (S.h j)
      (fun k x => g j (e x) k))))
  have ht : ((S.fam g).comap e).total = (S.fam g).total := by
    let := Fintype.ofFinite X
    funext p
    rw [Fam.total_apply, Fam.total_apply]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [val, val, ← ht]
  exact Proof.val_le_of_sim hs

end basic

section proj

variable [Finite X] [∀ j, Finite (D j)]
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

/-- Find a high-priced block among those indexed by the per-line labels. -/
theorem proj {s : Finset Plane}
    (hs : s.Nonempty)
    (hc : S.c.lay.supp ⊆ s)
    (hh : ∀ j, S.h j ∈ s)
    (label : ∀ j, D j → A) (f : Lines L X D) :
    ∃ d : J → A, S.val f ≤
      S.val (fun j x k => if label j k = d j then f j x k else 0) +
      ↑(Flat.width s * log (Nat.card (J → A))) := by
  classical
  have hL : (S.fam f).lay.supp ⊆ s := by
    refine (Layout.supp_prod ..).trans (Set.union_subset hc ?_)
    refine (Layout.supp_pi ..).trans (Set.iUnion_subset fun j => ?_)
    exact (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr (hh j))
  let F (d : J → A) : Lines L X D := fun j x k =>
    if label j k = d j then f j x k else 0
  have hsum : ∑ d, (S.fam (F d)).total = (S.fam f).total := by
    let := Fintype.ofFinite X
    funext p
    refine (Finset.sum_apply p _ (fun d => (S.fam (F d)).total)).trans ?_
    rw [Finset.sum_eq_single (fun j => label j (p.2 j))]
    · simp [total_apply, F]
    · intro d _ hd
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hd.symm
      rw [total_apply]
      exact Finset.sum_eq_zero fun x _ => mul_eq_zero_of_right _
        (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj))
    · simp
  rw [Nat.card_eq_fintype_card, val, ← hsum]
  exact L.price.exists_term hs hL _

end proj

variable [Finite X] [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

theorem val_act_le (f : Lines L X D) (A : ∀ j, GL (D j) L.K) (b : J → ℝ)
    (hb : ∀ j, Size L.av (A j) (exp (b j))) :
    S.val (f.act A) ≤ S.val f + ↑(∑ j, b j) := by
  choose a ha using fun j => L.onto _ (exp_pos (b j))
  have n (j) : a j ≠ 0 := L.av.pos_iff.mp (by rw [ha]; exact exp_pos _)
  let g : Lines L X D := fun j x k => a j * f j x k
  have e := S.val_scale f g a n (fun _ _ _ => rfl)
  simp_rw [ha, log_exp] at e
  rw [← e]
  refine S.val_mono fun j k => ?_
  have hi (i) : A j k i / a j ∈ L.int := by
    rw [L.mem_int, map_div₀, ha, div_le_one (exp_pos _)]
    exact hb j k i
  apply (Submodule.mem_span_range_iff_exists_fun _).mpr
  refine ⟨fun i => ⟨_,hi i⟩, ?_⟩
  funext x
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (A j k i / a j) * (a j * _) = _
  rw [← mul_assoc, div_mul_cancel₀ _ (n j)]

private theorem val_half {Y : Type} [Finite Y] (M : Layout Plane Y)
    (T d₀ d₁ : Y → L.K)
    (h₀ : M.Pure d₀) (h₁ : M.Pure d₁)
    (n₀ : ∀ y, d₀ y ≠ 0) (n₁ : ∀ y, d₁ y ≠ 0)
    (hn : ∀ y, log (L.av (d₀ y)) + log (L.av (d₁ y)) = 0) :
    L.price.val M T ≤ max (L.price.val M (T*d₀)) (L.price.val M (T*d₁)) := by
  by_cases h : T = 0
  · simp [h]
  obtain ⟨y,hy⟩ := Function.ne_iff.mp h
  rw [L.price.val_eq_real _ h,
    L.price.val_eq_real _ (Function.ne_iff.mpr ⟨y,mul_ne_zero hy (n₀ y)⟩),
    L.price.val_eq_real _ (Function.ne_iff.mpr ⟨y,mul_ne_zero hy (n₁ y)⟩),
    ← WithBot.coe_max, WithBot.coe_le_coe]
  have k := L.core.diag (M.map (fun a => (a,a))) T d₀ d₁
    (t := 1/2) (by constructor <;> norm_num) (h₀.map _) (h₁.map _) n₀ n₁
    (fun y => by linear_combination hn y / 2)
  simp only [← Layout.map_comp, Function.comp_def, ← add_smul,
    sub_add_cancel, one_smul, show M.map (fun x => x) = M from M.map_id] at k
  apply k.trans
  generalize L.price.real M (T * d₀) = x, L.price.real M (T * d₁) = z
  linarith only [le_max_left x z, le_max_right x z]

theorem val_mid_aux (f : Lines L X D)
    (r s : ∀ j, D j → L.Kˣ)
    (hn : ∀ j i, sp L.av (r j i) + sp L.av (s j i) = 0) :
    S.val f ≤ max (S.val (f.act (fun j => dia (r j)))) (S.val (f.act (fun j => dia (s j)))) := by
  let d (t : ∀ j, D j → L.Kˣ) (p : (S.fam f).idx) := ∏ j, (t j (p.2 j) : L.K)
  have pure (t) : (S.fam f).lay.Pure (d t) :=
    Layout.pure_prod fun j _ => Layout.At.pure (s := S.h j) fun p q h =>
      congrArg (fun k => (t j k : L.K)) (h.2 j rfl)
  have ne (t) (p) : d t p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => Units.ne_zero _)
  have e (t) : (S.fam (f.act (fun j => dia (t j)))).total = (S.fam f).total * d t := by
    let := Fintype.ofFinite X
    funext p
    rw [Pi.mul_apply, total_apply, total_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [d, Lines.act_dia, Finset.prod_mul_distrib]
    ac_rfl
  unfold val
  rw [e, e]
  apply val_half _ _ _ _ (pure r) (pure s) (ne r) (ne s)
  intro p
  unfold d
  rw [map_prod, map_prod, log_prod, log_prod, ← Finset.sum_add_distrib]
  · exact Finset.sum_eq_zero fun j _ => hn j _
  all_goals exact fun _ _ => L.av.eq_zero.not.mpr (Units.ne_zero _)

theorem val_mid (f : Lines L X D)
    (r m : ∀ j, D j → L.Kˣ)
    (hm : ∀ j i, sp L.av (m j i) = sp L.av (r j i) / 2) :
    S.val (f.act (fun j => dia (m j))) ≤
      max (S.val f) (S.val (f.act (fun j => dia (r j)))) := by
  have h := S.val_mid_aux (f.act (fun j => dia (m j))) m⁻¹ (r*m⁻¹) (by
    intro j i
    simp only [Pi.inv_apply, Pi.mul_apply, sp_inv, sp_mul, hm]
    ring)
  rw [← Lines.act_mul, ← Lines.act_mul] at h
  rw [show (fun j => dia (m⁻¹ j)) * (fun j => dia (m j)) = 1 by
        funext; simp,
      show (fun j => dia ((r*m⁻¹) j)) * (fun j => dia (m j)) = fun j => dia (r j) by
        funext; simp,
      Lines.act_one] at h
  exact h

variable {W : Type} (f : W → Lines L X D)

private theorem compare (A B : ∀ j, GL (D j) L.K) : ∃ t : ℝ, ∀ w,
    S.val ((f w).act A) ≤ S.val ((f w).act B) + ↑t := by
  have size (j) : ∃ t : ℝ, Size L.av ((A * B⁻¹) j) (exp t) := by
    obtain ⟨t,ht⟩ := (Set.finite_range (fun p : D j × D j =>
      L.av ((A * B⁻¹) j p.1 p.2))).bddAbove
    exact ⟨t, fun k i => (ht ⟨(k,i),rfl⟩).trans (add_one_le_exp t |>.trans' (by linarith))⟩
  choose b hb using size
  refine ⟨∑ j, b j, fun w => ?_⟩
  rw [← inv_mul_cancel_right A B, Lines.act_mul]
  exact S.val_act_le _ _ b hb

private theorem sup_real {w₀ : W} {A : ∀ j, GL (D j) L.K} {m : ℝ}
    (hn : S.val (f w₀) ≠ ⊥) (hm : ∀ w, S.val ((f w).act A) ≤ ↑m)
    (B : ∀ j, GL (D j) L.K) :
    ∃ t : ℝ, (∀ w, S.val ((f w).act B) ≤ ↑t) ∧
      ∀ x : ℝ, (∀ w, S.val ((f w).act B) ≤ ↑x) → t ≤ x := by
  have : Nonempty W := ⟨w₀⟩
  have hb : BddAbove (Set.range (fun w => S.val ((f w).act B))) := by
    obtain ⟨t, ht⟩ := S.compare f B A
    exact ⟨↑m + ↑t, Set.forall_mem_range.mpr (fun w =>
      (ht w).trans (add_le_add (hm w) le_rfl))⟩
  have h := isLUB_ciSup hb
  have hn' : (⨆ w, S.val ((f w).act B)) ≠ ⊥ := by
    obtain ⟨t,ht⟩ := S.compare f 1 B
    intro he
    have h0 := (ht w₀).trans (add_le_add (h.1 (Set.mem_range_self w₀)) le_rfl)
    exact hn (by simpa [he] using h0)
  obtain ⟨t,e⟩ := WithBot.ne_bot_iff_exists.mp hn'
  rw [← e] at h
  exact ⟨t, fun w => h.1 ⟨w,rfl⟩, fun x hx =>
    WithBot.coe_le_coe.mp (h.2 (Set.forall_mem_range.mpr hx))⟩

/--
Determinant price inequality with exact equivariance of a *set*
of tensors, using the envelope matrix price.
-/
theorem det [∀ j, Nonempty (D j)]
    {Γ : Type} (U : Γ → ∀ j, GL (D j) L.K)
    (hu : ∀ g j, Iso L.av (U g j))
    (hsymm : ∀ w g, ∃ w' : W, ∃ e : Equiv.Perm X,
      (S.c.comap e).Sim L.int S.c ∧ ∀ j x, (f w).act (U g) j x = f w' j (e x))
    (loss : J → ℝ) (hs : ∀ j, SpanTest L.av (fun g => U g j) (loss j))
    (A : ∀ j, GL (D j) L.K) (w₀ : W)
    {r t : ℝ}
    (lo : ↑r ≤ S.val (f w₀))
    (hi : ∀ w, S.val ((f w).act A) ≤ ↑t) :
    r + ∑ j, (lcd L.av (A j) / Fintype.card (D j) - loss j) ≤ t := by
  choose P leP Ple using S.sup_real f ((WithBot.bot_lt_coe r).trans_le lo).ne' hi
  have hP : MatrixPrice L.av P := by
    constructor
    · intro A B b hb
      refine Ple _ _ (fun w => ?_)
      rw [Lines.act_mul, WithBot.coe_add]
      exact (S.val_act_le _ A b hb).trans (add_le_add (leP B w) le_rfl)
    · intro B r m hm
      refine Ple _ _ (fun w => ?_)
      change S.val ((f w).act ((fun j => dia (m j)) * B)) ≤ _
      rw [Lines.act_mul, WithBot.coe_max]
      refine (S.val_mid _ r m hm).trans (max_le_max (leP B w) ?_)
      rw [← Lines.act_mul]
      exact leP _ w
  have rP : r ≤ P 1 :=
    WithBot.coe_le_coe.mp (lo.trans (by simpa using leP 1 w₀))
  have symm B g : P (B * U g) ≤ P B := by
    refine Ple _ _ (fun w => ?_)
    obtain ⟨w', e, he, hf⟩ := hsymm w g
    rw [Lines.act_mul]
    refine le_trans (S.val_le_reindex e he ?_) (leP B w')
    intro j x
    exact congrArg ((B j).val.mulVec ·) (hf j x)
  have ho := sp_surjective L.av L.onto
  exact (add_le_add rP le_rfl).trans ((det_bound L.ultra ho hP U hu symm loss hs A).trans
    (Ple A t hi))

end Stage
end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Block
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree

open Cone Body Real

variable {L : PriceModel} {X I J : Type} {n : ℕ}

namespace Scene
variable [Finite X] (C : Scene L X I J)

theorem sep_base : C.base.Sep := (sep_tap _).add_left _

theorem stage_gen (n : ℕ) : (copies C.base n).Gen (C.stage n).c :=
  gen_sum fun _ => C.base.out_gen.comap _

theorem copies_sep (n : ℕ) : (copies C.base n).Sep :=
  sep_pi fun _ => C.sep_base

omit [Finite X] in
theorem input_int {s : I → J → ℝ} (hs : 0 ≤ s) (j i x) : L.av (C.input s j i x) ≤ 1 :=
  L.int.mul_mem (L.scl_mem_int.mpr (hs i j)) (C.int i x)

section
variable [Fintype J]

theorem ord_copies [Costs] [Nonempty X] (n : ℕ) (M : J → Leg L X) :
    (copies C.base n + ∑ j, (copiesLeg (M j) n).atSite (C.h j)).ord =
      n * (C.body M).ord := by
  have h : (C.body M).Sep := C.sep_base.add_right _
  have e := Costs.ord_pi (fun _ : Fin n => h)
  simp only [copiesLeg, Leg.place_sum]
  rw [Finset.sum_comm]
  simpa [body, copies, Finset.sum_add_distrib] using e

end

end Scene

section
variable [Fintype I]

theorem block_eq (s : I → J → ℝ) (d : J → I → ℕ) (w : Data L X I n)
    (j : J) (x : Fin n → X) :
    block s d w j x = blockMon (d j) (fun i => L.scl (s i j) • w x i) :=
  by
    funext m
    unfold block entry blockMon
    rw [Finset.prod_comm]
    rfl

end

namespace Scene

variable [Finite X] [Fintype I] (C : Scene L X I J)
variable {s : I → J → ℝ}

private theorem gen_raw {D : Type} (n : ℕ) (j : J) (e : D → ℕ)
    (h : ∀ i, (Leg.power L (C.input s j i)).Gen (fun k => C.input s j i ^ e k)) :
    (copiesLeg (C.raw s j) n).Gen
      (fun k : Fin n → I → D => entry s j (C.data n) (fun r i => e (k r i))) := by
  have g := Leg.gen_sum fun r : Fin n =>
    (Leg.gen_sum h).comap (fun x : Fin n → X => x r)
  refine (congrArg ((copiesLeg (C.raw s j) n).Gen) ?_).mp g
  funext k x
  simp [entry, data, input, Finset.prod_apply]

variable [Fintype J] [Nonempty X]

theorem block_le [Costs] (hs : 0 ≤ s) (d : J → I → ℕ) (n : ℕ) :
    (C.stage n).val (block s d (C.data n)) ≤ ↑(n * (C.body (C.raw s)).ord) := by
  rw [← C.ord_copies]
  apply (C.stage n).val_le_ord _ (C.stage_gen n) (C.copies_sep n)
  intro j m
  exact (C.gen_raw n j id (fun i => Leg.gen_power (C.input_int hs j i))).mem (parts m)

open Filter OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

private theorem choose_n (w : ℝ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ w * log (Nat.card (J → I → Fin (n*m+1))) ≤ n * ε := by
  classical
  have h := (Gauss.tendsto_log_linear m (by positivity)).const_mul
    (w * Fintype.card J * Fintype.card I)
  rw [mul_zero] at h
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and (h.eventually
    (ge_mem_nhds hε))).exists
  refine ⟨n, hn, ?_⟩
  rw [← div_le_iff₀' (by positivity)]
  simp [Nat.card_eq_fintype_card, log_pow, ← mul_assoc]
  simpa only [← mul_div_assoc] using h

theorem good [Costs] (hs : 0 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ d, C.Good s ε n d := by
  classical
  let T : Finset Plane := insert 0
    (C.base.out.lay.finite_supp.toFinset ∪ Finset.univ.image C.h)
  obtain ⟨n, hn, ht⟩ := choose_n (I := I) (J := J) (Flat.width T) (Nat.card X) hε
  let S := C.stage n
  have hc : S.c.lay.supp ⊆ T := by
    refine (Layout.supp_pi ..).trans (Set.iUnion_subset fun _ => ?_)
    change C.base.out.lay.supp ⊆ T
    intro x hx
    simp [T,hx]
  have hh (j) : S.h j ∈ T := by change C.h j ∈ T; simp [T]
  let D := Fin n → I → Fin (Nat.card X)
  let f : Lines L (Fin n → X) (fun _ : J => D) := fun j x k =>
    entry s j (C.data n) (fun r i => (k r i).val) x
  let label (_ : J) (k : D) (i : I) : Fin (n * Nat.card X + 1) :=
    ⟨∑ r, (k r i).val, Nat.lt_succ_of_le (by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun r _ => (k r i).isLt.le))⟩
  obtain ⟨a,ha⟩ := S.proj (Finset.insert_nonempty ..) hc hh label f
  let d j i := (a j i).val
  have hv : S.val f = ↑(n * (C.body (C.raw s)).ord) := by
    rw [← C.ord_copies]
    apply S.val_eq_ord _ (C.stage_gen n) (C.copies_sep n)
    exact fun j => C.gen_raw n j Fin.val (fun i => Leg.gen_power_card (C.input_int hs j i))
  refine ⟨n,hn,d,?_⟩
  unfold Good
  rw [← WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a := (n:ℝ) * ε)),
    ← WithBot.coe_add, mul_sub, sub_add_cancel, ← hv]
  refine ha.trans (add_le_add (S.val_mono ?_) (WithBot.coe_le_coe.mpr ht))
  intro j k
  by_cases hk : label j k = a j
  · simp only [hk, ↓reduceIte]
    let m : Keys n (d j) :=
      fun i => ⟨fun r => (k r i).val, congrArg Fin.val (congrFun hk i)⟩
    exact Submodule.subset_span ⟨m,rfl⟩
  · simp only [hk, ↓reduceIte]
    exact Submodule.zero_mem _

variable {C}

/-- The block degrees per copy give approximate negative subgradients in score. -/
theorem Good.perturb [Costs] [NeZero n] {d : J → I → ℕ} {ε : ℝ} {t : I → J → ℝ}
    (h : C.Good s ε n d) (ht : 0 ≤ t) :
    (C.body (C.raw s)).ord - ε +
      ∑ j, ∑ i, ((d j i:ℝ)/n) * (s i j - t i j) ≤ (C.body (C.raw t)).ord := by
  let c j i := L.scl (t i j) / L.scl (s i j)
  let a j := ∏ i, c j i ^ d j i
  have nc j i : c j i ≠ 0 := by simp [c]
  have na j : a j ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (nc j i))
  have be j x m : block t d (C.data n) j x m = a j * block s d (C.data n) j x m := by
    rw [block_eq, block_eq]
    unfold a blockMon
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have e : c j i ^ d j i = ∏ r, c j i ^ (m i).val r := by
      rw [Finset.prod_pow_eq_pow_sum, (m i).property]
    rw [e, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun r _ => by
      simp [← mul_pow, c, ← mul_assoc])
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have logeq j :
      (n:ℝ) * ∑ i, ((d j i:ℝ)/n) * (s i j - t i j) = log (L.av (a j)) := by
    unfold a
    rw [map_prod, log_prod, Finset.mul_sum]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold c
      rw [map_pow, map_div₀, L.av_scl, L.av_scl, ← exp_sub, log_pow,
        log_exp, ← mul_assoc, mul_div_cancel₀ _ pn.ne', neg_sub_neg]
    · exact fun i _ => L.av.eq_zero.not.mpr (pow_ne_zero _ (nc j i))
  rw [← mul_le_mul_iff_right₀ pn, mul_add, Finset.mul_sum]
  simp_rw [logeq]
  rw [← WithBot.coe_le_coe, WithBot.coe_add]
  apply le_trans _ (C.block_le ht d n)
  rw [(C.stage n).val_scale _ _ a na be]
  exact add_le_add h le_rfl

end Scene
end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Radial
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile
open MeasureTheory Set Filter
open scoped Topology ENNReal

variable {a b t : ℝ} {f g : ℝ → ℝ} {s : Set ℝ}

lemma Radial.hinge (a b : ℝ) (ht : 0 < t) :
    Radial a (fun r => max a (b - t / r)) := by
  refine ⟨by fun_prop, fun _ _ => le_max_left .., ⟨max a b, ?_⟩, ?_⟩
  · exact fun _ hr => max_le_max_left _ (sub_le_self _ (div_nonneg ht.le hr.le))
  · have h : Tendsto (fun r => t / r) (𝓝[>] (0 : ℝ)) atTop := by
      simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop ht
    filter_upwards [h.eventually (eventually_ge_atTop (b - a))] with r hr
    exact max_eq_left (sub_le_comm.mpr hr)

lemma Radial.logIntegrable_sub (hf : Radial a f) (hg : Radial a g)
    (K : ℝ) (hk : ∀ r, 0 < r → |f r - g r| ≤ K / r) :
    Integrable (fun r => f r - g r) logHaar := by
  obtain ⟨l, hl, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hf.near.and hg.near)
  have hi : Integrable ((Ici l).indicator (fun r => K / r)) logHaar := by
    rw [integrable_indicator_iff measurableSet_Ici]
    simpa only [IntegrableOn, div_eq_mul_inv] using (logHaar_integrableOn_Ici_inv hl).const_mul K
  apply hi.mono' (hf.measurable.sub hg.measurable).aestronglyMeasurable
  filter_upwards [logHaar_ae_pos] with r hr
  rw [Pi.sub_apply, Real.norm_eq_abs]
  rcases lt_or_ge r l with hlo|hhi
  · obtain ⟨hf', hg'⟩ := h ⟨hr, hlo⟩
    rw [indicator_of_notMem (show r ∉ Ici l from hlo.not_ge), hf', hg', sub_self, abs_zero]
  · rw [indicator_of_mem (mem_Ici.mpr hhi)]
    exact hk r hr

end OAI.NumberTheory.Beal.Profile
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Segre_Roof
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Segre

open Profile Filter MeasureTheory Set
open scoped Topology

variable {J : Type*} [Fintype J] [Nonempty J]
variable (h s : J → ℝ)

lemma hinge_le_roof (j : J) (r : ℝ) : max 0 (h j - s j / r) ≤ roof h s r :=
  Finset.le_sup' (fun j => max 0 (h j - s j / r)) (Finset.mem_univ j)

lemma line_le_roof (j : J) (r : ℝ) : h j - s j / r ≤ roof h s r :=
  (le_max_right ..).trans (hinge_le_roof h s j r)

lemma roof_nonneg (r : ℝ) : 0 ≤ roof h s r :=
  (le_max_left ..).trans (hinge_le_roof h s (Classical.ofNonempty) r)

lemma roof_choice (r : ℝ) : roof h s r = 0 ∨ ∃ j, roof h s r = h j - s j / r := by
  unfold roof
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => max 0 (h j - s j / r))
  rw [hj]
  rcases max_choice (0:ℝ) (h j - s j / r) with ht | ht
  · exact .inl ht
  · exact .inr ⟨j,ht⟩

lemma roof_le {r c : ℝ} (hc : 0 ≤ c) (he : ∀ j, h j - s j / r ≤ c) : roof h s r ≤ c :=
  Finset.sup'_le _ _ fun j _ => max_le hc (he j)

lemma roof_as_sup : roof h s =
    Finset.univ.sup' Finset.univ_nonempty (fun j r => max 0 (h j - s j / r)) :=
  funext fun _ => by rw [Finset.sup'_apply]; rfl

lemma radial_roof (hs : ∀ j, 0 < s j) : Radial 0 (roof h s) := by
  rw [roof_as_sup]
  exact Finset.sup'_induction _ _ (fun _ hx _ hy => hx.sup hy) (fun j _ => .hinge _ _ (hs j))

lemma measurable_roof : Measurable (roof h s) := by
  rw [roof_as_sup]
  exact Finset.sup'_induction _ _ (fun _ hx _ hy => hx.max hy)
    (fun _ _ => measurable_const.max (measurable_const.sub (measurable_const.div measurable_id')))

lemma measurable_load (j : J) : Measurable (load h s j) :=
  Measurable.ite (measurableSet_eq_fun (measurable_roof ..) (by fun_prop)) measurable_inv measurable_const

section exposure
variable [DecidableEq J]

private lemma roof_single (j : J) (t r : ℝ) :
    roof h (s + Pi.single j t) r =
      max (rest h s j r) (h j - (s j + t)/r) := by
  unfold rest
  apply le_antisymm
  · apply roof_le _ _ (le_max_of_le_left (roof_nonneg ..))
    intro i
    rcases eq_or_ne i j with rfl | hij
    · simp
    · apply le_max_of_le_left
      refine le_trans ?_ (line_le_roof _ _ i _)
      simp [hij]
  · apply max_le
    · apply roof_le _ _ (roof_nonneg ..)
      intro i
      rcases eq_or_ne i j with rfl | hij
      · simp [roof_nonneg]
      · refine le_trans ?_ (line_le_roof _ _ i _)
        simp [hij]
    · refine le_trans ?_ (line_le_roof _ _ j _)
      simp

lemma roof_lip (j : J) (t u : ℝ) {r : ℝ} (hr : 0 < r) :
    |roof h (s + Pi.single j t) r - roof h (s + Pi.single j u) r| ≤ |t-u|/r := by
  rw [roof_single, roof_single]
  rw [max_comm, max_comm _ (h j - (s j + u) / r)]
  refine (abs_max_sub_max_le_abs ..).trans ?_
  rw [abs_sub_comm, sub_sub_sub_cancel_left, ← sub_div, add_sub_add_left_eq_sub,
    abs_div, abs_of_pos hr]

private lemma ae_no_tie_aux (a b c d : ℝ) (h : a ≠ c) :
    ∀ᵐ r ∂logHaar, a - b/r ≠ c - d/r := by
  have hn : ∀ᵐ r ∂logHaar, r ≠ (b-d)/(a-c) := by
    rw [ae_iff]; simp
  filter_upwards [hn, logHaar_ae_pos] with r hr hr'
  intro he
  field_simp at he
  exact hr ((eq_div_iff (sub_ne_zero.mpr h)).mpr (by linear_combination he))

private lemma ae_no_tie (hh : Function.Injective h) (j : J) (hp : 0 < h j) :
    ∀ᵐ r ∂logHaar, h j - s j / r ≠ rest h s j r := by
  have H : ∀ᵐ r ∂logHaar, ∀ i,
      h j - s j / r ≠ Function.update h j 0 i - Function.update s j 0 i / r := by
    apply ae_all_iff.mpr
    intro i
    apply ae_no_tie_aux
    rcases eq_or_ne i j with rfl | hij
    · simpa using hp.ne'
    · simpa [hij] using hh.ne hij.symm
  filter_upwards [H] with r hr
  unfold rest
  rcases roof_choice (Function.update h j 0) (Function.update s j 0) r with he | ⟨i,he⟩
  · rw [he]
    simpa using hr j
  · rw [he]
    exact hr i

private lemma deriv_roof (hh : Function.Injective h) (j : J) (hp : 0 < h j) :
    ∀ᵐ r ∂logHaar,
      HasDerivAt (fun t => roof h (s + Pi.single j t) r) (-load h s j r) 0 := by
  filter_upwards [ae_no_tie h s hh j hp] with r hr
  let f (t : ℝ) := h j - (s j + t)/r
  have hf : HasDerivAt f (-r⁻¹) 0 := by
    simpa using ((((hasDerivAt_id' 0).const_add (s j)).div_const r).const_sub (h j))
  have hf0 : f 0 = h j - s j / r := by simp [f]
  have he : roof h s r = max (rest h s j r) (f 0) := by
    simpa only [Pi.single_zero, add_zero, f] using roof_single h s j 0 r
  rw [load, he, ← hf0]
  rw [← hf0] at hr
  rcases hr.lt_or_gt with hr | hr
  · rw [max_eq_left hr.le, ite_eq_right hr.ne', neg_zero]
    refine (hasDerivAt_const 0 (rest h s j r)).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuousAt.eventually_lt continuousAt_const hr] with t ht
    exact (roof_single ..).trans (max_eq_left ht.le)
  · rw [max_eq_right hr.le, ite_eq_left rfl]
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hf.continuousAt hr] with t ht
    exact (roof_single ..).trans (max_eq_right ht.le)

/-- Exposure derivative, integrated against logarithmic measure. -/
lemma exposure (hh : Function.Injective h) (j : J) (hp : 0 < h j) (hs : 0 < s j) :
    Integrable (load h s j) logHaar ∧
    HasDerivAt (fun t => ∫ r, roof h (s + Pi.single j t) r - roof h s r ∂logHaar)
      (-∫ r, load h s j r ∂logHaar) 0 := by
  let l := (s j / 2) / h j
  have hl : 0 < l := div_pos (half_pos hs) hp
  rw [← integrable_neg_iff, ← integral_neg]
  refine hasDerivAt_integral_of_dominated_loc_of_lip
    (bound := (Ici l).indicator (fun r => r⁻¹))
    (s := Ici (-(s j/2))) (Ici_mem_nhds (neg_lt_zero.mpr (half_pos hs)))
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ =>
      ((measurable_roof ..).sub (measurable_roof ..)).aestronglyMeasurable
  · simp
  · exact (measurable_load ..).neg.aestronglyMeasurable
  · filter_upwards [logHaar_ae_pos] with r hr
    refine .of_dist_le_mul fun t ht u hu => ?_
    rw [dist_sub_right, Real.coe_nnabs]
    rcases lt_or_ge r l with hr' | hr'
    · have he (v) (hv : -(s j/2) ≤ v) : roof h (s + Pi.single j v) r = rest h s j r := by
        rw [roof_single]
        apply max_eq_left
        have hh' : h j ≤ (s j + v) / r := by
          refine (le_div_iff₀ hr).mpr ?_
          linarith only [(lt_div_iff₀ hp).mp hr',hv]
        exact (sub_nonpos.mpr hh').trans (roof_nonneg ..)
      rw [he _ ht, he _ hu, dist_self]
      exact mul_nonneg (abs_nonneg _) dist_nonneg
    · rw [indicator_of_mem (mem_Ici.mpr hr')]
      rw [abs_of_pos (inv_pos.mpr hr), Real.dist_eq, Real.dist_eq, mul_comm, ← div_eq_mul_inv]
      exact roof_lip _ _ _ _ _ hr
  · exact (integrable_indicator_iff measurableSet_Ici).mpr (logHaar_integrableOn_Ici_inv hl)
  · filter_upwards [deriv_roof h s hh j hp] with r hr
    exact hr.sub_const _

end exposure

end OAI.NumberTheory.Beal.Segre
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Exposed
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Witt.W.card_shape _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Degree.Lines.act_one _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.Profile.Shape.card_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open Filter Topology Profile MeasureTheory Cone _root_.OAI.NumberTheory.Beal.Segre ProbeCalculus

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
    {Ω : Type} (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)
    (S : Sector) (d h : ℝ) [Costs]

omit [Costs] in
private theorem query_leg (L : LocalModel B p) (s : ℝ) (i : LocalModel.ι B) :
    L.queryLeg .id s i =
      Leg.power L.lab ((L.lab.scl s) • L.lift i) := by
  unfold LocalModel.queryLeg LocalModel.powerLeg
  simp
  rfl

private theorem single_len (hb : Tendsto b u atTop) (s : Unit → ℝ) (hs : 0 < s ()) :
    oneCost u L b S (up d) (fun _ => up h) s =
      Asymptotic.pack u _ (fun ω => ((L ω).ask S (up d) (up h) (s () / b ω)).len) := by
  let f ω i := ((L ω).queryBody .id (up d) (up h) (s () / b ω) i).cost (Env.atom S _)
  refine Eq.trans (Eq.trans ?_ (Asymptotic.pack_mk u (LocalModel.U B) f).symm) ?_
  · simp [oneCost, f, LocalModel.queryBody, query_leg]
    rfl
  · apply Asymptotic.pack_congr
    filter_upwards [hb.eventually (eventually_ge_atTop 0)] with ω hω
    rw [LocalModel.ask, LocalModel.query_def, Probe.len_ofBody _ (LocalModel.BoseImpl.valid_query (div_nonneg hs.le hω))]

omit [Costs] in
private theorem roof_eq (s : Unit → ℝ) (r : ℝ) :
    roof (fun _ => h) s r = max (h - s () / r) 0 := by
  simp [roof, max_comm]

omit [Costs] in
private theorem load_eq (s : Unit → ℝ) (hh : 0 < h) (hs : 0 < s ()) :
    ∫ r, Segre.load (fun _ => h) s () r ∂logHaar = h / s () := by
  rw [show h / s () = (s () / h)⁻¹ from (inv_div ..).symm,
    ← logHaar_integral_Ioi_inv (div_pos hs hh), ← Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
    ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards [logHaar_ae_pos] with r hr
  simp only [Segre.load, roof_eq, max_eq_left_iff, sub_nonneg, div_le_iff₀ hr,
    ← div_le_iff₀' hh, Set.indicator, Set.mem_Ici]

/-- Single positive score on a vertical line. -/
theorem exposed [Bose] (hb : Tendsto b u atTop) (s : Unit → ℝ)
    (hd : d < h) (hs : 0 < s ()) :
    Exposed u L b S (up d) (fun _ => up h) s (fun _ => (h-d)*S.mass/s ()) := by
  rintro ⟨⟩
  have hh := sub_pos.mpr hd
  let H : Unit → ℝ := fun _ => h-d
  have der := (Segre.exposure H s (fun _ _ _ => rfl) () hh hs).2.const_mul S.mass
  rw [load_eq (h-d) s hh hs, mul_neg, ← mul_div_assoc, mul_comm S.mass] at der
  refine ⟨_, der, ?_⟩
  filter_upwards [lt_mem_nhds (neg_lt_zero.mpr hs)] with t ht
  let t' : Unit → ℝ := s + Pi.single () t
  have hp : 0 < t' () := by simpa [t'] using neg_lt_iff_pos_add'.mp ht
  have hi := (radial_roof H t' (fun | () => hp)).logIntegrable_sub
    (radial_roof H s (fun | () => hs)) |t| fun _ hr => by
      simpa [t'] using roof_lip H s () t 0 hr
  refine (congrArg₂ (· - ·) (single_len _ _ _ _ _ _ hb t' hp) (single_len _ _ _ _ _ _ hb s hs)).trans ?_
  refine (map_sub ..).symm.trans ?_
  have he := Asymptotic.mk_eq_const.mpr (Bose.tends_μ L S hb hi)
  apply Eq.trans _ (Asymptotic.outer_const _ (LocalModel.U B) _)
  rw [← he, ← Asymptotic.pack_const]
  apply Asymptotic.pack_congr
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with ω hω
  have cap := (L ω).bose
  simp only [H, roof_eq, Pi.sub_apply]
  rw [integral_sub (cap.integrable_hinge _ _ _ hp) (cap.integrable_hinge _ _ _ hs),
    map_sub, ← cap.cap_ask _ (up d) _ hω hp, ← cap.cap_ask _ (up d) _ hω hs,
    Probe.cap, Probe.cap, sub_sub_sub_cancel_right, up_sub, add_sub_cancel]

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Gain
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree
open Cone Body Real

variable {L : PriceModel} {X I J : Type} {n : ℕ}

namespace Load

variable [Fintype I] {M : Leg L X} {z : I → X → L.K} {pen : (I → ℕ) → ℝ}

theorem comap (h : Load M z pen) {Y : Type} (p : Y → X) :
    Load (M.comap p) (fun i => z i ∘ p) pen := by
  intro k
  refine Leg.mem_comap.mpr ⟨_,h k,?_⟩
  ext
  simp [Finset.prod_apply]

theorem translate (h : Load M z pen) (hm : Monotone pen) {E : Leg L X}
    (hc : E.Closed) {y : I → X → L.K} (hy : ∀ i, y i - z i ∈ E.space) :
    Load (M+E) y pen := by
  classical
  intro k
  let b i (m : Fin (k i + 1)) := (y i - z i) ^ (k i - m.val) * (k i).choose m.val
  have e i : y i ^ k i = ∑ m : Fin (k i + 1), z i ^ m.val * b i m := by
    simpa only [add_sub_cancel, mul_assoc, ← Fin.sum_univ_eq_sum_range] using
      add_pow (z i) (y i - z i) (k i)
  simp_rw [e]
  rw [Fintype.prod_sum, Finset.smul_sum]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [Finset.prod_mul_distrib, ← smul_mul_assoc]
  refine Submodule.mul_mem_mul
    (L.shrink_scl (hm (show (fun i => (m i).val) ≤ k from
      fun i => Nat.lt_succ_iff.mp (m i).isLt)) (h _)) ?_
  exact hc.subring.prod_mem (fun i _ => hc.mul_mem (hc.pow_mem (hy i) _) (natCast_mem hc.subring _))

end Load

theorem load_net [Fintype I] (M : Leg L X) (z : I → X → L.K)
    (s : I → J → ℝ) (g : J → (I → ℕ) → ℝ) (j : J) :
    Load M z (net s g j) ↔
    ∀ k, L.scl (-g j k) • ∏ i, (L.scl (s i j) • z i) ^ k i ∈ M.space := by
  refine forall_congr' fun k => ?_
  simp only [smul_pow]
  rw [Finset.prod_smul, smul_smul]
  have h : L.av (L.scl (net s g j k)) =
      L.av (L.scl (-g j k) * ∏ i, L.scl (s i j) ^ k i) := by
    simp [net, sub_eq_add_neg, neg_add_rev, ← Finset.sum_neg_distrib, exp_add, exp_sum,
      ← exp_nat_mul]
  exact ⟨L.shrink h.ge, L.shrink h.le⟩

theorem tap_pi (L : PriceModel) {Y : I → Type} [Fintype I] [∀ i, Finite (Y i)] (d : Plane) :
    ∑ i, tap L d (fun x : ∀ i, Y i => x i) = tap L d id := by
  unfold tap
  rw [← view_join]
  exact congrArg _ (OAI.NumberTheory.ExtendedRiemannHypothesis.View.ext (fun _ _ _ =>
    ⟨fun h ha => funext fun i => h i ha, fun h i ha => congrFun (h ha) i⟩))

namespace Scene

variable (C : Scene L X I J)

variable [Finite X]

theorem copies_base (n : ℕ) :
    copies C.base n = copies C.c n + tap L C.d id := by
  simp [copies, base, Finset.sum_add_distrib, tap_pi]

variable [Fintype I]

variable {C} {s : I → J → ℝ} {g : J → (I → ℕ) → ℝ} {q : ℝ} {w : Data L X I n}

theorem Near.mem_plus (hw : C.Near q w) (hq : 0 < q) (j : J) (M : Leg L X)
    (h : Load M C.z (net s g j)) (hm : Monotone (net s g j))
    (k : Fin n → I → ℕ) :
    (fun x => (factor L g j k : L.K) * entry s j w k x) ∈ (C.plus M w).space := by
  let obs (r : Fin n) (i : I) : (Fin n → X) → L.K := fun x => w x i r
  have e : (fun x => (factor L g j k : L.K) * entry s j w k x) =
      ∏ r, L.scl (-g j (k r)) • ∏ i, (L.scl (s i j) • obs r i) ^ k r i := by
    ext
    simp [factor, entry, obs, Finset.prod_apply, Finset.prod_mul_distrib]
  rw [e, plus, copiesLeg, ← Finset.sum_add_distrib]
  refine Leg.prod_mem_sum _ (fun r _ => (load_net _ _ _ _ _).mp ?_ (k r))
  apply (h.comap _).translate hm (Leg.Closed.sum (fun _ _ => Leg.closed_power ..))
  intro i
  have hl : Leg.power L (C.err w r i) ≤ ∑ i, Leg.power L (C.err w r i) :=
    Finset.single_le_sum (fun i _ => Leg.nonneg (Leg.power L (C.err w r i))) (Finset.mem_univ i)
  exact hl (Leg.mem_power fun x => (hw x i r).trans (by simpa using hq.le))

open Matrix

variable [Fintype J]

variable [Costs] [Nonempty X]

theorem Near.plus_bound (hw : C.Near q w) (hq : 0 < q) (M : J → Leg L X) :
    (copies C.base n + ∑ j, (C.plus (M j) w).atSite (C.h j)).ord ≤
      n * ((C.body M).ord + budget I C.d C.h q) := by
  let T := tap L C.d (id : (Fin n → X) → _)
  have he : (T + ∑ j, ∑ r, ∑ i, (Leg.power L (C.err w r i)).atSite (C.h j)).FrameLE
      T (∑ j, ∑ _ : Fin n, ∑ _ : I, boseCost (dist C.d (C.h j)) q) := by
    refine frameLE_pay_sum _ _ fun j _ => frameLE_pay_sum _ _ fun r _ =>
      frameLE_pay_sum _ _ fun i _ =>
      wire_power (fun _ _ e => congrArg _ e) hq (fun x => hw x i r) _ _
  let B := copies C.base n + ∑ j, (copiesLeg (M j) n).atSite (C.h j)
  have hT : B + T = B := by
    unfold B T
    rw [C.copies_base, add_right_comm, add_assoc (copies C.c n), tap_add_self]
  have h := he id B ((C.copies_sep n).add_right _)
  rw [comap_id, comap_id, ← add_assoc, hT] at h
  simp only [plus, Leg.atSite_add, Leg.place_sum, Finset.sum_add_distrib]
  rw [← add_assoc, mul_add, ← C.ord_copies]
  simpa [B, budget, Finset.mul_sum] using h

variable [DecidableEq I]

theorem Near.val_bound (hw : C.Near q w) (hq : 0 < q) (M : J → Leg L X)
    (h : ∀ j, Load (M j) C.z (net s g j))
    (hm : ∀ j, Monotone (net s g j))
    (d : J → I → ℕ) :
    (C.stage n).val ((block s d w).act (mat L g n d)) ≤
      ↑(n * ((C.body M).ord + budget I C.d C.h q)) := by
  apply le_trans _ (WithBot.coe_le_coe.mpr (hw.plus_bound hq M))
  apply (C.stage n).val_le_ord _ (C.stage_gen n) (C.copies_sep n)
  intro j m
  unfold mat
  simp only [Lines.act_dia]
  exact hw.mem_plus hq j _ (h j) (hm j) (parts m)

end Scene
end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Interpolation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open Real Finset
open scoped Classical

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {S : Subring K}

private theorem Spread.union {q : ℝ} {s t : Finset K}
    (hs : Spread v q s) (ht : Spread v q t) (h : Disjoint s t)
    (hd : ∀ x ∈ s, ∀ y ∈ t, v (x-y) = 1) : Spread v q (s ∪ t) := by
  intro x hx
  rw [erase_union_distrib, prod_union (h.mono (erase_subset _ _) (erase_subset _ _))]
  rcases mem_union.mp hx with hx | hx
  · rw [prod_eq_one (s := t.erase x) fun y hy => hd x hx y (mem_of_mem_erase hy), mul_one]
    exact hs x hx
  · have e (y) (hy : y ∈ s.erase x) : v (x-y) = 1 := by
      rw [← neg_sub y, v.map_neg, hd y (mem_of_mem_erase hy) x hx]
    rw [prod_eq_one e, one_mul]
    exact ht x hx

private theorem tighten
    (hs : ∀ x ∈ S, v x ≤ 1)
    {ϖ : K} (hϖ : ϖ ∈ S) (hp : 0 < v ϖ) (hl : v ϖ < 1) {d : ℕ}
    (hn : ∃ s : Finset K, #s = d+1 ∧ (∀ x ∈ s, x ∈ S) ∧ Spread v (v ϖ ^ d) s)
    {z : K} (hz : z ∈ S) {m : ℕ} (hm : d+d ≤ m) :
    ∃ t : Finset K, #t = d+1 ∧ (∀ x ∈ t, x ∈ S) ∧ Spread v (v ϖ ^ m) t ∧
      ∀ x ∈ t, v (x-z) < 1 := by
  obtain ⟨s,hsd,hsm,hsp⟩ := hn
  let e : K ↪ K := ⟨fun x => z + ϖ*x, fun _ _ h =>
    mul_left_cancel₀ (v.pos_iff.mp hp) (add_left_cancel h)⟩
  refine ⟨s.map e, by rw [card_map, hsd], ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact S.add_mem hz (S.mul_mem hϖ (hsm x hx))
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    have ee t : v (e x - e t) = v ϖ * v (x - t) := by
      rw [← map_mul, mul_sub]; congr 1; exact add_sub_add_left_eq_sub ..
    rw [← map_erase, prod_map]
    simp_rw [ee]
    rw [prod_mul_distrib, prod_const, card_erase_of_mem hx, hsd, Nat.add_sub_cancel]
    apply (pow_le_pow_of_le_one hp.le hl.le hm).trans
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (hsp x hx) (pow_nonneg hp.le _)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    change v (z + ϖ*x - z) < 1
    rw [add_sub_cancel_left, map_mul]
    exact (mul_le_of_le_one_right hp.le (hs x (hsm x hx))).trans_lt hl

private theorem norm_one (hv : IsNonarchimedean v) {x : K} (h : v (x-1) < 1) : v x = 1 := by
  simpa using hv.add_eq_right_of_lt (x := x-1) (y := (1 : K)) (by simpa using h)

private theorem tree (hv : IsNonarchimedean v)
    (hs : ∀ x ∈ S, v x ≤ 1)
    {ϖ : K} (hϖ : ϖ ∈ S) (hp : 0 < v ϖ) (hl : v ϖ < 1) (d : ℕ) :
    ∃ s : Finset K, #s = d+1 ∧ (∀ x ∈ s, x ∈ S) ∧ Spread v (v ϖ ^ d) s := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    obtain rfl | hd := d.eq_zero_or_pos
    · exact ⟨{0}, by simp [Spread]⟩
    obtain ⟨s₁, hc₁, hm₁, hp₁, hn₁⟩ :=
      tighten hs hϖ hp hl (ih (d/2) (by omega)) S.one_mem (m := d) (by omega)
    obtain ⟨s₀, hc₀, hm₀, hp₀, hn₀⟩ :=
      tighten hs hϖ hp hl (ih ((d-1)/2) (by omega)) S.zero_mem (m := d) (by omega)
    simp only [sub_zero] at hn₀
    have hx x (h : x ∈ s₁) := norm_one hv (hn₁ x h)
    have dis : Disjoint s₁ s₀ := disjoint_left.mpr fun x h k => (hn₀ x k).ne (hx x h)
    refine ⟨s₁ ∪ s₀, ?_, ?_, hp₁.union hp₀ dis ?_⟩
    · rw [card_union_of_disjoint dis, hc₁, hc₀]; omega
    · exact fun x h => (mem_union.mp h).elim (hm₁ x) (hm₀ x)
    · intro x h y k
      rw [sub_eq_add_neg, hv.add_eq_left_of_lt, hx x h]
      rw [v.map_neg, hx x h]; exact hn₀ y k

open Polynomial in
private theorem extract1 (hv : IsNonarchimedean v) (hs : ∀ x ∈ S, v x ≤ 1)
    {a : ℝ} (ha : 0 < a) (hu : ∃ ϖ ∈ S, v ϖ = exp (-a)) (d : ℕ) :
    ∃ (s : Finset K) (w : s → K),
      (∀ x : s, (x : K) ∈ S ∧ v x = 1) ∧
      (∀ x, v (w x) ≤ exp (2*a*d)) ∧
      ∀ m ≤ d, ∑ x : s, (x : K)^m * w x = if m = d then 1 else 0 := by
  obtain ⟨ϖ,hϖ,e⟩ := hu
  have hp : 0 < v ϖ := e.symm ▸ exp_pos _
  have hl : v ϖ < 1 := by simpa [e] using ha
  obtain ⟨s,hc,hm,hsp,hn⟩ :=
    tighten hs hϖ hp hl (tree hv hs hϖ hp hl d) S.one_mem le_rfl
  refine ⟨s, fun x => (∏ y ∈ s.erase x.val, (x.val - y))⁻¹,
    fun x => ⟨hm _ x.property, norm_one hv (hn _ x.property)⟩, ?_, ?_⟩
  · intro x
    rw [map_inv₀, map_prod, ← one_div]
    apply (one_div_le_one_div_of_le (pow_pos hp _) (hsp _ x.property)).trans
    rw [e, ← exp_nat_mul, one_div, ← exp_neg]
    push_cast; exact (congrArg exp (by ring)).le
  · intro m hmd
    have deg : (X^m : K[X]).degree < #s := by
      rw [degree_X_pow, hc]; exact_mod_cast Nat.lt_succ_of_le hmd
    have := Lagrange.coeff_eq_sum Function.injective_id.injOn deg
    rw [← sum_attach] at this
    simpa only [eval_pow, eval_X, id_eq, div_eq_mul_inv, hc, Nat.add_sub_cancel, coeff_X_pow,
      eq_comm (a := d), attach_eq_univ] using this.symm

/-- The interpolation bound, for a sum of monomials homogeneous of degree d. -/
theorem interpolate (hv : IsNonarchimedean v) (hs : ∀ x ∈ S, v x ≤ 1)
    {a : ℝ} (ha : 0 < a) (hu : ∃ ϖ ∈ S, v ϖ = exp (-a))
    {ι M : Type} [Fintype ι] [Fintype M]
    (ν : M → ι → ℕ) (hi : Function.Injective ν)
    (d : ℕ) (hd : ∀ m, ∑ i, ν m i = d)
    (c : M → K) {b : ℝ}
    (hc : ∀ x : ι → K, (∀ i, x i ∈ S ∧ v (x i) = 1) →
      v (∑ m, c m * ∏ i, x i ^ ν m i) ≤ exp b)
    (m : M) :
    v (c m) ≤ exp (b + 2*a*d) := by
  choose s w hx hw he using fun i => extract1 hv hs ha hu (ν m i)
  have test (l : M) :
      ∑ x : ∀ i, s i, (∏ i, (x i : K)^ν l i) * (∏ i, w i (x i)) =
        if l = m then 1 else 0 := by
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i x => (x.val)^ν l i * w i x)]
    split
    · subst l
      exact prod_eq_one fun i _ => (he i _ le_rfl).trans (ite_eq_left rfl)
    · rename_i h
      obtain ⟨i,hil⟩ : ∃ i, ν l i < ν m i := by
        by_contra! hh
        have e := (sum_eq_sum_iff_of_le (fun i _ => hh i)).mp ((hd m).trans (hd l).symm)
        exact h (hi (funext fun i => (e i (mem_univ i)).symm))
      exact prod_eq_zero (mem_univ i) ((he i _ hil.le).trans (ite_eq_right hil.ne))
  have formula :
      ∑ x : ∀ i, s i, (∑ l, c l * ∏ i, (x i : K)^ν l i) * ∏ i, w i (x i) = c m := by
    simp_rw [sum_mul, mul_assoc]
    rw [sum_comm]
    simp [← mul_sum, test]
  rw [← formula]
  apply av_sum_le hv (exp_pos _).le
  intro x _
  rw [map_mul, exp_add]
  refine mul_le_mul (hc _ fun i => hx i _) ?_ (v.nonneg _) (exp_pos _).le
  rw [map_prod, ← hd m, Nat.cast_sum, mul_sum, exp_sum]
  exact Finset.prod_le_prod (fun _ _ => v.nonneg _) (fun i _ => hw i _)

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Multinomial
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open Real

variable {p : ℕ}

section
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

theorem av_eq_one_of_coprime (hv : IsNonarchimedean v) (hp : v p < 1)
    {m : ℕ} (h : p.Coprime m) : v m = 1 := by
  apply (hv.apply_natCast_le_one).eq_or_lt.resolve_right
  intro hm
  obtain ⟨x,y,e⟩ := h.isCoprime
  have e' : (x:K) * p + y * m = 1 := by simpa using congrArg (Int.cast (R := K)) e
  have small (a : ℤ) {b : K} (hb : v b < 1) : v ((a:K)*b) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.nonneg _) (hv.apply_intCast_le_one)).trans_lt hb
  have := (hv _ _).trans_lt (max_lt (small x hp) (small y hm))
  simp [e'] at this

theorem av_nat (hv : IsNonarchimedean v) (hp : p.Prime) (hl : v p < 1)
    {m : ℕ} (hm : m ≠ 0) : v m = v p ^ padicValNat p m := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e,k,hk,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  rw [padicValNat.mul (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm),
    padicValNat.pow, padicValNat.self hp.one_lt, padicValNat.eq_zero_of_not_dvd hk,
    mul_one, add_zero, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow,
    av_eq_one_of_coprime hv hl (hp.coprime_iff_not_dvd.mpr hk), mul_one]

end

private theorem defect_nonneg (hp : p.Prime) (m : ℕ) : 0 ≤ defect p m := by
  have : Fact p.Prime := ⟨hp⟩
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rw [defect, sub_nonneg, le_div_iff₀' (sub_pos.mpr h)]
  obtain rfl | hm := m.eq_zero_or_pos
  · simp
  · rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.one_lt.le]
    exact_mod_cast (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hm.ne').le

private theorem defect_step (hp : p.Prime) (m : ℕ) :
    defect p m ≤ defect p (m/p) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hm : (m:ℝ) + 1 ≤ (p:ℝ) + p * ((m/p:ℕ):ℝ) := by
    exact_mod_cast (show m + 1 ≤ p + p*(m/p) by
      have := Nat.mod_lt m hp.pos; have := Nat.mod_add_div m p; omega)
  rw [defect, ← padicValNat_mul_div_factorial, padicValNat_factorial_mul, Nat.cast_add, defect]
  have := sub_pos.mpr h
  field_simp
  linarith

private theorem defect_le_nat (hp : p.Prime) (m s : ℕ) :
    defect p m ≤ s + (m:ℝ)/(s+1) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  induction s generalizing m with
  | zero =>
    simpa only [Nat.cast_zero, zero_add, div_one] using
      (show defect p m ≤ m from
        (sub_le_self _ (by positivity)).trans (div_le_self (by positivity) (by linarith)))
  | succ s ih =>
    calc
      _ ≤ defect p (m/p) + 1 := defect_step hp m
      _ ≤ _ := by
        have halve : (((m/p:ℕ):ℝ))/(s+1) ≤ m/(s+1+1:ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hm : ((m/p:ℕ):ℝ)*2 ≤ m := by
            exact_mod_cast (Nat.mul_le_mul_left (m/p) hp.two_le).trans (Nat.div_mul_le_self m p)
          apply le_trans _ (mul_le_mul_of_nonneg_right hm (by positivity))
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        rw [Nat.cast_succ]
        linarith only [ih (m/p), halve]

private theorem defect_le (hp : p.Prime) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    defect p m ≤ t + (m:ℝ)/t :=
  (defect_le_nat hp m ⌊t⌋₊).trans (add_le_add (Nat.floor_le ht.le)
    (div_le_div_of_nonneg_left (by positivity) ht (Nat.lt_floor_add_one t).le))

open Finset

theorem vp_multinomial_le (hp : p.Prime) {ι : Type} (s : Finset ι) (f : ι → ℕ)
    {t : ℝ} (ht : 0 < t) :
    (padicValNat p (Nat.multinomial s f):ℝ) ≤ #s * t + (∑ i ∈ s, (f i:ℝ))/t := by
  have e := congrArg (fun n => n.factorization p) (Nat.multinomial_spec s f)
  have hne (i) (_ : i ∈ s) := Nat.factorial_ne_zero (f i)
  rw [Nat.factorization_mul (prod_ne_zero_iff.mpr hne) (Nat.multinomial_pos ..).ne',
    Finsupp.add_apply, Nat.factorization_prod_apply hne] at e
  simp only [Nat.factorization_def _ hp] at e
  have e' := congrArg (Nat.cast (R := ℝ)) e
  push_cast at e'
  calc
    _ ≤ ∑ i ∈ s, defect p (f i) := by
      simp only [defect, sum_sub_distrib, ← sum_div]
      have := defect_nonneg hp (∑ i ∈ s, f i)
      rw [defect, Nat.cast_sum] at this
      linarith only [this, e']
    _ ≤ _ := by
      simpa [sum_add_distrib, ← sum_div] using sum_le_sum (s := s) (fun i _ => defect_le hp (f i) ht)

theorem av_multinomial {K : Type} [Field K] [CharZero K] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (hp : p.Prime) (hl : v p < 1)
    {ι : Type} (s : Finset ι) (f : ι → ℕ)
    {t : ℝ} (ht : 0 < t) :
    exp ((#s * t + (∑ i ∈ s, (f i:ℝ))/t) * log (v p)) ≤ v (Nat.multinomial s f) := by
  have hvp := v.pos (Nat.cast_ne_zero.mpr hp.ne_zero)
  rw [av_nat hv hp hl (Nat.multinomial_pos ..).ne']
  have := mul_le_mul_of_nonpos_right (vp_multinomial_le hp s f ht) (log_nonpos hvp.le hl.le)
  simpa only [exp_nat_mul, exp_log hvp] using exp_le_exp.mpr this

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Span
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree

open OAI.Combinatorics
open Matrix Real

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {I : Type} {n : ℕ} {S : Subring K}

theorem Mixes.mul {G H : I → GL (Fin n) K}
    (hg : Mixes v S G) (hv : IsNonarchimedean v) (hh : Mixes v S H) :
    Mixes v S (G * H) :=
  fun i => ⟨(hg i).1.mul hv (hh i).1, fun _ _ => by
    rw [Pi.mul_apply, Units.val_mul, Matrix.mul_apply]
    exact S.sum_mem (fun _ _ => S.mul_mem ((hg i).2 ..) ((hh i).2 ..))⟩

private theorem mat_mem (A : Matrix (Fin n) (Fin n) K) (ha : ∀ a b, A a b ∈ S)
    (d : ℕ) (a b : WeakComposition n d) : Homog.mat d A a b ∈ S := by
  let B : Matrix (Fin n) (Fin n) S := of fun i j => ⟨A i j, ha i j⟩
  change Homog.mat d (B.map S.subtype) a b ∈ S
  rw [← Homog.mat_map, Matrix.map_apply]
  exact (Homog.mat d B a b).property

theorem rep_iso [Fintype I] [DecidableEq I] (O : Subring K)
    (ho : ∀ x, x ∈ O ↔ v x ≤ 1)
    (d : I → ℕ) (G : I → GL (Fin n) K) (hg : ∀ i, Iso v (G i)) :
    Iso v (rep d G) := by
  have h (H : I → GL (Fin n) K) (hh : ∀ i, Size v (H i) 1) : Size v (rep d H) 1 := by
    intro a b
    rw [← ho, rep_apply]
    exact O.prod_mem (fun i _ => mat_mem _ (fun p q => (ho _).mpr (hh i p q)) _ _ _)
  refine ⟨h G (fun i => (hg i).1), ?_⟩
  rw [← map_inv]
  exact h _ (fun i => (hg i).2)

/-! ## Matrices for hub transitions -/

private theorem mixes_involution (hs : ∀ x ∈ S, v x ≤ 1)
    (A : Matrix (Fin n) (Fin n) K) (ha : A*A = 1) (hm : ∀ i j, A i j ∈ S) :
    ∃ G : Mixers v S I n, ∀ i, (G.val i).val = A := by
  let U : GL (Fin n) K := ⟨A,A,ha,ha⟩
  have h : Size v U 1 := fun i j => hs _ (hm i j)
  exact ⟨⟨fun _ => U, fun _ => ⟨⟨h,h⟩,hm⟩⟩, fun _ => rfl⟩

private theorem hub_actions [NeZero n] (hs : ∀ x ∈ S, v x ≤ 1) :
    ∃ G H : Mixers v S I n, (∀ i a, G.val i a 0 = 1) ∧ (∀ i a, H.val i 0 a = 1) := by
  let A : Matrix (Fin n) (Fin n) K :=
    of fun i j =>
      (if 0 = j then 1 + (if i = 0 then 1 else 0) else 0) - (if i = j then 1 else 0)
  have am i j : A i j ∈ S := by
    simp only [A, of_apply]
    apply S.sub_mem
    · split
      · apply S.add_mem S.one_mem
        split <;> simp
      · exact S.zero_mem
    · split <;> simp
  have aa : A*A = 1 := by
    have row j : A 0 j = if 0 = j then 1 else 0 := by by_cases h : 0 = j <;> simp [A,h]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    conv_lhs => enter [2,k,1]; unfold A; rw [of_apply]
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [row]
    simp [A]
  have col i : A i 0 = 1 := by simp [A]
  obtain ⟨G,hg⟩ := mixes_involution (I := I) hs A aa am
  obtain ⟨H,hh⟩ := mixes_involution (I := I) hs Aᵀ
    (by rw [← transpose_mul, aa, transpose_one]) (fun _ _ => am ..)
  exact ⟨G,H,by simp [hg,col], by simp [hh,col]⟩

private theorem diag_action (hv : IsNonarchimedean v)
    (x : I → Fin n → K) (hx : ∀ i j, x i j ∈ S ∧ v (x i j) = 1) :
    ∃ G : Mixers v S I n, ∀ i, (G.val i).val = diagonal (x i) := by
  let D i := dia fun j => Units.mk0 (x i j) (v.pos_iff.mp (by rw [(hx i j).2]; norm_num))
  have hd i : (D i).val = diagonal (x i) := rfl
  refine ⟨⟨D,fun i => ⟨Iso.mk hv ?_ ?_, ?_⟩⟩,hd⟩
  · intro j k
    rw [hd, diagonal_apply]
    split
    · exact (hx i j).2.le
    · simp
  · rw [hd, det_diagonal, map_prod]
    exact Finset.prod_eq_one fun j _ => (hx i j).2
  · intro j k
    rw [hd, diagonal_apply]
    split
    · exact (hx i j).1
    · exact S.zero_mem

variable [Fintype I] [DecidableEq I]
variable (hv : IsNonarchimedean v)
variable (hs : ∀ x ∈ S, v x ≤ 1)
variable {a : ℝ} (ha : 0 < a) (hu : ∃ uniformizer ∈ S, v uniformizer = exp (-a))
variable (d : I → ℕ)

include hv hs ha hu

private theorem select (c : Keys n d → K) {b : ℝ}
    (hc : ∀ (G : I → GL (Fin n) K) (w : Keys n d → K), Mixes v S G →
      (rep d G).val = diagonal w → v (∑ i, c i * w i) ≤ exp b)
    (m : Keys n d) :
    v (c m) ≤ exp (b + 2*a*∑ i, (d i:ℝ)) := by
  rw [← Nat.cast_sum]
  refine interpolate hv hs ha hu (fun i (j : I × Fin n) => (i j.1).val j.2)
    ?_ _ ?_ c ?_ m
  · intro i k h
    exact funext fun j => Subtype.ext (funext fun l => congrFun h (j,l))
  · intro i
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => (i j).property
  · intro x hx
    obtain ⟨G,hg⟩ := diag_action hv (fun i j => x (i,j)) (fun i j => hx (i,j))
    simp_rw [Fintype.prod_prod_type]
    exact hc _ _ G.property (rep_diagonal d _ _ hg)

private theorem pick
    (z : Keys n d → Keys n d → K) {b : ℝ}
    (hz : ∀ G : Mixers v S I n, v (∑ i, ∑ j, z i j * rep d G.val i j) ≤ exp b)
    (m l h : Keys n d) (G H : Mixers v S I n) :
    v (z m l * (rep d G.val m h * rep d H.val h l)) ≤ exp (b + 6*a*∑ i, (d i:ℝ)) := by
  let δ := 2*a*∑ i, (d i:ℝ)
  have row F (hf : Mixes v S F) :
      v (∑ j, z m j * rep d F m j) ≤ exp (b + δ) := by
    refine select hv hs ha hu d (fun i => ∑ j, z i j * rep d F i j) ?_ m
    intro D w hd he
    apply le_trans _ (hz ⟨_, hd.mul hv hf⟩)
    dsimp only
    rw [map_mul, Units.val_mul, he]
    refine le_of_eq (congrArg v (Finset.sum_congr rfl fun i _ => ?_))
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [diagonal_mul, mul_assoc, mul_comm (w i)]
  have col F (hf : Mixes v S F) :
      v (z m l * rep d F m l) ≤ exp (b + δ + δ) := by
    refine select hv hs ha hu d (fun j => z m j * rep d F m j) ?_ l
    intro D w hd he
    apply le_trans _ (row _ (hf.mul hv hd))
    rw [map_mul, Units.val_mul, he]
    simp [mul_assoc]
  rw [show b + 6*a*∑ i, (d i:ℝ) = b + δ + δ + δ by unfold δ; ring]
  refine select hv hs ha hu d (fun i => z m l * (rep d G.val m i * rep d H.val i l)) ?_ h
  intro D w hd he
  apply le_trans _ (col _ (G.property.mul hv (hd.mul hv H.property)))
  rw [map_mul (rep d), map_mul (rep d), Units.val_mul, Units.val_mul, he, Matrix.mul_apply, Finset.mul_sum]
  refine le_of_eq (congrArg v (Finset.sum_congr rfl fun i _ => ?_))
  rw [diagonal_mul]
  ring

theorem rep_span [CharZero K] [NeZero n] {p : ℕ} (hp : p.Prime) (hl : v p < 1)
    {t : ℝ} (ht : 0 < t) :
    SpanTest v (fun G : Mixers v S I n => rep d G.val)
      (∑ i, (6*a*d i - (n*t + d i / t) * log (v p))) := by
  intro z b hz m l
  obtain ⟨G,H,hg,hh⟩ := hub_actions (I := I) (n := n) hs
  let h : Keys n d := fun i => Homog.hub (d i)
  have left : rep d G.val m h = 1 := by
    rw [rep_apply]
    exact Finset.prod_eq_one fun i _ => Homog.toHub _ _ (hg i) _
  have right : exp (∑ i, (n*t + d i / t) * log (v p)) ≤ v (rep d H.val h l) := by
    rw [rep_apply, map_prod, exp_sum]
    apply Finset.prod_le_prod (fun _ _ => (exp_pos _).le)
    intro i _
    rw [show h i = Homog.hub (d i) from rfl, Homog.fromHub _ _ (hh i)]
    simpa only [Finset.card_univ, Fintype.card_fin, WeakComposition.sum_val] using
      av_multinomial hv hp hl Finset.univ (l i).val ht
  have e := pick hv hs ha hu d z hz m l h G H
  rw [left, one_mul, map_mul] at e
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← add_sub_assoc, exp_sub, le_div_iff₀ (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left right (v.nonneg _)).trans e

end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_OrdinaryDeterminant
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.PriceAt.scale_int _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open Cone Real Matrix
open scoped BigOperators

variable {L : PriceModel} {X I J : Type} {n : ℕ}

/-- Isometries are nonexpanding. -/
theorem close_mul {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v)
    {M : GL (Fin n) K} (hm : Iso v M) {x y : Fin n → K} {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ r, v (x r - y r) ≤ t) (r : Fin n) :
    v ((M.val *ᵥ x) r - (M.val *ᵥ y) r) ≤ t := by
  rw [← Pi.sub_apply, ← mulVec_sub]
  unfold mulVec dotProduct
  refine av_sum_le hv ht (fun i _ => ?_)
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (hm.1 _ _)).trans (h i)

namespace Scene
variable [Finite X] (C : Scene L X I J)

variable {C} {q : ℝ} {S : Subring L.K} {w : Data L X I n}
variable [Fintype I] [DecidableEq I]

theorem Symmetry.act (h : C.Symmetry q S) (hw : C.Near q w)
    (s : I → J → ℝ) (d : J → I → ℕ) (G : Mixers L.av S I n) :
    ∃ w' : {w : Data L X I n // C.Near q w}, ∃ e : Equiv.Perm (Fin n → X),
      ((C.stage n).c.comap e).Sim L.int (C.stage n).c ∧
      ∀ j x, (block s d w).act (fun j => rep (d j) G.val) j x =
        block s d w'.val j (e x) := by
  obtain ⟨e,he,hg⟩ := h n G
  let m i := (G.val i).val
  let w' : Data L X I n := fun x i => m i *ᵥ w (e.symm x) i
  have ne : C.Near q w' := by
    intro y i r
    obtain ⟨x,rfl⟩ := e.surjective y
    unfold w'
    rw [e.symm_apply_apply, ← sub_add_sub_cancel _ ((m i *ᵥ C.data n x i) r)]
    exact (L.ultra _ _).trans (max_le
      (close_mul L.ultra (G.2 i).1 (exp_pos _).le (hw x i) _) (hg x i r))
  have g := C.stage_gen n
  refine ⟨⟨w',ne⟩,e,(g.le_iff (g.comap e)).mp he,fun j x => ?_⟩
  rw [Lines.act, block_eq, block_eq, rep_action]
  simp [w',m,mulVec_smul]

end Scene

variable [Fintype I] [DecidableEq I] [NeZero n]

theorem expect_gain (d : I → ℕ) (g : (I → ℕ) → ℝ) (r : Fin n) :
    (𝔼 m : Keys n d, g (parts m r)) = mean d n g := by
  let σ := Equiv.swap 0 r
  let f (m : Keys n d) : Keys n d := fun i =>
    ⟨(m i).val ∘ σ, (Equiv.sum_comp σ (m i).val).trans (m i).property⟩
  have inv : Function.Involutive f := fun m => funext fun i =>
    Subtype.ext (funext fun r => by simp [f,σ])
  refine Fintype.expect_equiv (Function.Involutive.toPerm f inv) _ _ fun m => ?_
  change g (parts m r) = g (parts m (σ 0))
  rw [Equiv.swap_apply_left]

namespace Scene

theorem lcd_mat (d : J → I → ℕ) (g : J → (I → ℕ) → ℝ) (j : J) :
    lcd L.av (mat L g n d j) / Fintype.card (Keys n (d j)) = n * mean (d j) n (g j) := by
  rw [mat, lcd_dia, ← Fintype.expect_eq_sum_div_card]
  simp only [factor, sp_prod]
  rw [Finset.expect_sum_comm]
  simp [sp, expect_gain]

variable [Finite X] [Nonempty X] [Fintype J] [Costs] [CharZero L.K]
variable {C : Scene L X I J} {s : I → J → ℝ} {d : J → I → ℕ}

theorem Good.gain {q ε a t : ℝ}
    (h : C.Good s ε n d)
    (hq : 0 < q) {S : Subring L.K} (hs : S ≤ L.int)
    (sym : C.Symmetry q S)
    (ha : 0 < a) (hu : ∃ x ∈ S, L.av x = exp (-a))
    {p : ℕ} (hp : p.Prime) (hl : L.av p < 1)
    (ht : 0 < t)
    (M : J → Leg L X) (g : J → (I → ℕ) → ℝ)
    (load : ∀ j, Load (M j) C.z (net s g j))
    (hm : ∀ j, Monotone (net s g j)) :
    (C.body (C.raw s)).ord - ε +
      ∑ j, (mean (d j) n (g j) - loss n (d j) a t (log (L.av p))) ≤
    (C.body M).ord + budget I C.d C.h q := by
  have nw : C.Near q (C.data n) := by
    intro x i r
    simpa [data] using (exp_pos (-q)).le
  have b := (C.stage n).det
    (fun w : {w : Data L X I n // C.Near q w} => block s d w.val)
    (fun G : Mixers L.av S I n => fun j => rep (d j) G.val)
    (fun G j => rep_iso L.int (fun _ => Iff.rfl) _ _ (fun i => (G.2 i).1))
    (fun w G => sym.act w.2 s d G)
    _ (fun j => rep_span L.ultra (fun _ hx => hs hx) ha hu (d j) hp hl ht)
    (mat L g n d) ⟨_,nw⟩ h
    (fun w => Near.val_bound w.2 hq M load hm d)
  simp_rw [lcd_mat] at b
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [← mul_le_mul_iff_right₀ pn, mul_add, Finset.mul_sum]
  simp only [mul_sub (n:ℝ) (mean _ n _), loss, mul_div_cancel₀ _ pn.ne']
  exact b

end Scene
end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Rear
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.PriceAt.scale_int _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.LocalModel.BoseImpl.π_select _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.Degree.Rear

open Cone Body Real Matrix

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p) (k : LocalModel.ι B)

private theorem action {n : ℕ} (G : GL (Fin n) B)
    (h : Iso L.av G) (m : ∀ r s, G r s ∈ L.S k) :
    ∃ e : Equiv.Perm (Fin n → L.R k), ∀ x r,
      L.av ((G.val *ᵥ (L.lift k ∘ x)) r - L.lift k (e x r)) ≤ L.threshold k := by
  let z x := G.val *ᵥ (L.lift k ∘ x)
  have hz x r : z x r ∈ L.S k := by
    unfold z mulVec dotProduct
    exact (L.S k).sum_mem (fun s _ => (L.S k).mul_mem (m r s) (L.lift_mem (x s)))
  let f x := L.red k ∘ z x
  have hf : Function.Injective f := by
    intro x y he
    funext r
    rw [← L.red_lift (x r), ← L.red_lift (y r),
      L.red_eq_iff (L.lift_mem _) (L.lift_mem _)]
    have b s := (L.red_eq_iff (hz x s) (hz y s)).mp (congrFun he s)
    simpa [z] using close_mul L.ultra h.inv (L.threshold_pos k).le b r
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  intro x r
  exact (L.red_eq_iff (hz x r) (L.lift_mem (f x r))).mp (L.red_lift _).symm

variable {I J : Type} [Fintype I]

variable (S : I → Sector) (d : Plane) (h : J → Plane) (r : ℝ)

theorem symmetry {q : ℝ} (hq : L.threshold k ≤ exp (-q)) :
    (scene L k S d h r).Symmetry q (L.S k) := by
  intro n G
  choose g hg using fun i => action L k (G.val i) (G.2 i).1 (G.2 i).2
  let c := Equiv.piComm (fun (_ : Fin n) (_ : I) => L.R k)
  let e := c.trans ((Equiv.piCongrRight g).trans c.symm)
  refine ⟨e,?_,fun x i s => (hg i _ s).trans hq⟩
  rw [Scene.copies_base, comap_add, comap_tap]
  apply add_le_add _ (tap_mono _ _ (fun _ _ he => e.injective he))
  simp only [copies, scene, comap_view, ← view_join]
  apply view_mono
  intro a x y he s a' ha i hi
  have ee : c x i = c y i :=
    (g i).injective (funext fun t => he t a' ha i hi)
  exact congrFun ee s

variable [Fintype J]

open Filter Topology

theorem tendsto [Costs] (M : J → Leg L.lab (I → L.R k)) :
    Tendsto (fun r => ((scene L k S d h r).body M).ord - r * (rows L k S).base)
      atTop (𝓝 (cost L k S d h M)) := by
  have hF : (front L k d h M).Sep := (sep_tap _).add_right _
  refine (Costs.tendsto_cost (rows L k S) hF).congr ?_
  intro r
  simp only [Scene.body, Scene.base, scene, backed, front]
  rw [add_comm (_ + _) (view ..), add_assoc]

theorem cost_raw [Costs] (s : I → J → ℝ) (hs : 0 ≤ s) :
    cost L k S d h ((scene L k S d h r).raw s) =
      ∑ i, (oneBody L k d h (s i)).cost (Env.atom (S i) _) := by
  have hb (i) : (oneBody L k d h (s i)).Sep := (sep_tap _).add_right _
  rw [cost, ← Costs.cost_pi _ hb]
  congr 1
  simp only [front, Scene.raw, Leg.place_sum, oneBody, comap_add, comap_sum, comap_tap,
    Function.id_comp, Leg.comap_atSite, Finset.sum_add_distrib, tap_pi]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Leg.comap_power]
  · rfl
  · exact fun x => L.int.mul_mem (L.lab.scl_mem_int.mpr (hs i j)) (L.lift_av x)

end OAI.NumberTheory.Beal.Degree.Rear
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_ExposedDeterminant
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.LocalModel.BoseImpl.π_select _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open Filter Topology Cone Real

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {Ω I J : Type} [Fintype I] [Fintype J]

theorem cost_plain [Costs] (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)
    (rate : Rate u L b)
    (S : I → Sector) (d : Plane) (h : J → Plane)
    (s : I → J → ℝ) (hs : 0 ≤ s) :
    multiCost u L S d h (plain L b s) =
      ∑ i, oneCost u L b (S i) d h (s i) := by
  unfold multiCost oneCost
  rw [← Asymptotic.mk_sum]
  apply Asymptotic.mk_congr
  apply (eventually_tensor _ _).mpr
  filter_upwards [rate.1.eventually (eventually_ge_atTop 0)] with ω hb
  exact Eventually.of_forall fun k =>
    Rear.cost_raw (L ω) k S d h 0 (fun i j => s i j / b ω)
      (fun i j => div_nonneg (hs i j) hb)

private theorem expose {X : Type} {u : Filter X}
    (A : X → ℝ) {a : ℝ} {f : ℝ → ℝ} (hf : HasDerivAt f (-a) 0) (h0 : f 0 = 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ r : X → ℝ,
      Tendsto r u (𝓝 (f t)) ∧ ∀ᶠ x in u, -(A x) * t ≤ r x) :
    Tendsto A u (𝓝 a) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have e := (tendsto_order.mp hf.tendsto_slope_zero_right).2 _ (neg_lt_neg hb)
    obtain ⟨t, ht, (hp : 0 < t), r, hr, he⟩ :=
      (e.and ((eventually_mem_nhdsWithin).and (h.filter_mono nhdsWithin_le_nhds))).exists
    have fh : f t < -b*t := (div_lt_iff₀ hp).mp (by simpa [h0,div_eq_inv_mul] using ht)
    filter_upwards [he, (tendsto_order.mp hr).2 _ fh] with x hx hxe
    exact neg_lt_neg_iff.mp ((mul_lt_mul_iff_left₀ hp).mp (hx.trans_lt hxe))
  · intro b hb
    have e := (tendsto_order.mp hf.tendsto_slope_zero_left).1 _ (neg_lt_neg hb)
    obtain ⟨t, ht, (hp : t < 0), r, hr, he⟩ :=
      (e.and ((eventually_mem_nhdsWithin).and (h.filter_mono nhdsWithin_le_nhds))).exists
    have fh : f t < -b*t := (lt_div_iff_of_neg hp).mp (by simpa [h0,div_eq_inv_mul] using ht)
    filter_upwards [he, (tendsto_order.mp hr).2 _ fh] with x hx hxe
    exact neg_lt_neg_iff.mp ((mul_lt_mul_right_of_neg hp).mp (hx.trans_lt hxe))

namespace Trial

variable [DecidableEq J] (T : Trial B p Ω I J)

section
omit [Fintype I]

theorem tendsto_flat :
    Tendsto (fun z : Sample B Ω => z.1) T.full (flat B T.u) := by
  refine tendsto_def.mpr (fun s h => (eventually_tensor ..).mpr ?_)
  filter_upwards [h] with i hi
  exact Eventually.of_forall fun _ => hi

theorem tendsto_outer :
    Tendsto (fun z : Sample B Ω => z.1.1) T.full T.u := by
  refine tendsto_def.mpr (fun s h => (eventually_tensor ..).mpr ((eventually_tensor ..).mpr ?_))
  filter_upwards [h] with i hi
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => hi

theorem large : Tendsto T.zoom T.full atTop := T.rate.1.comp T.tendsto_outer

theorem pos : ∀ᶠ z in T.full, 0 < T.zoom z :=
  T.large.eventually (eventually_gt_atTop 0)

end

variable [Costs]

theorem diff_outer (M : Legs J I T.L) :
    Asymptotic.outer _ rear (T.cost M - T.cost T.raw) = Asymptotic.mk T.full (T.diff M) := by
  unfold cost multiCost
  rw [← Asymptotic.mk_sub, ← Asymptotic.pack_const]
  refine Eq.trans ?_ (Asymptotic.pack_mk _ _ (fun i r => T.diff M (i,r)))
  congr 1
  funext i
  symm
  rw [Asymptotic.mk_eq_const]
  have t := Rear.tendsto (T.L i.1) i.2 T.S T.d T.h
  refine (((t (M i)).sub (t (T.raw i))).mono_left (Ultrafilter.of_le _)).congr ?_
  intro r
  exact sub_sub_sub_cancel_right ..

theorem valid : ∃ r, T.Valid r := by
  have e : ∀ᶠ z in T.full, ∃ r : Report I J,
      (T.scene z).Good (T.scores z.1.1) (1/T.zoom z) r.n r.D := by
    filter_upwards [T.pos] with z hz
    obtain ⟨n,hn,D,hd⟩ := (T.scene z).good (s := T.scores z.1.1)
      (fun i j => div_nonneg (T.hs i j).le hz.le) (one_div_pos.mpr hz)
    let : NeZero n := ⟨hn.ne'⟩
    exact ⟨⟨n,D⟩,hd⟩
  refine ⟨fun z => Classical.epsilon _, e.mono fun z hz => Classical.epsilon_spec hz⟩

variable {T} {r : Sample B Ω → Report I J}

theorem Valid.scale (hr : T.Valid r) (i : I) (j : J) :
    Tendsto (fun z => (r z).frac (T.zoom z) j i) T.full (𝓝 (T.a i j)) := by
  classical
  obtain ⟨f,hf,h⟩ := T.ex i j
  have h0 : f 0 = 0 := by
    have e := h.self_of_nhds
    simp at e
    exact Asymptotic.const_eq_zero.mp e.symm
  apply expose _ hf h0
  have pos := T.hs i j
  filter_upwards [h, le_mem_nhds (neg_lt_zero.mpr pos)] with t ht ht'
  let s := T.s + Pi.single i (Pi.single j t)
  have hs : 0 ≤ s := by
    intro u v
    have := T.hs u v
    by_cases hi : u = i
    · by_cases hj : v = j
      · subst u v
        simpa [s] using (neg_le_iff_add_nonneg'.mp ht')
      simpa [s,hi,hj] using this.le
    simpa [s,hi] using this.le
  let M := plain T.L T.b s
  have eq : T.cost M - T.cost T.raw = Asymptotic.const _ (f t) := by
    rw [cost, cost, cost_plain _ _ _ T.rate _ _ _ _ hs,
      cost_plain _ _ _ T.rate _ _ _ _ (fun u v => (T.hs u v).le),
      ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simpa [s] using ht
    · intro u _ hu; simp [s,hu]
  have lim : Tendsto (T.diff M) T.full (𝓝 (f t)) := by
    rw [← Asymptotic.mk_eq_const, ← T.diff_outer, eq, Asymptotic.outer_const]
  refine ⟨_, add_zero (f t) ▸ lim.add (T.large.const_div_atTop 1), ?_⟩
  filter_upwards [hr, T.pos] with z hz hp
  dsimp only [diff]
  rw [sub_add, le_sub_iff_add_le']
  have p := hz.perturb (t := fun i j => s i j / T.zoom z)
    (fun i j => div_nonneg (hs i j) hp.le)
  apply le_trans _ p
  refine add_le_add le_rfl ?_
  simp only [scores, zoom, s, Pi.add_apply, add_div, sub_add_cancel_left]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [Pi.single_eq_same, Report.frac]
      exact le_of_eq (by ring)
    · intro x _ h; simp [h]
  · intro x _ h; simp [h]

variable (T)

omit [Fintype I] [Costs] in
private theorem squeeze :
    Tendsto (fun z => √(T.zoom z) * T.logp z) T.full (𝓝 0) := by
  obtain ⟨C,hC⟩ := T.rate.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_sqrt_atTop.comp T.large).const_div_atTop (-C))
    (tendsto_const_nhds (x := (0:ℝ))) ?_ ?_
  · filter_upwards [T.pos, T.tendsto_outer.eventually hC] with z hz h
    rw [Function.comp_apply, div_le_iff₀' (sqrt_pos.mpr hz),
      ← mul_assoc, mul_self_sqrt hz.le, neg_le]
    simpa only [mul_neg] using h
  · exact Eventually.of_forall fun z => mul_nonpos_of_nonneg_of_nonpos
      (sqrt_nonneg _) (log_nonpos ((T.L _).av_p_pos.le) ((T.L _).av_p_lt.le))

variable {T} in
theorem Valid.loss (hr : T.Valid r) (j : J) :
    Tendsto (T.loss r j) T.full (𝓝 0) := by
  have one (i : I) : Tendsto (fun z =>
      6 / T.zoom z * (r z).frac (T.zoom z) j i -
        (√(T.zoom z) * T.logp z) * (1 + (r z).frac (T.zoom z) j i))
      T.full (𝓝 0) := by
    simpa only [zero_mul, sub_self] using
      ((T.large.const_div_atTop 6).mul (hr.scale i j)).sub
        (T.squeeze.mul ((hr.scale i j).const_add 1))
  have h := tendsto_finsetSum Finset.univ (fun i _ => one i)
  rw [Finset.sum_const_zero] at h
  apply h.congr'
  filter_upwards [T.pos] with z hz
  have hn : 0 < ((r z).n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [Trial.loss, Scene.loss, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cut Report.frac
  field_simp
  have eq := sq_sqrt hz.le
  generalize √(T.zoom z) = t at eq ⊢
  rw [← eq]
  ring

omit [Costs] in
theorem wire : Tendsto (fun z => Scene.budget I T.d T.h (T.zoom z)) T.full (𝓝 0) := by
  simpa [Scene.budget] using tendsto_finsetSum Finset.univ
    (fun j _ => tendsto_finsetSum (Finset.univ (α := I)) (fun _ _ =>
      (boseCost_tendsto_atTop (dist T.d (T.h j))).comp T.large))

omit [Costs] [Fintype I] in
private theorem eventually_ok : ∀ᶠ z in T.full,
    let L := T.L z.1.1
    L.threshold z.1.2 ≤ exp (-T.zoom z) ∧
    ∃ x ∈ L.S z.1.2, L.av x = exp (-T.cut z) := by
  refine (eventually_tensor _ _).mpr ((eventually_tensor _ _).mpr ?_)
  filter_upwards [T.rate.1.eventually (eventually_gt_atTop 0)] with ω hb
  obtain ⟨x,hx⟩ := (T.L ω).onto _ (exp_pos (-(1 / (T.b ω)^2)))
  have hxO := (T.L ω).mem_O_of_lt (x := x) (by rw [hx, exp_lt_one_iff, neg_lt_zero]; positivity)
  filter_upwards [(T.L ω).eventually_mem_S hxO,
    (T.L ω).tendsto_threshold.eventually (ge_mem_nhds (exp_pos (-T.b ω)))] with i hi he
  exact Eventually.of_forall fun _ => ⟨he,x,hi,hx⟩

/--
Exposed-score determinant estimate. For raw bodies at fixed positive
scores `s`, the fresh cost gain of passing to legs `M` is at least the sum
of `G j` over the lines `j`, evaluated at their exposures.
Here `g` records the monomial bonuses (`Bonus`), assumed monotone-net,
and `G` lower bounds their uniform-composition expectations.
-/
theorem gain [DecidableEq I]
    (M : Legs J I T.L)
    (g : Ω → J → (I → ℕ) → ℝ) (G : J → (ℝ × (I → ℝ)) → ℝ)
    (ct : ∀ j, ContinuousAt (G j) (0, fun i => T.a i j))
    (bonus : Bonus T.u T.L T.b T.s M g)
    (ok : ∀ᶠ ω in T.u, ∀ j,
      Monotone (net (T.scores ω) (g ω) j) ∧
      ∀ (d : I → ℕ) (n : ℕ) [NeZero n],
        G j (1/T.b ω, fun i => (d i:ℝ)/n/T.b ω) ≤ mean d n (g ω j)) :
    Asymptotic.const _ (∑ j, G j (0, fun i => T.a i j)) ≤ T.cost M - T.cost T.raw := by
  obtain ⟨r,hr⟩ := T.valid
  let target j := G j (0, fun i => T.a i j)
  let term j z := G j (1/T.zoom z, (r z).frac (T.zoom z) j) - T.loss r j z
  have lim j : Tendsto (term j) T.full (𝓝 (target j)) := by
    rw [← sub_zero (target j)]
    exact ((ct j).tendsto.comp ((T.large.const_div_atTop 1).prodMk_nhds
      (tendsto_pi_nhds.mpr (fun i => hr.scale i j)))).sub (hr.loss j)
  have t := ((tendsto_finsetSum _ (fun j (_ : j ∈ Finset.univ) => lim j)).sub
    (T.large.const_div_atTop 1)).sub T.wire
  rw [sub_zero, sub_zero] at t
  change Asymptotic.const _ (∑ j, target j) ≤ _
  rw [← Asymptotic.outer_le (v := rear), Asymptotic.outer_const, diff_outer,
    ← Asymptotic.mk_eq_const.mpr t]
  apply Asymptotic.mk_mono
  filter_upwards [hr, T.pos, T.tendsto_flat.eventually bonus, T.tendsto_outer.eventually ok,
    T.eventually_ok] with z hz hp bonus ok he
  rw [diff, sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le,
    sub_add_eq_add_sub, add_comm (∑ _, _), ← sub_add_eq_add_sub]
  let L := T.L z.1.1
  let : CharZero L.lab.K := inferInstanceAs (CharZero B)
  have cut_pos : 0 < T.cut z := by unfold cut; positivity
  have bound := hz.gain hp ((L.S_le_O z.1.2).trans L.O_le_int)
    (Rear.symmetry _ _ _ _ _ _ he.1)
    cut_pos he.2 p.property L.av_p_lt (sqrt_pos.mpr hp) (M z.1) (g z.1.1)
    (fun j => (load_net ..).mpr (bonus j)) (fun j => (ok j).1)
  exact le_trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ => sub_le_sub ((ok j).2 ..)
    le_rfl)) bound

end Trial
end OAI.NumberTheory.Beal.Degree
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.instPartialOrder _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.instSemilatticeSup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.instOrderBotRead _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_up _root_.OAI.NumberTheory.Beal.Cone.Sector.dot_zero _root_.OAI.NumberTheory.Beal.Cone.Sector.w_empty _root_.OAI.NumberTheory.Beal.Cone.Sector.w_singleton _root_.OAI.NumberTheory.Beal.Cone.Sector.width_const _root_.OAI.NumberTheory.Beal.Cone.topTemp_empty _root_.OAI.NumberTheory.Beal.Cone.topTemp_pair _root_.OAI.NumberTheory.Beal.Cone.topTemp_singleton _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Ctx.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.mk_rep _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.atSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_mk _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Internal.World.typed_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.cap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shift _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.defect_shiftSeq _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.len_tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.mask_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.res_self _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_le_shiftSeq_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_le_shift_iff _root_.OAI.NumberTheory.Beal.ProbeCalculus.Probe.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.cost_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.Read.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.at_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.has_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.sees_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_typed _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.shift_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree.Penalty

open Cone Body Real
open Prod (fst snd)

variable {L : PriceModel} {X Y : Type} [Finite X] [Finite Y]

theorem sep {r : Body L (X × Y)} (hr : r.Encodes fst) {c : Body L Y} (hc : c.Sep) :
    (r + c.comap snd).Sep :=
  (hr.add_right _).pair ((hc.encodes_comap snd).add_left _)

/--
Decoupling. If a mixed body `r(x,y)` becomes `b(x)` upon tapping
`y` at some height, the joint price with `c(y)` dominates the
sum of prices of `b` and `c`.
-/
theorem decouple [Costs] [Nonempty X] [Nonempty Y] (A : Env X) (B : Env Y)
    {b : Body L X} (hb : b.Sep) {c : Body L Y} (hc : c.Sep)
    {r : Body L (X × Y)} (hr : r.Encodes fst) (h : ℝ)
    (eq : r + tap L (up h) snd = b.comap fst + tap L (up h) snd) :
    b.cost A + c.cost B ≤ (r + c.comap snd).cost (A.prod B) := by
  obtain ⟨I,hI⟩ := (A.prod B).typed_exists
  obtain ⟨d,hd⟩ := Costs.free_low hc I
  have sep' (u) : (r.shift u + c.comap snd).Sep := sep (hr.map _) hc
  have affine t (ht : t ≤ d-h) :
      (r.shift (up t) + c.comap snd).cost (A.prod B) = b.cost A + A.drift (up t) + c.cost B := by
    have free w hs := hd (show (A.prod B).Typed I snd from hI.post _) w hs {up (h+t)}
      (by simpa [temp_up] using (show ∀ _s ∈ I, h+t ≤ d from fun _ _ => by linarith))
    rw [← Costs.cost_shift _ hb, ← Costs.cost_prod _ _ (hb.shift _) hc,
      ← free _ (sep' _), ← free _ ((hb.shift _).prod hc), taps_singleton,
      up_add, ← shift_tap, comap_shift, add_right_comm, ← add_shift, eq, add_shift,
      add_right_comm]
  let t := min (d-h) 0
  have slide := Costs.cost_slide (A.prod B)
    (((Slide.refl r).shift 0 (up (t+t))).add (.refl (c.comap snd)))
    (show (1/2:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (sep' _) (sep' _) (sep' _)
  have drift : A.drift (up (t+t)) = A.drift (up t) + A.drift (up t) := by
    simpa only [one_smul, one_mul, up_add] using Costs.drift_mix A 1 1 (up t) (up t)
  rw [smul_zero, zero_add, ← up_mul, show 1/2*(t+t) = t by ring, shift_zero,
    affine t (min_le_left ..), affine (t+t) (add_le_of_nonpos_of_le (min_le_right ..)
      (min_le_left ..)), drift] at slide
  linarith only [slide]

variable {pen : ℕ → ℝ}

/-- Translating the penalized series to `y` when raw powers of `y-z` are present. -/
private theorem translate {z y : X → L.K} (hz : Integral z) (hy : Integral y)
    (h0 : pen 0 = 0) (hm : Monotone pen) :
    Leg.power L (y-z) + Leg.series L y pen ≤ Leg.series L z pen + Leg.power L (y-z) := by
  let p := fun k : Unit → ℕ => pen (k ())
  have ld : Load (Leg.series L z pen) (fun _ => z) p := by
    intro k
    simpa [p] using (Leg.gen_series hz h0 hm).mem (k ())
  have tr := ld.translate (fun _ _ h => hm (h ())) (Leg.closed_power L (y-z))
    (y := fun _ => y) (fun _ => Leg.mem_power (fun x => L.int.sub_mem (hy x) (hz x)))
  rw [add_comm]
  have le : Leg.series L y pen ≤ Leg.series L z pen + Leg.power L (y-z) :=
    (Leg.gen_series hy h0 hm).le fun k => by simpa [p] using tr (fun _ => k)
  exact (add_le_add le le_rfl).trans
    (by rw [add_assoc]; exact add_le_add le_rfl (Leg.closed_power ..).le)

/-- With y latched, powers of z are equivalent to powers of y-z. -/
private theorem latch {z y : X → L.K} (hz : Integral z) (hy : Integral y)
    {E : Leg L X} (hc : E.Closed) (he : y ∈ E.space) :
    Leg.power L (y-z) + E = Leg.power L z + E := by
  have le {w} (hw : Integral w) : Leg.power L (y-w) + E ≤ Leg.power L w + E := by
    have h := (Leg.closed_power L w).add hc
    exact h.add_le (h.power_le (Submodule.sub_mem _ (Leg.le_add_right _ _ he)
      (Leg.le_add_left _ _ (Leg.mem_power hw)))) (Leg.le_add_right ..)
  have hi : Integral (y-z) := fun x => L.int.sub_mem (hy x) (hz x)
  exact le_antisymm (le hz) (by simpa using le hi)

/-- Transfer from model `y` to target `z`. The translate `y-z` must be
realized up to high precision by a permutation of `y` (depending on `z`).
The model penalty-price drop covers the target price drop, up to an error wire. -/
theorem transfer [Costs] [Nonempty X] [Nonempty Y]
    (A : Env X) (S : Sector) {c : Body L X} (hc : c.Sep)
    {z : X → L.K} (hz : ∀ x, L.av (z x) ≤ 1) (ht : A.Typed S z)
    {y : Y → L.K} (hy : ∀ x, L.av (y x) ≤ 1)
    (h0 : pen 0 = 0) (hm : Monotone pen)
    {b : ℝ} (hb : 0 < b) (σ : L.K → Equiv.Perm Y)
    (hp : ∀ x v, L.av (y v - z x - y (σ (z x) v)) ≤ exp (-b))
    (d : Plane) (h : ℝ) :
    (c + (Leg.series L z 0).atSite (up h)).cost A +
      (tap L d id + (Leg.series L y pen).atSite (up h)).cost (.atom S Y) ≤
    (c + (Leg.series L z pen).atSite (up h) + tap L d z).cost A +
      (tap L d id + (Leg.power L y).atSite (up h)).cost (.atom S Y) +
      boseCost (dist d (up h)) b := by
  rw [Leg.series_zero_pen hz]
  let mix := y ∘ snd - z ∘ fst
  let r := c.comap fst + (Leg.power L mix).atSite (up h)
  have hr : r.Encodes fst := (hc.encodes_comap fst).add_right _
  have iz : Integral (z ∘ (fst : X × Y → _)) := fun _ => hz _
  have iy : Integral (y ∘ (snd : X × Y → _)) := fun _ => hy _
  refine (decouple _ _ (hc.add_right _) ((sep_tap _).add_right _) hr h ?_).trans ?_
  · unfold r mix
    rw [comap_add, Leg.comap_atSite, Leg.comap_power hz,
      add_assoc, add_assoc, ← Leg.tap_atSite, ← Leg.atSite_add, ← Leg.atSite_add,
      latch iz iy (Leg.closed_tap _) ⟨iy,fun _ _ => congrArg y⟩]
  let e := Equiv.prodCongrRight (fun x => σ (z x))
  let A' := A.prod (.atom S Y)
  have iso : A'.IsIso A' e := by
    rintro I ⟨x,v⟩ ⟨x',v'⟩
    simp only [A', Env.prod_rel, Env.atom_rel, e, Equiv.prodCongrRight_apply]
    exact and_congr_right fun h => imp_congr_right fun hl => by rw [ht.mono hl h, EmbeddingLike.apply_eq_iff_eq]
  rw [← Costs.cost_prod _ _ ((hc.add_right _).add_right _) ((sep_tap _).add_right _),
    ← Costs.cost_iso iso (((hc.add_right _).add_right _).prod ((sep_tap _).add_right _))]
  refine FrameLE.cost ?_ _ (sep hr ((sep_tap _).add_right _))
    ((((hc.add_right _).add_right _).prod ((sep_tap _).add_right _)).comap e.injective)
  rw [comap_add, comap_add, comap_comap, comap_comap, show fst ∘ e = fst from rfl]
  simp only [r, comap_add, comap_tap, Function.id_comp, Leg.comap_atSite,
    Leg.comap_power hy, Leg.comap_series hy h0 hm, Leg.comap_series hz h0 hm]
  rw [add_assoc, add_assoc, add_assoc]
  refine FrameLE.add_left ?_ _
  let key u := (z (fst u), snd (e u))
  let y' := y ∘ (snd ∘ e)
  let err := mix - y'
  have recovers u v (h : key u = key v) : snd u = snd v := by
    obtain ⟨hx,hv⟩ := Prod.mk.inj h
    change σ _ _ = σ _ _ at hv
    rwa [hx, EmbeddingLike.apply_eq_iff_eq] at hv
  have err_small : ∀ u, L.av (err u) ≤ exp (-b) := fun _ => hp _ _
  have err_key u v (h : key u = key v) : err u = err v := by
    simp only [err,mix,y',Pi.sub_apply,Function.comp_apply,recovers u v h,
      (Prod.mk.inj h).1,(Prod.mk.inj h).2]
  have wire := wire_power err_key hb err_small d (up h)
  rw [add_left_comm, ← add_assoc (tap L d (z ∘ fst)), ← tap_pair,
    add_left_comm ((Leg.series L (z ∘ fst) pen).atSite _)]
  refine (wire.add_right _).sandwich ?_ le_rfl
  rw [add_assoc]
  refine add_le_add (tap_mono _ _ recovers) ?_
  rw [add_left_comm ((Leg.power L err).atSite _)]
  simp only [← Leg.atSite_add]
  apply Leg.atSite_mono
  refine (translate iz iy h0 hm).trans (add_le_add le_rfl ?_)
  rw [show y ∘ snd - z ∘ fst = err + y' from (sub_add_cancel ..).symm]
  exact Leg.power_add_le (fun u => (err_small u).trans (by simpa using hb.le)) (fun _ => hy _)

end OAI.NumberTheory.Beal.Degree.Penalty
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Degree_Penalty
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.OAI.NumberTheory.Beal.Angle.mass_side _root_.OAI.NumberTheory.Beal.Angle.side_false _root_.OAI.NumberTheory.Beal.Angle.side_true _root_.OAI.NumberTheory.Beal.Cone.PriceAt.scale_int _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.LocalModel.μShape_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_eq_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cap_le_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.cool_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.defect_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.pull_id _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_bot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_inf _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.raw_sup _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_cap _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.scale_defect _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.tap_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.discount _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.fee _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.pull _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.strip _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.off_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.page_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.start_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.tap_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.top_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.weight_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.win_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_discount _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_tap _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.discount_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.fee_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pull_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.pure_strip _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_one _root_.OAI.NumberTheory.Beal.WindowPrice.Test.scale_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.strip_run _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Beal.Degree

open OAI.Combinatorics

open Filter Cone Real

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}

variable (L : LocalModel B p)

private theorem model_av {s : ℝ} (hs : 0 ≤ s) (i) (v) :
    L.lab.av (model L s i v) ≤ 1 :=
  L.lab.int.mul_mem (L.lab.scl_mem_int.mpr hs) (L.lift_av _)

/-- Approximate translation action in the fresh model. -/
private theorem perm {s : ℝ} (hs : 0 ≤ s) (b : ℝ)
    {X : Type} [Finite X] (z : X → B) (hz : ∀ x, L.av (z x) < exp (-s)) :
    ∀ᶠ i in LocalModel.U B, ∃ σ : B → Equiv.Perm (Unit → L.R i),
      ∀ x v, L.av (model L s i v - z x - model L s i (σ (z x) v)) ≤ exp (-b) := by
  let u : B := L.lab.scl s
  have hu : L.av u = exp (-s) := L.lab.av_scl _
  have hzO x : z x / u ∈ L.O := L.mem_O_of_lt (by
    rw [map_div₀, hu, div_lt_one (exp_pos _)]
    exact hz x)
  filter_upwards [eventually_all.mpr (fun x => L.eventually_mem_S (hzO x)),
    L.tendsto_threshold.eventually (ge_mem_nhds (exp_pos (-b)))] with i hi hb
  refine ⟨fun t => Equiv.subRight (fun _ => L.red i (t/u)), fun x v => ?_⟩
  let a := L.lift i (v ())
  let a' := L.lift i (v () - L.red i (z x / u))
  change L.av (u*a - z x - u*a') ≤ _
  rw [show u*a - z x = u * (a - z x/u) by rw [mul_sub, mul_div_cancel₀ _ (L.lab.scl_ne_zero s)],
    ← mul_sub, map_mul]
  refine (mul_le_of_le_one_left (L.av.nonneg _) (L.lab.scl_mem_int.mpr hs)).trans (le_trans ?_ hb)
  rw [← L.red_eq_iff ((L.S i).sub_mem (L.lift_mem _) (hi x)) (L.lift_mem _),
    L.red_sub (L.lift_mem _) (hi x), L.red_lift, L.red_lift]

variable {Ω : Type} {u : Ultrafilter Ω}

omit [Field B] [CharZero B] in
private theorem conclude {c d : Ω → ℝ} {a b : Ω × LocalModel.ι B → ℝ} {t : ℝ}
    (model : Asymptotic.const (flat B u) (-t) ≤ Asymptotic.mk _ a - Asymptotic.mk _ b)
    {err : Ω → ℝ} (he : Tendsto err u (nhds 0))
    (actual : ∀ᶠ ω in u, ∀ᶠ i in LocalModel.U B, c ω + a (ω,i) ≤ d ω + b (ω,i) + err ω) :
    Asymptotic.mk u c ≤ Asymptotic.mk u d + Asymptotic.const u t := by
  rw [show flat B u = tensor u (LocalModel.U B) from rfl] at model
  rw [map_neg, neg_le, neg_sub] at model
  rw [← Asymptotic.outer_le (v := LocalModel.U B), map_add, Asymptotic.outer_const]
  refine le_trans ?_ (add_le_add le_rfl model)
  rw [← add_sub_assoc, le_sub_iff_add_le, ← add_zero (Asymptotic.outer _ _ (Asymptotic.mk u d) + _),
    ← map_zero (Asymptotic.outer u (LocalModel.U B)), ← Asymptotic.mk_eq_zero.mpr he]
  simp only [Asymptotic.outer_mk, ← Asymptotic.mk_add]
  exact Asymptotic.mk_mono ((eventually_tensor ..).mpr actual)

private theorem env (S : Sector) (Y : Type) :
    Env.pi (fun _ : Unit => Env.atom S Y) = Env.atom S (Unit → Y) :=
  Env.ext fun _ _ _ => ⟨fun h e => funext (fun i => h i e), fun h i e => congrFun (h e) i⟩

theorem penaltyTheory [Costs] [Bose] : PenaltyTheory where
  bound {B} _ _ {p} {Ω} u L b rate {X} _ _ A c S Z d h s hd hs pen G ct ok := by
    let t := (h-d)*S.mass/s
    let T : Trial B p Ω Unit Unit := {
      u, L, b, rate
      S _ := S
      d := up d
      h _ := up h
      s _ _ := s
      hs _ _ := hs
      a _ _ := t
      ex _ := exposed u L b S d h rate.1 _ hd hs
    }
    have large := rate.1.eventually (eventually_gt_atTop 0)
    let y (ω : Ω) := model (L ω) (s / b ω)
    let M : Legs Unit Unit L :=
      fun q _ => Leg.series _ (y q.1 q.2) (pen q.1)
    let g (ω : Ω) (_ : Unit) (k : Unit → ℕ) := -pen ω (k ())
    let gmin (q : ℝ × (Unit → ℝ)) := -G (q.1, q.2 ())
    have gain : Asymptotic.const _ (-G (0,t)) ≤ T.cost M - T.cost T.raw := by
      refine le_trans ?_ (T.gain M g (fun _ => gmin) ?_ ?_ ?_)
      · rw [Fintype.sum_unique]
      · intro _
        have f : ContinuousAt (fun q : ℝ × (Unit → ℝ) => (q.1, q.2 ())) (0, fun _ => t) := by fun_prop
        exact (ct.tendsto.comp f).neg
      · apply (eventually_tensor ..).mpr
        filter_upwards [ok,large] with ω hw hb
        obtain ⟨_,_,_,h0,hm,_⟩ := hw
        refine .of_forall fun i _ k => ?_
        simp only [g, neg_neg, Fintype.prod_unique]
        exact (Leg.gen_series (model_av _ (div_nonneg hs.le hb.le) i) h0 hm).mem (k ())
      · filter_upwards [ok,large] with ω hw hb
        obtain ⟨_,_,_,_,hm,hw⟩ := hw
        intro j
        constructor
        · intro k k' h
          simp only [net, Trial.scores, T, Fintype.sum_unique, g]
          exact sub_le_sub (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h _))
            (div_nonneg hs.le hb.le)) (neg_le_neg (hm (h _)))
        · intro d n _
          apply le_trans (neg_le_neg (hw n (d ())))
          rw [← Finset.expect_neg_distrib]
          rw [mean]
          exact (Fintype.expect_equiv (Equiv.piUnique (fun i => WeakComposition n (d i)))
            (fun m : Keys n d => g ω j (parts m 0)) (fun w => -pen ω (w.val 0)) (fun _ => rfl)).ge
    refine conclude gain ((boseCost_tendsto_atTop (dist (up d) (up h))).comp rate.1) ?_
    filter_upwards [ok,large] with ω hw hb
    obtain ⟨hc,ht,hz,h0,hm,_⟩ := hw
    have hs := div_nonneg hs.le hb.le
    filter_upwards [perm (L ω) hs (b ω) (Z ω) hz] with i hi
    obtain ⟨σ,hσ⟩ := hi
    simp only [Trial.raw, plain, Fintype.sum_unique, T, env]
    exact Penalty.transfer _ S hc (fun x => (hz x).le.trans (by simpa using hs)) ht
      (model_av _ hs i) h0 hm hb σ hσ (up d) h

end OAI.NumberTheory.Beal.Degree
end
end

section
-- module Solutions.OAIQ852BL.Beal_Frobenius
attribute [-instance] _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

open NumberField OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Beal

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

theorem frob_spec [IsGalois ℚ K] : ∀ x : 𝓞 K,
    v.abv (frob v x - (x : K) ^ v.resPrime.val) < 1 := by
  -- Similarly to the relative version in Transcendence/Arith/Place/Unramified.lean.
  have : Finite (𝓞 K ⧸ v.asIdeal) := by
    apply Nat.finite_of_card_ne_zero
    change Ideal.absNorm _ ≠ 0
    rw [v.absNorm_eq]
    exact pow_ne_zero _ v.resPrime.property.ne_zero
  let invariant := Algebra.isInvariant_of_isGalois ℤ ℚ K (𝓞 K)
  have : Algebra.IsInvariant ℤ (𝓞 K) Gal(K/ℚ) := ⟨fun b hb =>
    invariant.1 b fun g => by
      apply RingOfIntegers.coe_injective
      exact (algebraMap_galRestrict_apply ℤ g b).trans
        (congrArg (fun z : 𝓞 K => (z : K)) (hb g))⟩
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) v.asIdeal
  suffices ∃ σ : Gal(K/ℚ), ∀ x : 𝓞 K, v.abv (σ x - (x : K) ^ v.resPrime.val) < 1 from
    Classical.epsilon_spec this
  refine ⟨σ, fun x => ?_⟩
  exact (v.abv_lt_one_iff (σ • x - x ^ v.resPrime.val)).mpr (hσ x)

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_BoundedProbes
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.ProbeCalculus
open Cone Filter

namespace BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {I J K : Sector} {X Y Z : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable [∀ i, Finite (Z i)] [∀ i, AddCommGroup (Z i)]
variable {P Q R : BProbe L I X} {F G : BProbe L I Y}
variable {W : World L} {x : W.Val X} {y : W.Val Y}
variable {κ : Type*} {s : Finset κ}

/-! ## Lattice -/

/-! ## Capacity -/

theorem len_raw (P : BProbe L I X) :
    P.raw.len = Asymptotic.const u (I.mass * P.cap) :=
  (scale_cap P).symm

theorem defect_inf (P Q : BProbe L I X) :
    P.defect Q = P.cap - (P ⊓ Q).cap := by
  rw [defect, sub_eq_sub_iff_add_eq_add, cap_modular]

theorem defect_mono {P' Q' : BProbe L I X} (hp : P ≤ P') (hq : Q' ≤ Q) :
    P.defect Q ≤ P'.defect Q' := by
  rw [← scale_le u I, scale_defect, scale_defect]
  exact Probe.defect_mono hp hq

/-! ## Pull -/

/-! ## Ceilings -/

variable {t t' : ℝ}

theorem ceil_finset_sup {p : κ → BProbe L I X} (ht : 0 ≤ t)
    (h : ∀ i ∈ s, (p i).Ceil t) : (s.sup p).Ceil t := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa only [Finset.sup_empty] using (ceil_bot (L := L) (I := I) (X := X) ht)
  rw [Ceil, raw_finset_sup hne]
  exact (Finset.sup'_le_iff hne _).mpr h

/-! ## Cooling down to the floor -/

end BProbe

end OAI.NumberTheory.Beal.ProbeCalculus
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Prism
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section

open NumberField

namespace OAI.NumberTheory.Beal.Jets

variable (p : Nat.Primes) (E : Type) [Field E] [NumberField E]

namespace Prism

variable {p E} (P : Prism p E)

open scoped Classical

lemma ev_coeta_self (i) : P.ev i (P.coeta i) ≠ 0 := by
  rw [coeta, map_prod, Finset.prod_ne_zero_iff]
  intro τ hτ
  refine P.ev_eta_ne fun h => (Finset.mem_erase.mp hτ).1 ?_
  exact (congrArg Prod.snd h).symm

lemma ev_coeta_other {σ τ : E →+* ℂ_[p]} (h : σ ≠ τ) (s) :
    P.ev (s, σ) (P.coeta (s, τ)) = 0 := by
  rw [P.ker]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)

/-- A Bézout certificate up to Teichmüller loss, for recombining jets. -/
lemma bezout (s : ℕ) (c : P.R) (hc : ∀ σ, P.ev (s, σ) c ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    ∃ z b : P.R, P.isTeich z ∧ z ≠ 0 ∧
      P.xi s ^ n ∣ z - ∑ σ, P.coeta (s, σ) ^ n * c * b := by
  let x := ∑ σ, P.coeta (s, σ) ^ n * c
  have hx σ : P.ev (s, σ) x ≠ 0 := by
    unfold x
    rw [map_sum, Finset.sum_eq_single_of_mem σ (Finset.mem_univ _)]
    · rw [map_mul, map_pow]
      exact mul_ne_zero (pow_ne_zero _ (P.ev_coeta_self _)) (hc _)
    · rintro τ _ h
      rw [map_mul, map_pow, P.ev_coeta_other (Ne.symm h), zero_pow hn, zero_mul]
  obtain ⟨z, b, hz, hnz, _, hd⟩ := P.common_teich Finset.univ (fun σ => (s, σ)) n x (fun σ _ => hx σ)
  refine ⟨z, b, hz, hnz, ?_⟩
  rw [P.xi_eq_prod, ← Finset.sum_mul]
  exact hd

end Prism
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Jet
attribute [-instance] _root_.OAI.NumberTheory.Beal.Jets.Strip.instDistribLattice _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

namespace Frame

variable [NumberField K] {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {m j : ℕ} {s : Slot p K} {f g : Strip b} {t : ℝ}

/-! ## Blocks -/

theorem block_one_le_two (m : ℕ) (g : Strip b) : T.block I m 1 g ≤ T.block I m 2 g :=
  T.C.star_anti (T.stable_F I g) (pow_dvd_pow _ (by omega))

theorem kill_block (hm : m ≤ b.shifts) (hj : j ≤ 2) (g : Strip b) :
    T.C.star (P.xi m ^ j) (T.block I m j g) = ⊥ := by
  rw [T.block_eq_ker I hm hj, Coeff.kill_ker]

/-! ## Jets -/

end Frame
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Aligned
attribute [-instance] _root_.OAI.NumberTheory.Beal.Jets.Strip.instDistribLattice _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

variable [NumberField K] {b : Budget p} {P : Prism p K}
variable (T : Frame L P b) (I : Sector)
variable {m j : ℕ} {s : Slot p K} {f g : Strip b} {t : ℝ}
variable {D : Band} {α : Type*}

variable {S : Finset α} {σ : α → Slot p K} {a : P.R}

namespace Frame

variable [LinearOrder α]

/-- Joint capacity including scalar pull. -/
theorem cap_star_joint (hs : ∀ i ∈ S, (σ i).1 ≤ b.shifts) (inj : Set.InjOn σ S)
    (hj₀ : 1 ≤ j) (hj : j ≤ 2) (ha : ∀ i ∈ S, P.ev (σ i) a ≠ 0)
    (hg : g.High D ((j:ℝ)^2 * P.contacts S σ + P.charge j S σ a)) :
    (T.C.star a (T.joint I j S σ g)).cap =
      j * (S.card * g.area) - D.width * ((j:ℝ)^2 * P.contacts S σ + P.charge j S σ a) := by
  have pos := mul_nonneg (sq_nonneg (j:ℝ)) (P.contacts_nonneg S σ)
  rw [Coeff.cap_star, T.loss_joint_of I hs hj₀ hj pos
    (fun _ => T.cap_joint I hs inj hj₀ hj) ha hg, T.cap_joint I hs inj hj₀ hj
      (hg.mono (le_add_of_nonneg_right (P.charge_nonneg ..))),
    mul_add, sub_add_eq_sub_sub]

end Frame
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Gate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

namespace ProbeCalculus.World

variable {c : Cut} {W : World L}

section
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q : BProbe L c.J X} {F : BProbe L c.J Y}
variable {x x' : W.Val X}

theorem supplies_finset_sup {α : Type*} {S : Finset α} {p : α → BProbe L c.J X}
    (hx : W.Supplies c ⊥ x) :
    W.Supplies c (S.sup p) x ↔ ∀ i ∈ S, W.Supplies c (p i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hx]
  | insert _ _ _ ih => rw [Finset.sup_insert, supplies_sup, ih, Finset.forall_mem_insert]

end

end ProbeCalculus.World

end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_Laws
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable {Z : ScaledModel v κ} [WindowLaws Z] {W : World Z.series}
variable {I J : Sector} {c : Cut} {S T V : Shape}
variable {a b t : ℝ} {f g h : ℝ → ℝ}

lemma view_sup (hf : Radial a f) (hg : Radial a g) :
    Z.view c S a f ⊔ Z.view c S a g = Z.view c S a (fun r => max (f r) (g r)) := by
  unfold view
  rw [← Probe.focus_sup _ _ _ c.le, win_sup hf hg]

/-! ## Capacity and defect -/

end OAI.NumberTheory.Beal.ScaledModel
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_ScaledModel_ProfileClosure
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.supplies_full _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal
open NumberField OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
open Filter

namespace ScaledModel.RealizesProfile
variable {L} {W : World L.series} {c : Cut}
variable {x y : W.Val (fun _ => 𝓞 K)} {f g : ℝ → ℝ}

variable [WindowLaws L]

theorem sup (hxf : L.RealizesProfile W c f x) (hxg : L.RealizesProfile W c g x)
    (hf : Radial 0 f) (hg : Radial 0 g) :
    L.RealizesProfile W c (fun r => max (f r) (g r)) x :=
  ⟨hxf.typed, hxf.floor, by rw [← view_sup hf hg]; exact World.has_sup.mpr ⟨hxf.has, hxg.has⟩⟩

/-- Piece together windows. -/
theorem of_cover {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ}
    (hx : ∀ i ∈ s, L.RealizesProfile W c (f i) x)
    (hf : ∀ i ∈ s, Radial 0 (f i)) (hg : Radial 0 g)
    (h : ∀ r, 0 < r → ∃ i ∈ s, g r ≤ f i r) : L.RealizesProfile W c g x := by
  suffices ∃ f', Radial 0 f' ∧ L.RealizesProfile W c f' x ∧ ∀ i ∈ s, ∀ r, f i r ≤ f' r by
    obtain ⟨f', hf', hx', h'⟩ := this
    refine hx'.mono hf' hg fun r hr => ?_
    obtain ⟨i, hi, hi'⟩ := h r hr
    exact hi'.trans (h' i hi r)
  have hs : s.Nonempty := (h _ one_pos).imp fun _ hi => hi.1
  clear h
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    exact ⟨_, hf i (by simp), hx i (by simp), by simp⟩
  | cons i s _ _ ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at hf hx ⊢
    obtain ⟨f', hf', hx', h'⟩ := ih hx.2 hf.2
    exact ⟨_, hf.1.sup hf', hx.1.sup hx' hf.1 hf', fun _ => le_max_left ..,
      fun _ hj r => le_max_of_le_right (h' _ hj r)⟩

end ScaledModel.RealizesProfile
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Bridge
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.Jets.Strip.instDistribLattice _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

/-! ## Choosing the budget -/

theorem exists_budget (p : Nat.Primes) (E : ℝ) (s n : ℕ) :
    ∃ b : Budget p, E ≤ b.energy ∧ s ≤ b.shifts ∧ n ≤ b.n := by
  obtain ⟨d, hd⟩ := exists_nat_gt ((p.val:ℝ)^s * max E 1 / Real.log p.val)
  let m := p.val^d * d.factorial
  have hm : 0 < m := mul_pos (pow_pos p.prop.pos d) (Nat.factorial_pos d)
  let l := 4+n+d
  have hl : l ≤ m*l := Nat.le_mul_of_pos_left l hm
  rw [div_lt_iff₀ (log_prime_pos p)] at hd
  refine ⟨⟨max E 1, lt_max_of_lt_right one_pos, s, m*l, ?_,
    d, ?_, hd.le, dvd_mul_right _ l⟩, le_max_left .., le_rfl, ?_⟩
  all_goals exact le_trans (by dsimp [l]; omega) hl

theorem available (h : Available v P) (L : ScaledModel v κ) (hk : 0 < κ)
    (E : ℝ) (s n : ℕ) :
    ∃ (b : Budget v.resPrime) (T : Frame L.series P b),
      Ready T ∧ E ≤ b.energy ∧ s ≤ b.shifts ∧ n ≤ b.n := by
  obtain ⟨b, he, hs, hn⟩ := exists_budget v.resPrime E s n
  obtain ⟨T, r⟩ := h L hk b
  exact ⟨b, T, ⟨hk, r⟩, he, hs, hn⟩

/-! ## Embeddings -/

theorem emb_surj (v : FinPlace K) [IsGalois ℚ K] : Function.Surjective (emb v) := by
  refine (Fintype.bijective_iff_injective_and_card (emb v)).mpr ⟨emb_inj v, ?_⟩ |>.surjective
  rw [Embeddings.card, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

/-! ## Global values -/

variable {c : Cut} {A : BProbe L.series c.J T.X}

/-! ## Shifted frequencies -/

namespace Ready

variable (h : Ready T)
variable {m : ℕ} {τ : Gal(K/ℚ)} {g : Strip b} {f : ℝ → ℝ}
include h

variable [Profiles]

theorem realizesProfile (hm : m ≤ b.shifts) (ht : W.Typed c.I x) (hf : W.At 0 x)
    (hx : W.Supplies c (T.jet c.J (m,emb v τ) 1 g) (T.push W x))
    (hw : Window 0 f) (le : ∀ r, 0 < r → f (freq v κ m * r) ≤ g r) :
    L.RealizesProfile W c f (τ⁻¹ • x) := by
  refine ((h.iff_realizesProfile hm ht hf).mp hx).mono
    (scaled_win h.pos m g).toRadial hw.toRadial ?_
  intro r hr
  refine le_trans ?_ (le _ (div_pos hr (freq_pos h.pos)))
  rw [mul_div_cancel₀ _ (freq_pos h.pos).ne']

end Ready
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Spectral_Basic
attribute [-instance] _root_.OAI.NumberTheory.Beal.ScaledModel.countablyIncomplete _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.red_emb _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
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

namespace Flag

private theorem abv_int_mul_le (v : FinPlace K) (x : K) (i : ℤ) :
    v.abv (x * i) ≤ v.abv x := by
  rw [map_mul]
  exact mul_le_of_le_one_right (v.abv.nonneg _) (v.isNonarchimedean.apply_intCast_le_one)

theorem abv_pivot_le (F : Flag) (v : FinPlace K) (z : Fin 2 → K) :
    v.abv (F.pivot z) ≤ max (v.abv (z 0)) (v.abv (z 1)) := by
  rw [pivot, sub_eq_add_neg]
  apply (v.isNonarchimedean _ _).trans
  rw [v.abv.map_neg]
  exact max_le_max (abv_int_mul_le ..) (abv_int_mul_le ..)

theorem abv_cross_le (F : Flag) (v : FinPlace K) (z : Fin 2 → K) :
    v.abv (F.cross z) ≤ max (v.abv (z 0)) (v.abv (z 1)) := by
  rw [cross, sub_eq_add_neg, max_comm]
  apply (v.isNonarchimedean _ _).trans
  rw [v.abv.map_neg, mul_comm _ (z 0), mul_comm _ (z 1)]
  exact max_le_max (abv_int_mul_le ..) (abv_int_mul_le ..)

theorem max_abv_eq (F : Flag) (v : FinPlace K) (z : Fin 2 → K) :
    max (v.abv (z 0)) (v.abv (z 1)) = max (v.abv (F.pivot z)) (v.abv (F.cross z)) := by
  have h (i : Fin 2) : v.abv (z i) ≤ max (v.abv (F.pivot z)) (v.abv (F.cross z)) := by
    rw [F.coords z i]
    exact (v.isNonarchimedean _ _).trans (max_le_max (abv_int_mul_le ..) (abv_int_mul_le ..))
  exact le_antisymm (max_le (h 0) (h 1)) (max_le (F.abv_pivot_le ..) (F.abv_cross_le ..))

variable {F : Flag} {v : FinPlace K} {z : Fin 2 → K}

private theorem vBound_iff {p : Nat.Primes} {E : Type*} [Norm E] {x : E} {e : ℝ} :
    VBound p.val x (e / log p.val) ↔ ‖x‖ ≤ exp (-e) := by
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  rw [VBound, Real.rpow_def_of_pos (zero_lt_one.trans hp), mul_neg,
    mul_div_cancel₀ _ (log_pos hp).ne']

theorem Fits.abv_slope (h : F.Fits v z) : v.abv (F.slope z) ≤ exp (-F.c) := by
  rw [← v.norm_embedding]
  exact (vBound_iff (p := v.resPrime)).mp h.2.val

theorem Fits.der_slope (h : F.Fits v z) (j : Jet v.resPrime.val) :
    ‖j.D (v.embedding (F.slope z))‖ ≤ exp (-F.d) :=
  (vBound_iff (p := v.resPrime)).mp (h.2.der _)

theorem Fits.abv_cross (h : F.Fits v z) :
    v.abv (F.cross z) ≤ exp (-F.c) * v.abv (F.pivot z) :=
  (div_le_iff₀ (v.abv.pos h.1)).mp (by simpa [slope] using h.abv_slope)

theorem Fits.delta_eq (h : F.Fits v z) : delta v z = -log (v.abv (F.pivot z)) := by
  rw [delta, F.max_abv_eq, max_eq_left]
  exact h.abv_cross.trans (mul_le_of_le_one_left (v.abv.nonneg _)
    (exp_le_one_iff.mpr (neg_nonpos.mpr F.c_nonneg)))

end Flag

end OAI.NumberTheory.Beal.Spectral
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Folding
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

open Filter MeasureTheory Spectral Profile

variable {p : Nat.Primes} {I D : Band} {m : ℕ} {r : ℝ}

namespace Fold

private theorem small (h : I.hi ≤ p.val * I.lo) : Nonempty (Fold p I) := by
  have le : I ≤ base p I := Band.le_iff.mpr ⟨le_rfl, h⟩
  have iff {r} (hr : r ∈ base p I) (m) : factor p m * r ∈ I ↔ m = 0 ∧ r ∈ I := by
    cases m with
    | zero => simp [factor]
    | succ m =>
      simp
      have low : (p.val : ℝ) ≤ factor p (m+1) :=
        le_self_pow₀ (prime_gt _).le (by simp)
      exact fun he => he.2.not_ge (h.trans (mul_le_mul low hr.1 I.pos.le (factor_pos ..).le))
  rcases h.eq_or_lt with h' | h'
  · have ge : base p I ≤ I := Band.le_iff.mpr ⟨le_rfl, h'.ge⟩
    exact ⟨⟨{I}, by simpa, fun _ hr => ⟨I, by simp, ge hr⟩, by simp, fun _ => {0}, by
      simp only [Finset.mem_singleton, forall_eq]
      intro r hr m
      rw [iff (le hr), and_iff_left hr]⟩⟩
  classical
  let J : Band := ⟨I.hi, _, I.hi_pos, h'⟩
  have sub : J ≤ base p I := Band.le_iff.mpr ⟨I.lt.le, le_rfl⟩
  have dis : Disjoint (I : Set ℝ) (J : Set ℝ) :=
    Set.disjoint_left.mpr fun _ hi hj => hi.2.not_ge hj.1
  have ne : J ≠ I := fun he => I.lt.ne' (congrArg Band.lo he)
  refine ⟨⟨{I, J}, by simp [le, sub], ?_, ?_, (fun D => if D = I then {0} else ∅), ?_⟩⟩
  · intro r hr
    rcases lt_or_ge r I.hi with hl | hl
    · exact ⟨I, by simp, hr.1, hl⟩
    · exact ⟨J, by simp, hl, hr.2⟩
  · simp [Set.pairwiseDisjoint_insert, dis]
  · simp
    exact ⟨fun r hr m => by rw [iff (le hr), and_iff_left hr],
      fun r hr m => by
        simp [iff (sub hr), show r ∉ I from Set.disjoint_right.mp dis hr, ne]⟩

theorem exists_fold (p : Nat.Primes) (I : Band) : Nonempty (Fold p I) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (I.hi / I.lo) (prime_gt p)
  rw [div_lt_iff₀ I.pos] at hn
  induction n generalizing I with
  | zero =>
    rw [pow_zero, one_mul] at hn
    exact (lt_asymm I.lt hn).elim
  | succ n ih =>
    rcases le_or_gt I.hi (p.val * I.lo) with h | h
    · exact small h
    have hp := zero_lt_one.trans (prime_gt p)
    let J : Band := ⟨I.lo, I.hi / p.val, I.pos, (lt_div_iff₀' hp).mpr h⟩
    obtain ⟨F⟩ := ih J ((div_lt_iff₀' hp).mpr (by rwa [pow_succ', mul_assoc] at hn))
    refine ⟨⟨_, F.sub, F.cover, F.disjoint, fun D => insert 0 ((F.shifts D).image Nat.succ), ?_⟩⟩
    intro D hd r hr m
    have he : r ∈ I := (F.sub D hd hr).imp_right (fun he => he.trans h)
    have low m : I.lo ≤ factor p m * r :=
      he.1.trans (le_mul_of_one_le_left (D.mem_pos hr).le (one_le_pow₀ (prime_gt p).le))
    cases m with
    | zero => simp [factor, he]
    | succ m =>
      simp
      rw [← F.iff_mem D hd r hr, Band.mem_iff, and_iff_right (low _), Band.mem_iff,
        and_iff_right (show J.lo ≤ _ from low _)]
      unfold factor
      rw [pow_succ', mul_assoc, ← lt_div_iff₀' hp]

variable (F : Fold p I)

theorem tile_le (hd : D ∈ F.parts) (hm : m ∈ F.shifts D) :
    tile p D m ≤ I := by
  intro r hr
  change r ∈ tile p D m at hr
  rw [tile, Band.mem_scale] at hr
  have := (F.iff_mem D hd _ hr m).mpr hm
  rwa [mul_div_cancel₀ _ (factor_pos ..).ne'] at this

theorem tile_cover (hr : r ∈ I) :
    ∃ D ∈ F.parts, ∃ m ∈ F.shifts D, r ∈ tile p D m := by
  obtain ⟨m, h, h'⟩ := exists_nat_pow_near ((one_le_div I.pos).mpr hr.1) (prime_gt p)
  have hp := factor_pos p m
  have he : r / factor p m ∈ base p I := by
    rw [le_div_iff₀ I.pos] at h
    rw [div_lt_iff₀ I.pos, pow_succ, mul_assoc] at h'
    exact ⟨(le_div_iff₀' hp).mpr h, (div_lt_iff₀' hp).mpr h'⟩
  obtain ⟨D, hd, hx⟩ := F.cover _ he
  refine ⟨D, hd, m, (F.iff_mem D hd _ hx m).mp ?_, (Band.mem_scale ..).mpr hx⟩
  rwa [mul_div_cancel₀ _ hp.ne']

theorem tile_unique {E : Band} {n : ℕ} (hd : D ∈ F.parts) (he : E ∈ F.parts)
    (h : r ∈ tile p D m) (k : r ∈ tile p E n) : D = E ∧ m = n := by
  rw [tile, Band.mem_scale] at h k
  have aux {m n} (x : r / factor p m ∈ base p I) (y : r / factor p n ∈ base p I) :
      n ≤ m := by
    by_contra! hl
    apply (div_lt_iff₀' (factor_pos ..)).mp x.2 |>.not_ge
    refine le_trans ?_ ((le_div_iff₀' (factor_pos ..)).mp y.1)
    change p.val ^ m * ((p.val : ℝ) * I.lo) ≤ p.val ^ n * I.lo
    rw [← mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (prime_gt p).le hl) I.pos.le
  have x := F.sub D hd h
  have y := F.sub E he k
  obtain rfl := (aux y x).antisymm (aux x y)
  exact ⟨by_contra fun hn => Set.disjoint_left.mp (F.disjoint hd he hn) h k, rfl⟩

theorem sum_integral {f : ℝ → ℝ} (h : ∀ D : Band, IntegrableOn f D logHaar) :
    ∑ D ∈ F.parts, ∑ m ∈ F.shifts D, ∫ r in tile p D m, f r ∂logHaar =
      ∫ r in I, f r ∂logHaar := by
  have e : (I : Set ℝ) = ⋃ i ∈ F.parts.sigma F.shifts, (tile p i.1 i.2 : Set ℝ) := by
    ext r
    rw [Set.mem_iUnion₂]
    constructor
    · intro hr
      obtain ⟨D, hd, m, hm, hx⟩ := F.tile_cover hr
      exact ⟨⟨D, m⟩, Finset.mem_sigma.mpr ⟨hd, hm⟩, hx⟩
    · rintro ⟨i, hi, hx⟩
      obtain ⟨hd, hm⟩ := Finset.mem_sigma.mp hi
      exact F.tile_le hd hm hx
  rw [Finset.sum_sigma', e, integral_biUnion_finset _ (fun _ _ => Band.measurableSet _) ?_
      (fun _ _ => h _)]
  rintro ⟨D, m⟩ hi ⟨E, n⟩ hj hn
  refine Set.disjoint_left.mpr fun r x y => hn ?_
  have he : D = E ∧ m = n :=
    F.tile_unique (Finset.mem_sigma.mp hi).1 (Finset.mem_sigma.mp hj).1 x y
  rw [he.1, he.2]

theorem sum_len :
    ∑ D ∈ F.parts, ∑ m ∈ F.shifts D, (tile p D m).len = I.len := by
  simpa only [setIntegral_const, Band.logHaar_real, smul_eq_mul, mul_one] using
    F.sum_integral (f := fun _ => 1) (fun D => integrableOn_const D.logHaar_lt_top.ne)

theorem sum_len' :
    ∑ D ∈ F.parts, (F.shifts D).card * D.len = I.len := by
  simpa [tile] using F.sum_len

theorem sum_width :
    ∑ D ∈ F.parts, ∑ m ∈ F.shifts D, (tile p D m).width = I.width := by
  simpa only [Band.integral_inv] using F.sum_integral Band.integrable_inv

end Fold

theorem density_integrable (f : Flag) (D : Band) : IntegrableOn (density f) D logHaar := by
  have c (x : ℝ) : IntegrableOn (fun _ => x) D logHaar :=
    integrableOn_const D.logHaar_lt_top.ne
  unfold density
  simp only [div_eq_mul_inv]
  exact (c _).inf (((D.integrable_inv.const_mul _).sub (c _)).inf (D.integrable_inv.const_mul _))

theorem Fold.sum_psi (F : Fold p I) (f : Flag) :
    ∑ D ∈ F.parts, ∑ m ∈ F.shifts D, f.psi (tile p D m) = f.psi I :=
  F.sum_integral (density_integrable f)

theorem psi_scale (f : Flag) (D : Band) {q : ℝ} (hq : 0 < q) :
    f.psi (D.scale q hq) = ∫ r in D, density f (q*r) ∂logHaar := by
  change (∫ r in D.scale q hq, density f r ∂logHaar) = _
  conv_lhs => rw [← (logHaar_mul hq).map_eq, (mul_me hq).setIntegral_map]
  rw [show (fun r => q * r) ⁻¹' (D.scale q hq : Set ℝ) = D
    from Set.ext fun _ => D.mul_mem_scale ..]

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Clear
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Fontaine.D_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.atShift_ξ _root_.OAI.NumberTheory.Beal.Jets.Fontaine.bracket_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_const _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_incl _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_xi _root_.OAI.NumberTheory.Beal.Jets.Fontaine.frob_br _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_dual _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_jet _root_.OAI.NumberTheory.Beal.Jets.Fontaine.snd_dual_param _root_.OAI.NumberTheory.Beal.Jets.Fontaine.θ_param _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.Prism.contacts_empty _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}

namespace Clearing
open Real

private theorem row (s : Input K) (v : FinPlace K) (P : Prism v.resPrime K) :
    ∃ r x : ℂ_[v.resPrime], r ≠ 0 ∧ ‖r‖ ≤ 1 ∧ -log ‖r‖ = s.δ v ∧
      ‖x‖ ≤ exp (-(s.flag v).c) ∧ ‖P.D x‖ ≤ exp (-(s.flag v).d) ∧
      (∀ τ, emb v τ (hot s v τ) = r) ∧
      ∀ τ, emb v τ (cold s v τ) = r*x := by
  let y : Fin 2 → K := fun i => s.x i
  let f := s.flag v
  let e := emb v 1
  have norm_e (x : K) : ‖e x‖ = v.abv x := by simp [e, emb_apply]
  have ne : f.pivot y ≠ 0 := (s.fits v).1
  have k (τ) (i) : emb v τ (s.L (s.slot τ) i) = e (y i) := by
    rw [s.slot_eq]
    simp [emb_apply, e, y]
  refine ⟨e (f.pivot y), e (f.slope y), (map_ne_zero e).mpr ne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_e]; exact (f.abv_pivot_le ..).trans
      (max_le (v.abv_le_one _) (v.abv_le_one _))
  · rw [norm_e]; exact (s.fits v).delta_eq.symm
  · rw [norm_e]; exact (s.fits v).abv_slope
  · exact (s.fits v).der_slope (derivation P)
  · intro τ
    simp [hot, Flag.pivot, k, f]
  · intro τ
    rw [← map_mul, Flag.slope, mul_div_cancel₀ _ ne]
    simp [cold, Flag.cross, k, f]

private theorem atLeast {p : Nat.Primes} (P : Prism p K) {t : P.R} (ht : P.isTeich t)
    (m : ℕ) (σ : K →+* ℂ_[p]) {c : ℝ} (h : ‖P.ev (m,σ) t‖ ≤ exp (-c)) :
    P.AtLeast t (c / factor p m) := by
  refine ⟨ht, fun hn i => ?_⟩
  rw [P.teich_w ht i (m,σ)]
  have he := Real.log_le_log (norm_pos_iff.mpr (P.teich_ne ht hn _)) h
  rw [log_exp, ← neg_le_neg_iff, neg_neg] at he
  exact div_le_div_of_nonneg_right he (factor_pos ..).le

theorem exists_clearing (s : Input K) (v : FinPlace K) (P : Prism v.resPrime K) (m : ℕ) :
    Nonempty (Clearing s v P m) := by
  obtain ⟨r, x, nr, hr, wr, hx, hdx, er, ex⟩ := row s v P
  have hx' : ‖x‖ ≤ 1 := hx.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (s.flag v).c_nonneg))
  obtain ⟨y, hp, hy⟩ := NormedField.exists_norm_lt ℂ_[v.resPrime]
    (lt_min (exp_pos (s.flag v).d) (one_div_pos.mpr (show 0 < 1 + ‖P.D r‖ from by positivity)))
  have ⟨hys, hyr⟩ := le_min_iff.mp hy.le
  let Z := -log ‖y‖
  have hy' : ‖y‖ ≤ 1 := hyr.trans (div_le_self zero_le_one (by simp))
  have ey : ‖y‖ = exp (-Z) := by rw [show -Z = log ‖y‖ from neg_neg _, exp_log hp]
  rw [ey, exp_le_exp] at hys
  have shift : 0 ≤ Z + (s.flag v).d := by linarith only [hys]
  have sm {a : ℂ_[v.resPrime]} {c : ℝ} (ha : ‖a‖ ≤ exp (-c)) :
      ‖y*a‖ ≤ exp (-(Z+c)) := by
    rw [norm_mul, neg_add, exp_add, ← ey]
    exact mul_le_mul_of_nonneg_left ha hp.le
  have hxy : ‖y * P.D x‖ ≤ 1 :=
    (sm hdx).trans (exp_le_one_iff.mpr (neg_nonpos.mpr shift))
  have hry : ‖y * P.D r‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hp.le).trans
      ((le_div_iff₀ (by positivity)).mp hyr)
  let z := P.teich m y
  have ez σ : P.ev (m,σ) z = y := P.ev_teich _ _ _ hy'
  let a := z * P.teich m r + P.xi m * P.teich m (y * P.D r)
  have ea σ : P.ev (m,σ) a = y*r := by
    have e : P.ev (m,σ) (P.xi m) = 0 := (P.ker ..).mpr (P.eta_dvd_xi _)
    unfold a
    rw [map_add, map_mul, map_mul, ez, P.ev_teich _ _ _ hr, e, zero_mul, add_zero]
  have dv τ : P.eta (branch v m τ)^2 ∣ z * P.of (hot s v τ) - a := by
    have he : emb v τ (hot s v τ) = emb v τ (1 : 𝓞 K) * r := by simp [er]
    have := P.clear (branch v m τ) 1 _ r y hr hy' hry he
    rw [map_one, one_mul] at this
    exact this
  let t₀ := z * P.teich m x
  let t₁ := P.teich m (y * P.D x)
  let σ := emb v 1
  have ny := norm_pos_iff.mp hp
  have tz := P.isTeich_teich m y
  refine ⟨⟨Z, neg_nonneg.mpr (log_nonpos hp.le hy'), shift, a,
    fun ρ => by rw [ea]; exact mul_ne_zero ny nr, ?_, z, tz, ?_, ?_, t₀, t₁, ?_, ?_, ?_, ?_⟩⟩
  · intro ρ
    rw [Prism.w, ea, norm_mul, log_mul hp.ne' (norm_ne_zero_iff.mpr nr), neg_add, wr]
    rfl
  · intro h0; exact ny (by rw [← ez σ, h0, map_zero])
  · intro i
    rw [P.teich_w tz i (m,σ), Prism.w, ez]
    rfl
  · refine atLeast _ (P.teich_mul tz (P.isTeich_teich ..)) m σ ?_
    rw [map_mul, ez, P.ev_teich _ _ _ hx']
    exact sm hx
  · refine atLeast _ (P.isTeich_teich ..) m σ ?_
    rw [P.ev_teich _ _ _ hxy]
    exact sm hdx
  · intro τ
    rw [sq z, mul_assoc, mul_comm a, ← mul_sub]
    exact dvd_mul_of_dvd_right (dv τ) _
  · intro τ
    let t := t₀ + P.xi m * t₁
    have h : P.eta (branch v m τ)^2 ∣ z * P.of (cold s v τ) - P.of (hot s v τ) * t :=
      P.clear _ _ _ x y hx' hy' hxy ((ex τ).trans (by rw [← er τ]; rfl))
    have := dvd_add (dvd_mul_of_dvd_right h z) (dvd_mul_of_dvd_left (dv τ) t)
    rw [mul_sub, sub_mul, mul_assoc z (P.of (hot s v τ)), sub_add_sub_cancel,
      ← mul_assoc, ← sq] at this
    exact this

end Clearing
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Requests
attribute [-instance] _root_.OAI.NumberTheory.Beal.Jets.Strip.instDistribLattice _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

variable {q t l u : ℝ} {D : Band} {a : Angle}

namespace Strip

section
variable {p : Nat.Primes} {b : Budget p} {g f f' : Strip b}

theorem Wants.le (h : g.Wants q D t) (r : ℝ) (hr : 0 < r) : g r ≤ D.up 0 t (q*r) := by
  by_cases hd : q*r ∈ D
  · rw [D.up_of_mem _ _ hd]
    exact (h.1 r hr).trans (le_max_right ..)
  · rw [h.2 r hr hd, D.up_of_notMem _ _ hd]

end
end Strip

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Frobenius
attribute [-instance] _root_.OAI.NumberTheory.Beal.Jets.Strip.instDistribLattice _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.Tree.Frame.slots_erase _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.Fontaine.D_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.atShift_ξ _root_.OAI.NumberTheory.Beal.Jets.Fontaine.bracket_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_const _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_incl _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_xi _root_.OAI.NumberTheory.Beal.Jets.Fontaine.frob_br _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_dual _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_jet _root_.OAI.NumberTheory.Beal.Jets.Fontaine.snd_dual_param _root_.OAI.NumberTheory.Beal.Jets.Fontaine.θ_param _root_.OAI.NumberTheory.Beal.Jets.Prism.contacts_empty _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.Packet.markers_zero _root_.OAI.NumberTheory.Beal.Packet.scale_marker _root_.OAI.NumberTheory.Beal.Packet.scale_markers _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

variable {c : Cut} {f : ℝ → ℝ}

theorem supply_of_cool {A B : BProbe L.series c.J T.X} {t : ℝ}
    (ht : 0 ≤ t) (basal : W.HasTapMod c t 0 x)
    (hx : W.Supplies c B (T.push W x)) (hle : A.cool t ≤ B.cool t) :
    W.Supplies c A (T.push W x) := by
  have h : A.raw ⊔ Probe.tap (up t) ≤ B.raw ⊔ Probe.tap (up t) := by
    rw [← shift_cool A ht, ← shift_cool B ht, Probe.shift_le_shift_iff]
    exact hle
  refine World.Has.mono ?_ (Probe.focus_mono c.le (le_sup_left.trans h))
  rw [Probe.focus_sup _ _ _ c.le, World.has_sup]
  exact ⟨hx, basal.send_exact (fun i => (T.global i).toAddMonoidHom)⟩

theorem frame_one (av : Available v P) (L : ScaledModel v κ) (hk : 0 < κ) (hf : Window 0 f) :
    ∃ (b : Budget v.resPrime) (T : Frame L.series P b) (g : Strip b),
      Ready T ∧ 1 ≤ b.shifts ∧ ∀ r, 0 < r → g r = f (freq v κ 1 * r) := by
  have w := hf.dilate (freq_pos (v := v) (m := 1) hk)
  obtain ⟨M, hM⟩ := w.bdd
  obtain ⟨_, u, hp, hu, high⟩ := w.band.compactRange
  obtain ⟨b, T, hr, he, hs, _⟩ := available av L hk (u*M) 1 0
  refine ⟨b, T, Strip.clip b _ w, hr, hs, fun r h => Strip.clip_of_low h ?_⟩
  by_cases hn : f (freq v κ 1 * r) = 0
  · rw [hn, mul_zero]
    exact b.pos.le
  exact (mul_le_mul (high ⟨h, hn⟩).2 (hM _ h) (w.le h) (hp.trans hu).le).trans he

theorem freq_step (v : FinPlace K) (κ r : ℝ) :
    v.resPrime.val * (freq v κ 0 * r) = freq v κ 1 * r := by
  simp only [freq, pow_one]
  ring

theorem step_threshold {r d C : ℝ} (hk : 0 < κ)
    (h : freq v κ 1 * r * d ≤ κ * C) : r * d ≤ C / v.resPrime.val := by
  rw [le_div_iff₀' (one_pos.trans (prime_gt _))]
  apply le_of_mul_le_mul_left _ hk
  rwa [freq, pow_one, mul_assoc, mul_assoc] at h

variable [IsGalois ℚ K]

theorem twist_spec (v : FinPlace K) (τ : Gal(K/ℚ)) (x : 𝓞 K) :
    ‖emb v (twist v τ) x - emb v τ x ^ v.resPrime.val‖ < 1 := by
  let y := τ⁻¹ • x
  let z := (frob v) y - (y:K)^v.resPrime.val
  have he : emb v (twist v τ) x - emb v τ x ^ v.resPrime.val = emb v 1 z := by
    rw [map_sub, map_pow]
    simp [twist, y, emb_apply]
    rfl
  rw [he, emb_norm, inv_one, AlgEquiv.one_apply]
  exact frob_spec v y

namespace Frame

variable (T)

/-- Contact with the next-shift slot moves its first jet inside
this slot's j-jet, under a j-fold energy bound. -/
theorem jet_twist (hu : v.abv (discr K) = 1) (hs : 1 ≤ b.shifts)
    (I : Sector) (τ : Gal(K/ℚ)) {j : ℕ} (hj : j ≤ 2) {g : Strip b}
    (low : g.Low (j * threshold v.resPrime 1)) :
    T.jet I (1,emb v (twist v τ)) 1 g ≤ T.jet I (0,emb v τ) j g := by
  let s : Slot v.resPrime K := (1,emb v (twist v τ))
  let t : Slot v.resPrime K := (0,emb v τ)
  have hw : P.w s (P.eta t) = threshold v.resPrime 1 := by
    have he : ‖P.ev s (P.eta t)‖ = ‖(v.resPrime.val : ℂ_[v.resPrime])‖ :=
      P.contact_frob ((discr_norm v).trans hu) 0 _ _ (twist_spec v τ)
    rw [Prism.w, he, cp_norm_p, Real.log_inv, neg_neg]
    rfl
  have hn : P.ev s (P.eta t ^ j) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (P.ev_eta_ne (by simp [s, t]))
  change T.jet I s 1 g ≤ T.jet I t j g
  rw [T.jet_eq_ker I (s := t) (Nat.zero_le _) hj]
  refine T.C.le_ker.mpr ⟨T.jet_le _ _ _ _, ?_⟩
  rw [T.one_scalar I (s := s) hs hn, P.w_pow, hw, Strip.tilt_eq_bot low, jet_bot]

end Frame

variable [Profiles]

omit [IsGalois ℚ K] in
theorem Ready.realizesProfile_iff (h : Ready T) {m : ℕ} (hm : m ≤ b.shifts) (τ : Gal(K/ℚ))
    (hf : Window 0 f) {g : Strip b} (eq : ∀ r, 0 < r → g r = f (freq v κ m * r)) :
    L.RealizesProfile W c f (τ⁻¹ • x) ↔ W.Typed c.I x ∧ W.At 0 x ∧
      W.Supplies c (T.jet c.J (m,emb v τ) 1 g) (T.push W x) :=
  ⟨fun hx => ⟨Ready.typed hx, Ready.floor hx,
    h.of_realizesProfile hm hx hf fun r hr => (eq r hr).le⟩,
    fun hx => h.realizesProfile hm hx.1 hx.2.1 hx.2.2 hf fun r hr => (eq r hr).ge⟩

theorem realizesProfile_frob_iff (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hf : Window 0 f) (low : ∀ r, 0 < r → r * f r ≤ κ * Real.log v.resPrime.val) :
    L.RealizesProfile W c (fun r => f (v.resPrime.val * r)) x ↔ L.RealizesProfile W c f (frob v • x) := by
  obtain ⟨P, av⟩ := lower v
  obtain ⟨b, T, g, h, hs, hg⟩ := frame_one av L hk hf
  have he : T.jet c.J (1,emb v (twist v 1)) 1 g = T.jet c.J (0,emb v 1) 1 g := by
    refine eq_of_cap_le (T.jet_twist hu hs c.J 1 (by decide) ?_) ?_
    · intro r hr
      rw [hg _ hr, Nat.cast_one, one_mul, threshold, pow_one]
      exact step_threshold hk (low _ (mul_pos (freq_pos hk) hr))
    · rw [T.cap_one c.J (s := (0,_)) (Nat.zero_le _), T.cap_one c.J (s := (1,_)) hs]
  have h₀ := h.realizesProfile_iff (c := c) (x := x) (g := g) (Nat.zero_le _) 1
    (hf.dilate (one_pos.trans (prime_gt v.resPrime)))
    (by intro r hr; rw [freq_step, hg _ hr])
  rw [inv_one, one_smul] at h₀
  rw [show frob v = (twist v 1)⁻¹ by simp [twist],
    h₀, h.realizesProfile_iff hs (twist v 1) hf hg, he]

theorem feeds_frob (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    (hf : Window 0 f) {s : OAI.NumberTheory.Beal.Slot K} {a t : ℝ} (ha : 0 ≤ a) (ht : a ≤ t)
    (low : ∀ r, 0 < r → r * (f r - a) ≤ κ * (2 * Real.log v.resPrime.val))
    (le : ∀ r, 0 < r → f (v.resPrime.val * r) ≤ s.band.up a t r)
    (hx : L.Feeds W c s t x) (basal : W.HasTapMod c a 0 x) :
    L.RealizesProfile W c f (frob v • s.σ⁻¹ • x) := by
  obtain ⟨P, av⟩ := lower v
  obtain ⟨b, T, g, h, hs, hg⟩ := frame_one av L hk hf
  have gl (r) (hr : 0 < r) : g r ≤ s.band.up a t (κ*r) := by
    rw [hg r hr, ← freq_step, freq_zero]
    exact le _ (mul_pos hk hr)
  let D := s.band.scale _ (inv_pos.mpr hk)
  have d (r) : r ∈ D ↔ κ*r ∈ s.band := by
    rw [Band.mem_scale, div_inv_eq_mul, mul_comm]
  have hw : (g.cut D).Wants (freq v κ 0) s.band t := by
    rw [freq_zero]
    refine ⟨fun r hr => ?_, fun r _ hd => g.cut_on D (mt (d r).mp hd)⟩
    by_cases hd : r ∈ D
    · rw [g.cut_of_mem hd]
      exact (gl r hr).trans_eq (by rw [s.band.up_of_mem _ _ ((d r).mp hd), max_eq_right ht])
    · rw [g.cut_on D hd]
      exact ha.trans ht
  have eq : (g.cut D).cool a = g.cool a := by
    refine Strip.ext_pos fun r hr => ?_
    rw [Strip.cool_apply _ ha, Strip.cool_apply _ ha]
    by_cases hd : r ∈ D
    · rw [g.cut_of_mem hd]
    · have := gl r hr
      rw [s.band.up_of_notMem _ _ (mt (d r).mpr hd)] at this
      rw [max_eq_left (sub_nonpos.mpr this), g.cut_on D hd, max_eq_left (sub_nonpos.mpr ha)]
  rw [← mul_smul, show frob v * s.σ⁻¹ = (twist v s.σ)⁻¹ by simp [twist],
    h.realizesProfile_iff hs _ hf hg]
  refine ⟨basal.typed, basal.floor,
    supply_of_cool ha basal (h.feeds (Nat.zero_le _) hx hw) ?_⟩
  rw [T.jet_cool _ _ _ _ ha, T.jet_cool _ _ _ _ ha, eq]
  refine T.jet_twist hu hs _ _ le_rfl ?_
  intro r hr
  rw [g.cool_apply ha, mul_max_of_nonneg _ _ hr.le, mul_zero, Nat.cast_ofNat]
  refine max_le (mul_pos (by norm_num) (threshold_pos ..)).le ?_
  rw [hg _ hr, threshold, pow_one, ← mul_div_assoc]
  exact step_threshold hk (low _ (mul_pos (freq_pos hk) hr))

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Separation
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {p : Nat.Primes} {K : Type} [Field K]

variable {α β : Type*} {S : Finset α} {I : Sector}

namespace Jets

variable {b : Budget p}

namespace Frame

variable [NumberField K] {P : Prism p K} (T : Frame L P b)
variable {m j : ℕ}

variable (hu : ‖(discr K : ℂ_[p])‖ = 1) (hm : m ≤ b.shifts) (hj₀ : 1 ≤ j) (hj : j ≤ 2)
include hu hm hj₀ hj

theorem joint_unram (I : Sector) (g : Strip b) :
    T.joint I j Finset.univ (fun σ => (m,σ)) g = T.block I m j g := by
  refine eq_of_cap_le ?_ ?_
  · exact Finset.sup_le fun σ _ => T.jet_le_block I (m,σ) j g
  rw [T.additive_unram hu hm hj₀ hj, T.cap_block I hm hj]
  simp_rw [T.cap_jet I (s := (m,_)) hm hj]
  rw [Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul, mul_left_comm]

end Frame
end Jets
end OAI.NumberTheory.Beal
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Cover
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.Fontaine.D_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.atShift_ξ _root_.OAI.NumberTheory.Beal.Jets.Fontaine.bracket_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_const _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_incl _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_xi _root_.OAI.NumberTheory.Beal.Jets.Fontaine.frob_br _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_dual _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_jet _root_.OAI.NumberTheory.Beal.Jets.Fontaine.snd_dual_param _root_.OAI.NumberTheory.Beal.Jets.Fontaine.θ_param _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

variable {c : Cut} {I : Sector}

variable [IsGalois ℚ K] [Profiles]

/-- All conjugates, at an iterated shift. -/
theorem realizesProfile_iter (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {f : ℝ → ℝ} (hf : Window 0 f) (low : ∀ r, 0 < r → r * f r ≤ κ * Real.log v.resPrime.val)
    (hx : ∀ σ : Gal(K/ℚ), L.RealizesProfile W c f (σ • x)) (n : ℕ) :
    ∀ σ : Gal(K/ℚ), L.RealizesProfile W c (fun r => f ((v.resPrime.val:ℝ)^n * r)) (σ • x) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    intro σ
    simp_rw [pow_succ, mul_assoc]
    have h := prime_gt v.resPrime
    have hp := pow_pos (one_pos.trans h) n
    apply (realizesProfile_frob_iff lower hk hu (hf.dilate hp) ?_).mpr
    · rw [← mul_smul]
      exact ih _
    · intro r hr
      refine le_trans ?_ (low _ (mul_pos hp hr))
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hr.le (one_le_pow₀ h.le))
        (hf.le (mul_pos hp hr))

variable {t : ℝ}

theorem period_at (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {D : Band} (hd : Period v.resPrime D) (ht : 0 ≤ t)
    (low : t * D.hi ≤ κ * Real.log v.resPrime.val)
    (hx : ∀ σ : Gal(K/ℚ), L.RealizesProfile W (.full I) (D.up 0 t) (σ • x)) :
    W.At (up t) (fun i w => modO v.resPrime.val (x i w)) := by
  obtain ⟨P, av⟩ := lower v
  obtain ⟨b, T, h, he, _, hb⟩ := available av L hk (Real.log v.resPrime.val) 0 1
  let R := D.scale _ (inv_pos.mpr hk)
  have hr : Period v.resPrime R := by
    rw [Period, Band.hi_scale, Band.lo_scale, hd, mul_left_comm]
  have rl : R.hi * t ≤ Real.log v.resPrime.val := by
    rwa [Band.hi_scale, mul_assoc, mul_comm D.hi, inv_mul_le_iff₀ hk]
  let g := Strip.rect b R t
  have hf : g.Flat R t := Strip.rect_flat ht (rl.trans he)
  have hw : g.Wants (freq v κ 0) D t := by
    rw [freq_zero]
    refine ⟨hf.ceil, fun r _ hn => hf.onBand ?_⟩
    rwa [Band.mem_scale, div_inv_eq_mul, mul_comm]
  have one τ := h.of_realizesProfile (Nat.zero_le _) (hx τ⁻¹) (D.window_up ..) hw.le
  have joint : W.Supplies (.full I) (T.block I 0 1 g) (T.push W x) := by
    rw [← T.joint_unram ((discr_norm v).trans hu) (Nat.zero_le _) le_rfl (by decide)]
    refine (World.supplies_finset_sup ((one 1).mono bot_le)).mpr ?_
    intro σ _
    obtain ⟨τ, rfl⟩ := emb_surj v σ
    exact one τ
  have h₀ : L.RealizesProfile W (.full I) (D.up 0 t) x := by simpa using hx 1
  have lit : W.Has ((T.block I 0 1 g).pull T.lit).raw (fun i w => modO _ (x i w)) :=
    World.supplies_full.mp (Frame.supply_lit h₀.typed h₀.floor joint)
  have lowg : g.Low (threshold v.resPrime 0) :=
    (hf.onBand.low hf.ceil).mono (by rwa [threshold_zero])
  rw [T.lit_block I hr hf lowg hb, has_pull, raw_tap ht] at lit
  have tap := (World.has_tap.mp lit.2).2
  simp only [down_modO] at tap
  rwa [pow_one] at tap

theorem covers (lower : Lower K) (hk : 0 < κ) (hu : v.abv (discr K) = 1)
    {ι : Type} [Finite ι] {D : ι → Band} (ht : 0 ≤ t)
    (cover : ∀ r : ℝ, 0 < r → ∃ (i : ι) (n : ℤ), (v.resPrime.val : ℝ)^n * r ∈ D i)
    (low : ∀ i, t * (D i).hi ≤ κ * Real.log v.resPrime.val)
    (hx : ∀ (σ : Gal(K/ℚ)) i, L.RealizesProfile W (.full I) ((D i).up 0 t) (σ • x)) :
    W.At (up t) (fun i w => modO v.resPrime.val (x i w)) := by
  have : Nonempty ι := (cover 1 one_pos).nonempty
  let := Fintype.ofFinite ι
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_min_image (fun i => (D i).lo) Finset.univ_nonempty
  obtain ⟨z, _, hz⟩ := Finset.univ.exists_max_image (fun i => (D i).hi) Finset.univ_nonempty
  have hp := prime_gt v.resPrime
  have pp := one_pos.trans hp
  let R := Strip.period v.resPrime _ (div_pos (D a).pos pp)
  have hi : R.hi = (D a).lo := mul_div_cancel₀ _ pp.ne'
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((D z).hi / R.lo) hp
  rw [div_lt_iff₀ R.pos] at hN
  refine period_at lower hk hu (D := R) (I := I) rfl ht ?_ ?_
  · rw [hi]
    exact (mul_le_mul_of_nonneg_left (D a).lt.le ht).trans (low a)
  intro σ
  let f (j : ι × Fin (N+1)) (r : ℝ) :=
    (D j.1).up 0 t ((v.resPrime.val:ℝ)^j.2.val * r)
  have hf j : Window 0 (f j) :=
    ((D j.1).window_up ..).dilate (pow_pos pp _)
  refine ScaledModel.RealizesProfile.of_cover (f := f) (s := Finset.univ) ?_
    (fun j _ => (hf j).toRadial) (R.window_up ..).toRadial ?_
  · rintro ⟨i, n⟩ _
    refine realizesProfile_iter lower hk hu ((D i).window_up ..) ?_ (fun τ => hx τ i) n.val σ
    intro r hr
    by_cases hd : r ∈ D i
    · rw [(D i).up_of_mem _ _ hd, max_eq_right ht, mul_comm]
      exact (mul_le_mul_of_nonneg_left hd.2.le ht).trans (low i)
    · rw [(D i).up_of_notMem _ _ hd, mul_zero]
      exact mul_nonneg hk.le (log_prime_pos _).le
  intro r hr
  by_cases hr' : r ∈ R
  · obtain ⟨i, n, hn⟩ := cover r hr
    have hn₀ : 0 ≤ n := by
      by_contra! h
      have lt : r < (D i).lo :=
        (hr'.2.trans_eq hi).trans_le (ha i (Finset.mem_univ _))
      exact lt.not_ge (hn.1.trans (mul_le_of_le_one_left hr.le
        (zpow_le_one_of_nonpos₀ hp.le h.le)))
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn₀
    rw [zpow_natCast] at hn
    have lt : n < N := by
      by_contra! ge
      exact hN.not_ge ((mul_le_mul (pow_le_pow_right₀ hp.le ge) hr'.1 R.pos.le
        (pow_pos pp _).le).trans (hn.2.le.trans (hz i (Finset.mem_univ _))))
    refine ⟨⟨i, n, lt.trans (Nat.lt_succ_self _)⟩, Finset.mem_univ _, ?_⟩
    rw [R.up_of_mem _ _ hr']
    exact ((D i).up_of_mem _ _ hn).ge
  · exact ⟨(a,0), Finset.mem_univ _,
      (R.up_of_notMem _ _ hr').trans_le ((hf _).le hr)⟩

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Envelope
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.Jets.Strip.instDistribLattice _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}

variable {m : ℕ} (c : Clearing s v P m)
variable (T : Frame L P b) (I : Sector)

namespace Frame

theorem le_envelope (g : Strip b) (σ) :
    T.C.star c.a (T.jet I (m,σ) 2 g) ≤ T.envelope c I g :=
  T.C.star_mono _ (Finset.le_sup (f := fun σ => T.jet I (m,σ) 2 g) (Finset.mem_univ _))

end Frame
namespace Clearing

/-- The envelope dominates a block profile. -/
theorem contains :
    ∃ B : ℝ, 0 ≤ B ∧
    ∀ {b : Budget v.resPrime} (_ : m ≤ b.shifts)
      {ι : Type} {u : Ultrafilter ι} {L : Series u}
      (T : Frame L P b) (I : Sector) (g : Strip b),
      T.block I m 2 (g.tilt B) ≤ T.envelope c I g := by
  obtain ⟨z, x, hz, hn, hd⟩ := P.bezout m c.a c.a_ne 2 (by decide)
  let i := branch v m 1
  refine ⟨P.w i z, P.w_nonneg .., ?_⟩
  intro b hm ι u L T I g
  rw [← T.block_teich I _ _ _ hz hn, T.C.star_congr
    (T.C.kill_dvd (T.kill_block I hm le_rfl g) hd)]
  refine (T.C.star_sum _ _ _).trans (Finset.sup_le fun σ _ => ?_)
  refine le_trans ?_ (T.le_envelope c I g σ)
  rw [Frame.jet, ← Coeff.star_mul]
  exact T.C.star_anti (T.stable_block I m 2 g) (dvd_mul_right ..)

private theorem contacts (v : FinPlace K) (P : Prism v.resPrime K) (m : ℕ)
    [LinearOrder (K →+* ℂ_[v.resPrime])] :
    -Real.log (v.abv (discr K)) / factor v.resPrime m ≤
      2 * P.contacts Finset.univ (fun σ => (m,σ)) := by
  rw [← discr_norm v, Prism.contacts]
  simp only [Prism.w, ← Finset.sum_div, Finset.sum_neg_distrib, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (by rw [mul_neg]; exact neg_le_neg (P.contact_discr m)) (factor_pos ..).le

/-- Capacity with the discriminant saving. -/
theorem discount :
    ∃ H : ℝ,
    ∀ {b : Budget v.resPrime} (_ : m ≤ b.shifts)
      {ι : Type} {u : Ultrafilter ι} {L : Series u}
      (T : Frame L P b) (I : Sector) {g : Strip b} {D : Band},
      g.High D H →
      (T.envelope c I g).cap ≤
        Module.finrank ℚ K * (2*g.area - 2*((c.Z + s.δ v) / factor v.resPrime m) * D.width)
          + 2 * (Real.log (v.abv (discr K)) / factor v.resPrime m) * D.width := by
  let : LinearOrder (K →+* ℂ_[v.resPrime]) := IsWellOrder.linearOrder WellOrderingRel
  refine ⟨((2:ℕ):ℝ)^2 * P.contacts Finset.univ (fun σ => (m,σ)) +
    P.charge 2 Finset.univ (fun σ => (m,σ)) c.a, ?_⟩
  intro b hm ι u L T I g D hg
  rw [Frame.envelope, T.cap_star_joint I (fun _ _ => hm)
    (fun _ _ _ _ he => congrArg Prod.snd he) (by decide) le_rfl (fun _ _ => c.a_ne _) hg]
  simp only [Prism.charge, c.a_w, Finset.sum_const, Finset.card_univ, Embeddings.card,
    nsmul_eq_mul, Nat.cast_ofNat]
  have he := contacts v P m
  rw [neg_div] at he
  have := D.width_pos
  linear_combination (2*D.width) * he

end Clearing

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Optimization
attribute [-instance] _root_.OAI.NumberTheory.Beal.Jets.Strip.instDistribLattice _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open Filter MeasureTheory Spectral Profile

variable {p : Nat.Primes} {D : Band}

namespace Strip
open scoped Classical

variable {b : Budget p} {g h : Strip b} {t : ℝ}

theorem On.le (hg : g.On D) (hle : ∀ r ∈ D, g r ≤ h r) : g ≤ h :=
  fun r => if hr : r ∈ D then hle r hr else (hg hr).trans_le (h.nonneg _)

theorem On.ceil' (hg : g.On D) (ht : 0 ≤ t) (hle : ∀ r ∈ D, g r ≤ t) : g.Ceil t :=
  fun r _ => if hr : r ∈ D then hle r hr else (hg hr).trans_le ht

theorem On.tilt_le (hg : g.On D) (ht : 0 ≤ t) (hle : ∀ r ∈ D, g r ≤ h r + t/r) :
    g.tilt t ≤ h :=
  (hg.of_le (g.tilt_le t)).le fun r hr => by
    rw [tilt_apply g ht (D.mem_pos hr)]
    exact max_le (h.nonneg _) (sub_le_iff_le_add.mpr (hle r hr))

theorem On.le_tilt (hg : g.On D) (ht : 0 ≤ t) (hle : ∀ r ∈ D, g r ≤ h r - t/r) :
    g ≤ h.tilt t :=
  hg.le fun r hr => by
    rw [tilt_apply h ht (D.mem_pos hr)]
    exact le_max_of_le_right (hle r hr)

theorem On.ceil_tilt (hg : g.On D) (ht : 0 ≤ t) {v} (hv : 0 ≤ v)
    (hle : ∀ r ∈ D, g r ≤ v + t/r) : (g.tilt t).Ceil v := by
  apply (hg.of_le (g.tilt_le t)).ceil' hv
  intro r hr
  rw [tilt_apply g ht (D.mem_pos hr)]
  exact max_le hv (sub_le_iff_le_add.mpr (hle r hr))

theorem exists_band (φ : ℝ → ℝ) (hm : Measurable φ) (hn : ∀ r ∈ D, 0 ≤ φ r)
    (he : ∀ r ∈ D, r * φ r ≤ b.energy) :
    ∃ g : Strip b, g.On D ∧ ∀ r ∈ D, g r = φ r := by
  let x := (D : Set ℝ).indicator φ
  have inD {r} (hr : r ∈ D) : x r = φ r := Set.indicator_of_mem hr _
  have outD {r} (hr : r ∉ D) : x r = 0 := Set.indicator_of_notMem hr _
  refine ⟨⟨x, ?_, ?_, fun hr => outD (fun hd => (D.mem_pos hd).not_ge hr)⟩,
    (fun _ => outD), fun _ => inD⟩
  · refine D.isBand.window (hm.indicator D.measurableSet) (fun _ _ => outD)
      (fun r hr => (hn r hr).trans_eq (inD hr).symm) (b.energy / D.lo) ?_
    intro r hr
    rw [inD hr, le_div_iff₀' D.pos]
    exact (mul_le_mul_of_nonneg_right hr.1 (hn r hr)).trans (he r hr)
  · intro r _
    by_cases hr : r ∈ D
    · rw [inD hr]; exact he _ hr
    · rw [outD hr, mul_zero]; exact b.pos.le

end Strip

theorem ample_ge (p : Nat.Primes) (E : ℝ) (m n : ℕ) :
    ∀ᶠ b in ample p, E ≤ b.energy ∧ m ≤ b.shifts ∧ n ≤ b.n :=
  ⟨_, eventually_ge_atTop (E,m,n), le_rfl⟩

theorem ample_energy (p : Nat.Primes) (E : ℝ) :
    ∀ᶠ b in ample p, E ≤ b.energy := (ample_ge p E 0 0).mono fun _ h => h.1

theorem ample_shifts (p : Nat.Primes) (m : ℕ) :
    ∀ᶠ b in ample p, m ≤ b.shifts := (ample_ge p 0 m 0).mono fun _ h => h.2.1

theorem ample_rect (p : Nat.Primes) (D : Band) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ b in ample p, (Strip.rect b D t).Flat D t :=
  (ample_energy p _).mono (fun _ => Strip.rect_flat ht)

namespace Design

/-- Pointwise optimization: second-layer profile fitting under all
three constraints. After the extra first-layer profile has been paid
for, it contributes exactly the spectral gain density plus a shift. -/
private theorem optimum {a w c d z : ℝ} (hw : 0 ≤ w) (ha : w/2 ≤ a)
    (hc : 0 ≤ c) (hz : 0 ≤ z) (hd : 0 ≤ z+d) :
    let l := a - w/2
    let h := a + w/2
    let u := max l (h-c)
    let v := u + z + min w (min (2*c-w) d)
    0 ≤ v ∧ v ≤ h + z ∧ v ≤ l + (z+c) ∧ v ≤ u + (z+d) := by
  intro l h u v
  have : l = a-w/2 := rfl
  have : h = a+w/2 := rfl
  have hw' := min_le_left w (min (2*c-w) d)
  have hd' := (min_le_right w _).trans (min_le_right (2*c-w) d)
  have hc' := (min_le_right w _).trans (min_le_left (2*c-w) d)
  refine ⟨?_, ?_, ?_, by unfold v; linarith only [hd']⟩
  · have hl : l ≤ u := le_max_left ..
    have hh : h-c ≤ u := le_max_right ..
    unfold v
    rw [← sub_le_iff_le_add', le_min_iff, le_min_iff]
    constructor
    · linarith
    constructor <;> linarith
  · unfold v u
    rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, max_le_iff]
    constructor <;> linarith
  · unfold v u
    rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, max_le_iff]
    constructor <;> linarith

private theorem integrate {b : Budget p} {g h k u w : Strip b}
    (og : g.On D) (oh : h.On D) (ok : k.On D) (ou : u.On D) (ow : w.On D)
    (f : Flag) {q : ℝ} (hq : 0 < q) {a c : ℝ}
    (eq : ∀ r ∈ D, a + c*r⁻¹ - (2*g r - (h r + k r) + (u r-w r)) =
      density f (q*r)) :
    2*g.area - (h.area+k.area) + (u.area-w.area) =
      a*D.len + c*D.width - f.psi (D.scale q hq) := by
  let F : ℝ → ℝ := fun r => 2*g r - (h r + k r) + (u r-w r)
  have h₂ := (g.integral.const_mul 2).sub (h.integral.add k.integral)
  have h₃ := u.integral.sub w.integral
  have hF : IntegrableOn F D logHaar := (h₂.add h₃).integrableOn
  have he : 2*g.area - (h.area+k.area) + (u.area-w.area) = ∫ r in D, F r ∂logHaar := by
    erw [og.area_eq, oh.area_eq, ok.area_eq, ou.area_eq, ow.area_eq,
      ← integral_const_mul,
      ← integral_add h.integral.integrableOn k.integral.integrableOn,
      ← integral_sub (g.integral.const_mul 2).integrableOn
        (h.integral.add k.integral).integrableOn,
      ← integral_sub u.integral.integrableOn w.integral.integrableOn,
      ← integral_add h₂.integrableOn h₃.integrableOn]
    rfl
  have ha : IntegrableOn (fun _ => a) D logHaar := integrableOn_const D.logHaar_lt_top.ne
  have hc := D.integrable_inv.const_mul c
  have hnet : (∫ r in D, a + c*r⁻¹ - F r ∂logHaar) = f.psi (D.scale q hq) :=
    (setIntegral_congr_fun D.measurableSet eq).trans (psi_scale ..).symm
  rw [he, ← hnet]
  have hi : IntegrableOn (fun r => a + c*r⁻¹) D logHaar := ha.add hc
  rw [integral_sub hi hF, integral_add ha hc, setIntegral_const, D.logHaar_real, smul_eq_mul,
    integral_const_mul, D.integral_inv, mul_comm D.len, sub_sub_cancel]

theorem eventually (p : Nat.Primes) (D : Band) (m : ℕ) (f : Flag)
    {A Z : ℝ} (hA : f.w/2 ≤ A) (hz : 0 ≤ Z) (hd : 0 ≤ Z+f.d) (H : ℝ) {B} (hB : 0 ≤ B) :
    ∀ᶠ U in atTop, ∀ᶠ b in ample p, Nonempty (Design b D m f A U Z H B) := by
  let lo := A-f.w/2
  let hi := A+f.w/2
  have hlo : 0 ≤ lo := sub_nonneg.mpr hA
  have hlh : lo ≤ hi := by unfold lo hi; linarith only [f.w_nonneg]
  have hhi := hlo.trans hlh
  let q := factor p m
  have hq : 0 < q := factor_pos ..
  filter_upwards [eventually_ge_atTop (H / D.lo), eventually_ge_atTop (hi + B/D.lo)]
    with U hU hgap
  have le : hi ≤ U :=
    (le_add_of_nonneg_right (div_nonneg hB D.pos.le)).trans hgap
  have pos := hhi.trans le
  let c := 2*Z/q
  have hc : 0 ≤ c := by unfold c; positivity
  filter_upwards [ample_energy p (D.hi*U+c), ample_rect p D pos, ample_rect p D hlo]
    with b he ht hfree
  let hot (r : ℝ) := U + c/r
  have peak {r} (hr : r ∈ D) : U ≤ hot r :=
    le_add_of_nonneg_right (div_nonneg hc (D.mem_pos hr).le)
  have create (φ : ℝ → ℝ) (hm : Measurable φ) (hn : ∀ r ∈ D, 0 ≤ φ r)
      (hle : ∀ r ∈ D, φ r ≤ hot r) :=
    Strip.exists_band (b := b) φ hm hn fun r hr => by
      have hp := D.mem_pos hr
      refine (mul_le_mul_of_nonneg_left (hle r hr) hp.le).trans (le_trans ?_ he)
      unfold hot; rw [mul_add, mul_div_cancel₀ _ hp.ne']
      exact add_le_add (mul_le_mul_of_nonneg_right hr.2.le pos) le_rfl
  obtain ⟨g, og, vg⟩ := create hot (by unfold hot; fun_prop)
    (fun _ hr => pos.trans (peak hr)) (fun _ _ => le_rfl)
  let first r := hi + Z/q/r
  have gap {r} (hr : r ∈ D) : first r ≤ hot r - B/r := by
    have h₁ : hi ≤ U - B/r :=
      le_sub_iff_add_le.mpr ((add_le_add le_rfl
        (div_le_div_of_nonneg_left hB D.pos hr.1)).trans hgap)
    unfold hot; rw [add_sub_right_comm]
    refine add_le_add h₁ ?_
    have hr' := D.mem_pos hr
    unfold c
    gcongr
    linarith only [hz]
  have first_le {r} (hr : r ∈ D) : first r ≤ hot r :=
    (gap hr).trans (sub_le_self _ (div_nonneg hB (D.mem_pos hr).le))
  obtain ⟨h, oh, vh⟩ := create first (by unfold first; fun_prop)
    (fun _ hr => by unfold first; have := D.mem_pos hr; positivity)
    (fun _ => first_le)
  let ask r := max lo (hi - f.c/q/r)
  have mq : Measurable ask := by unfold ask; fun_prop
  have fc {r} (hr : r ∈ D) : 0 ≤ f.c/q/r :=
    div_nonneg (div_nonneg f.c_nonneg hq.le) (D.mem_pos hr).le
  obtain ⟨u, ou, vu⟩ := create ask mq (fun _ _ => le_max_of_le_left hlo)
    (fun _ hr => (max_le hlh (sub_le_self _ (fc hr))).trans (le.trans (peak hr)))
  let last r := ask r + Z/q/r + density f (q*r)
  have ok {r} (hr : r ∈ D) :
      0 ≤ last r ∧ last r ≤ first r ∧ last r ≤ lo + ((Z+f.c)/q/r) ∧
        last r ≤ ask r + ((Z+f.d)/q/r) := by
    simp only [last, density, div_mul_eq_div_div, mul_div_assoc, add_div]
    have hp := D.mem_pos hr
    exact optimum f.w_nonneg hA (fc hr) (z := Z/q/r) (d := f.d/q/r) (by positivity)
      (by rw [← add_div, ← add_div]; positivity)
  obtain ⟨k, ok', vk⟩ := create last (by unfold last density; fun_prop)
    (fun _ hr => (ok hr).1) (fun _ hr => (ok hr).2.1.trans (first_le hr))
  have cz := div_nonneg (add_nonneg hz f.c_nonneg) hq.le
  refine ⟨⟨g, h, k, u, _, ⟨og, ?_⟩, ?_, ?_, ?_, ?_, hfree.ceil, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro r hr
    rw [vg _ hr]
    exact ((div_le_iff₀' D.pos).mp hU).trans (mul_le_mul hr.1 (peak hr) pos (D.mem_pos hr).le)
  · apply ht.onBand.le_tilt hc
    intro r hr
    rw [ht.of_mem hr, vg _ hr]; exact (add_sub_cancel_right ..).ge
  · apply ok'.le; intro r hr
    rw [vk _ hr, vh _ hr]; exact (ok hr).2.1
  · apply oh.le_tilt hB; intro r hr
    rw [vh _ hr, vg _ hr]; exact gap hr
  · apply hfree.onBand.le; intro r hr
    rw [hfree.of_mem hr, vu _ hr]; exact le_max_left ..
  · exact oh.ceil_tilt (div_nonneg hz hq.le) hhi (fun _ hr => (vh _ hr).le)
  · apply oh.tilt_le cz; intro r hr
    rw [vh _ hr, vu _ hr]
    change hi + Z/q/r ≤ ask r + (Z+f.c)/q/r
    rw [add_div Z, add_div, add_comm (Z/q/r), ← add_assoc, add_le_add_iff_right]
    exact sub_le_iff_le_add.mp (le_max_right ..)
  · exact ok'.ceil_tilt cz hlo (fun _ hr => (vk _ hr).trans_le (ok hr).2.2.1)
  · apply ok'.tilt_le (div_nonneg hd hq.le); intro r hr
    rw [vk _ hr, vu _ hr]; exact (ok hr).2.2.2
  · apply integrate og oh ok' ou hfree.onBand f hq
    intro r hr
    rw [vg _ hr, vh _ hr, vk _ hr, vu _ hr, hfree.of_mem hr]
    unfold hot first last hi lo c q
    ring

end Design

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Mark
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Angle.leaf_hi _root_.OAI.NumberTheory.Beal.Angle.leaf_lo _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.all_win _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}

/-! ## Preliminaries -/

instance ample_neBot (p : Nat.Primes) : (ample p).NeBot :=
  comap_neBot fun _ h => by
    obtain ⟨⟨E, m, n⟩, h⟩ := mem_atTop_sets.mp h
    obtain ⟨b, hb⟩ := exists_budget p E m n
    exact ⟨b, h _ hb⟩

theorem double_finset {α β γ : Type*} {l : Filter α} {l' : Filter β} {d : Finset γ}
    {R : α → β → γ → Prop}
    (h : ∀ i ∈ d, ∀ᶠ a in l, ∀ᶠ b in l', R a b i) :
    ∀ᶠ a in l, ∀ᶠ b in l', ∀ i ∈ d, R a b i := by
  simpa only [eventually_all_finset]

variable {I : Sector}

theorem cap_tuple {α X : Type} [Fintype α] [AddCommGroup X] [Finite X]
    (Q : α → BProbe L I (fun _ => X)) :
    (Finset.univ.sup (fun i => (Q i).pull
      (fun _ => Pi.evalAddMonoidHom (fun _ => X) i))).cap =
      ∑ i, (Q i).cap := by
  apply le_antisymm ((cap_finset_sup_le ..).trans (Finset.sum_le_sum fun _ _ => cap_pull_le _ _))
  rw [← scale_le u I, map_sum, scale_cap]
  simp_rw [scale_cap]
  rw [← Probe.len_pi (X := fun (_ : α) _ => X)]
  apply Probe.len_mono
  refine Probe.le_iff.mpr fun W x hx => World.has_pi.mpr fun i => ?_
  exact (has_pull.mp (hx.mono (raw_mono (Finset.le_sup
    (f := fun i => (Q i).pull (fun _ => Pi.evalAddMonoidHom (fun _ => X) i))
    (Finset.mem_univ i))))).2

variable (F : Fold v.resPrime s.band)

/-! ## Marker -/

namespace Frame

variable (T : Frame L P b)

theorem mark_le {j : ℕ} {g : Band → Strip b} {Q} :
    T.mark F I j g ≤ Q ↔
      ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, ∀ τ,
        (T.jet I (branch v m τ) j (g D)).pull (T.entry (s.slot τ)) ≤ Q := by
  simp [mark, Finset.sup_le_iff]

end Frame

/-! ## Regrouping by rows -/

namespace Fold

theorem group_mem {D : Band} {i : s.Rows} {k} :
    k ∈ F.group D i ↔ k.1 ∈ F.shifts D ∧ s.slot k.2 = i := by simp [group]

theorem group_card [IsGalois ℚ K] (D : Band) :
    ∑ i, ((F.group D i).card : ℝ) =
      (F.shifts D).card * (Module.finrank ℚ K : ℝ) := by
  simpa [group, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] using
    Finset.sum_fiberwise ((F.shifts D) ×ˢ Finset.univ)
      (fun k => s.slot k.2) (fun _ => (1:ℝ))

theorem channel_inj (v : FinPlace K) : Function.Injective (channel v) :=
  fun _ _ he =>
    let h := congrArg Prod.fst he
    Prod.ext h (emb_inj v (congrArg Prod.snd he))

theorem loss_nonneg (P : Prism v.resPrime K) : 0 ≤ F.loss P := by
  let : LinearOrder (ℕ × Gal(K/ℚ)) := IsWellOrder.linearOrder WellOrderingRel
  exact Finset.sum_nonneg fun D _ => mul_nonneg D.width_pos.le
    (Finset.sum_nonneg fun i _ => P.contacts_nonneg (F.group D i) (channel v))

end Fold

namespace Frame

variable (T : Frame L P b)

theorem regroup (I : Sector) (j : ℕ) (g : Band → Strip b) :
    T.mark F I j g =
      Finset.univ.sup fun i =>
        ((F.parts.sup (fun D => T.batch F I j g D i)).pull T.lit).pull
          (fun _ => Pi.evalAddMonoidHom _ i) := by
  apply eq_of_forall_ge_iff
  intro Q
  simp only [mark_le, pull_pull, batch, joint, pull_finset_sup, Finset.sup_le_iff,
    Finset.mem_univ, true_implies, F.group_mem]
  constructor
  · rintro h _ D hd ⟨m,τ⟩ ⟨hm, rfl⟩
    exact h D hd m hm τ
  · exact fun h D hd m hm τ => h _ D hd (m, τ) ⟨hm, rfl⟩

end Frame

/-! ## Height and budget thresholds -/

namespace Fold

theorem eventually_active (P : Prism v.resPrime K) (j : ℕ) (x : ℝ) (hx : 0 < x) :
    ∀ᶠ t in atTop, ∀ᶠ b in ample v.resPrime,
      F.Active P j (fun D => Strip.rect b (D.scale x hx) t) t x hx := by
  have h : ∀ᶠ t in atTop, ∀ D ∈ F.parts, ∀ i,
      (j:ℝ)^2 * F.collisions P D i / (D.scale x hx).lo ≤ t := by
    simp only [eventually_all_finset]
    exact fun _ _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 0, h] with t ht h
  have flat : ∀ᶠ b in ample v.resPrime, ∀ D ∈ F.parts,
      (Strip.rect b (D.scale x hx) t).Flat (D.scale x hx) t :=
    (eventually_all_finset _).mpr fun _ _ => ample_rect _ _ ht
  have sh : ∀ᶠ b in ample v.resPrime, ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, m ≤ b.shifts := by
    simp only [eventually_all_finset]
    exact fun _ _ _ _ => ample_shifts ..
  filter_upwards [sh, flat] with b hsh hf
  refine ⟨ht, hsh, hf, fun D hd i => ⟨(hf D hd).onBand, fun r hr => ?_⟩⟩
  rw [(hf D hd).of_mem hr]
  exact ((div_le_iff₀' (D.scale x hx).pos).mp (h D hd i)).trans
    (mul_le_mul_of_nonneg_right hr.1 ht)

end Fold

variable {F} {j : ℕ} {g : Band → Strip b} {t x : ℝ} {hx : 0 < x}

namespace Fold.Active
variable (a : F.Active P j g t x hx)
include a

theorem separated : (F.parts : Set Band).Pairwise fun D E => Disjoint (g D) (g E) :=
  fun D hd E he ne =>
    (a.flat D hd).onBand.disjoint (a.flat E he).onBand
      (Set.disjoint_left.mpr fun _ hr hr' =>
        Set.disjoint_left.mp (F.disjoint hd he ne)
          ((D.mem_scale _ _).mp hr) ((E.mem_scale _ _).mp hr'))

theorem bound (D) (hd : D ∈ F.parts) :
    g D ≤ Strip.rect b ((base v.resPrime s.band).scale x hx) t := by
  refine (Strip.le_rect a.pos).mpr ⟨(a.flat D hd).onBand.mono ?_, (a.flat D hd).ceil⟩
  exact fun _ hr => (Band.mem_scale ..).mpr (F.sub D hd ((D.mem_scale ..).mp hr))

theorem simple : (F.parts.sup g).Simple := by
  refine ⟨(base v.resPrime s.band).scale x hx, ?_,
    ((Strip.le_rect a.pos).mp (Finset.sup_le a.bound)).1⟩
  exact mul_left_comm ..

end Fold.Active

/-! ## Capacity -/

namespace Frame

variable (T : Frame L P b)
variable (a : F.Active P j g t x hx)
include a

theorem sum_batch (I : Sector) :
    (T.mark F I j g).cap = ∑ D ∈ F.parts, ∑ i, (T.batch F I j g D i).cap := by
  rw [regroup, cap_tuple, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have le (D) (_ : D ∈ F.parts) : T.batch F I j g D i ≤ T.F I (g D) :=
    T.joint_le _ _ _ _ _
  rw [T.cap_lit a.simple (T.le_F_sup _ _ le)]
  exact T.additive_split _ _ le a.separated

theorem cap_batch (I : Sector) (hj₀ : 1 ≤ j) (hj : j ≤ 2)
    (D) (hd : D ∈ F.parts) (i : s.Rows) :
    (T.batch F I j g D i).cap =
      (j:ℝ) * (F.group D i).card * (D.len * t : ℝ)
      - ((j:ℝ)^2 / x) * (D.width * F.collisions P D i) := by
  let : LinearOrder (ℕ × Gal(K/ℚ)) := IsWellOrder.linearOrder WellOrderingRel
  have high : (g D).High (D.scale x hx)
      ((j:ℝ)^2 * P.contacts (F.group D i) (Fold.channel v)) :=
    a.high D hd i
  rw [batch, T.cap_joint I
      (fun k hk => a.shifts_ok D hd _ ((F.group_mem).mp hk).1)
      (Fold.channel_inj v).injOn hj₀ hj high,
    (a.flat D hd).area, Band.len_scale, Band.width_scale, Fold.collisions]
  ring

theorem cap_mark [IsGalois ℚ K] (I : Sector) (hj₀ : 1 ≤ j) (hj : j ≤ 2) :
    (T.mark F I j g).cap =
      (j:ℝ) * Module.finrank ℚ K * s.band.len * t - ((j:ℝ)^2 / x) * F.loss P := by
  rw [T.sum_batch a, ← F.sum_len', Finset.mul_sum, Finset.sum_mul, Fold.loss,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun D hd => ?_
  simp_rw [T.cap_batch a I hj₀ hj D hd]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, F.group_card,
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

end Frame
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Savings
attribute [-instance] _root_.OAI.NumberTheory.Beal.Jets.Strip.instDistribLattice _root_.OAI.NumberTheory.Beal.Jets.ample_neBot _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}

variable {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
variable {I : Sector}

/-! ## Linear combinations with coefficients -/

namespace Coeff

variable {X : ι → Type} [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R] (C : Coeff u R X)
variable (f g : ∀ i, Y i →+ X i)

omit [∀ i, Finite (Y i)] in
theorem row_apply (x y : R) (i) (a) :
    C.row f g x y i a = C.rep x i * f i a + C.rep y i * g i a := rfl

variable [∀ i, Finite (X i)] (Q : BProbe L I X)

theorem row_le (x y : R) :
    Q.pull (C.row f g x y) ≤ (C.star x Q).pull f ⊔ (C.star y Q).pull g := by
  simp only [star, pull_pull]
  exact pull_add_le _ _ _

theorem row_star (x y a : R) :
    (C.star a Q).pull (C.row f g x y) = Q.pull (C.row f g (a*x) (a*y)) := by
  rw [star, pull_pull]
  apply pull_congr
  filter_upwards [C.mul a x, C.mul a y] with i h k z
  simp [act_apply, row_apply, mul_add, h, k, mul_assoc]

theorem row_add (x y x' y' : R) :
    Q.pull (C.row f g (x+x') (y+y')) ≤
      Q.pull (C.row f g x y) ⊔ Q.pull (C.row f g x' y') := by
  refine (pull_congr _ ?_).trans_le (pull_add_le _ _ _)
  filter_upwards [C.add x x', C.add y y'] with i h k z
  simp only [Pi.add_apply, AddMonoidHom.add_apply, row_apply, h, k, add_mul]
  exact add_add_add_comm ..

theorem row_mod {x y x' y' a : R} (h : C.star a Q = ⊥)
    (hx : a ∣ x-x') (hy : a ∣ y-y') :
    Q.pull (C.row f g x y) ≤ Q.pull (C.row f g x' y') := by
  have hb := C.row_le f g Q (x-x') (y-y')
  rw [C.kill_dvd h hx, C.kill_dvd h hy, pull_bot, pull_bot, sup_idem, le_bot_iff] at hb
  simpa only [sub_add_cancel, hb, bot_sup_eq] using C.row_add f g Q (x-x') (y-y') x' y'

end Coeff

namespace Frame

variable (T : Frame L P b)

section Blocks
variable (I) {m : ℕ} {g h : Strip b}

theorem kill_first (hm : m ≤ b.shifts) (g : Strip b) :
    T.C.star (P.xi m) (T.block I m 1 g) = ⊥ := by
  simpa using T.kill_block I hm (by decide : 1 ≤ 2) g

theorem cap_blocks (hm : m ≤ b.shifts) (hle : h ≤ g) :
    (T.block I m 1 g ⊔ T.block I m 2 h).cap = Module.finrank ℚ K * (g.area + h.area) := by
  have hj : 1 ≤ 2 := by decide
  have he := T.block_eq_ker I hm hj g
  rw [pow_one] at he
  rw [← T.C.cap_add (P.xi m), T.C.ker_interval (he.symm.trans_le le_sup_left) ?_,
    ← he, Coeff.star_sup, T.kill_first I hm, cancel_block, bot_sup_eq,
    T.cap_block I hm hj, T.cap_block I hm hj, Nat.cast_one, one_mul, one_mul, add_comm, mul_add]
  exact sup_le (T.block_le _ _ _ _) ((T.block_le _ _ _ _).trans (T.F_mono I hle))

theorem tilt_block (m j : ℕ) (g : Strip b) {x : P.R} {t : ℝ} (h : P.AtLeast x t) :
    T.C.star x (T.block I m j g) ≤ T.block I m j (g.tilt t) := by
  by_cases hx : x = 0
  · rw [hx, Coeff.star_zero]; exact bot_le
  let i := branch v m 1
  rw [T.block_teich I _ _ i h.1 hx]
  apply T.block_mono
  refine Strip.le_of_pos fun r hr => ?_
  simp only [Strip.tilt, Strip.lower]
  gcongr
  exact h.2 hx _

theorem ceil_block (m j : ℕ) {t : ℝ} (h : g.Ceil t) :
    (T.block I m j g).Ceil t :=
  (T.ceil_F I g h).of_le (T.block_le _ _ _ _)

end Blocks

/-! ## Tile request -/

variable (α β : ∀ i, Y i →+ T.X i)

variable {m : ℕ} {D : Band} {A U H B : ℝ} (c : Clearing s v P m)

theorem cleared (hm : m ≤ b.shifts) (R : Design b D m (s.flag v) A U c.Z H B) :
    T.requests α β I s D m U ≤
      (T.envelope c I R.g).pull (T.common α β c) := by
  apply Finset.sup_le
  intro τ _
  let i := branch v m τ
  have ene : c.z ^ 2 ≠ 0 := by
    intro he
    have := congrArg (P.ev i) he
    rw [map_pow, map_zero] at this
    exact pow_ne_zero _ (P.teich_ne c.teich c.ne _) this
  have ht : T.jet I i 2 (Strip.rect b D U) ≤ T.C.star (c.z^2) (T.jet I i 2 R.g) := by
    rw [T.jet_teich I _ _ (P.teich_pow c.teich _) ene, Prism.w_pow, c.w, Nat.cast_ofNat,
        ← mul_div_assoc]
    exact T.jet_mono I _ _ R.target
  refine (pull_mono _ ht).trans (le_trans ?_ (pull_mono _ (T.le_envelope c I _ (emb v τ))))
  rw [common, Coeff.row_star, Coeff.row_star]
  exact T.C.row_mod α β _ (T.kill_jet I (s := i) hm le_rfl _) (c.alpha τ) (c.beta τ)

variable {α β} {G : BProbe L I Y}
variable (R : Design b D m (s.flag v) A U c.Z H B)

theorem shorter_pull (hm : m ≤ b.shifts)
    (ha : T.Covers α G (A+(s.flag v).w/2))
    (hb : T.Covers β G (A-(s.flag v).w/2)) :
    (T.shorter c R).pull (T.common α β c) ≤ T.extra c R β ⊔ G := by
  unfold shorter common extra
  refine (T.C.row_le _ _ _ _ _).trans (sup_le ?_ ?_)
  · apply le_sup_of_le_right
    have hz : T.C.star c.z (T.block I m 2 R.h₁) ≤
        T.block I m 2 (R.h₁.tilt (c.Z / factor v.resPrime m)) :=
      T.tilt_block I _ _ _ ⟨c.teich, fun _ i => (c.w i).ge⟩
    apply ha
    refine ((T.ceil_block I m 2 R.alpha).of_le hz).of_le (T.C.star_mono _ ?_)
    exact sup_le (T.block_one_le_two _ _ _) (T.block_mono I _ _ R.order)
  refine (pull_mono _ (T.C.star_add _ _ _)).trans ?_
  rw [pull_sup, Coeff.star_mul, Coeff.star_sup _ (P.xi m), T.kill_first I hm, bot_sup_eq,
    T.cancel_block]
  refine sup_le ?_ (le_sup_of_le_left (pull_mono _
    ((T.tilt_block I _ _ _ c.deriv).trans (T.block_mono I _ _ R.deriv))))
  rw [Coeff.star_sup, pull_sup]
  refine sup_le_sup ?_ ?_
  · exact pull_mono _ ((T.tilt_block I _ _ _ c.value).trans (T.block_mono I _ _ R.beta₁))
  · exact hb _ ((T.ceil_block I _ _ R.beta₂).of_le (T.tilt_block I _ _ _ c.value))

theorem savings (hm : m ≤ b.shifts)
    (ha : T.Covers α G (A+(s.flag v).w/2))
    (hb : T.Covers β G (A-(s.flag v).w/2))
    (h : T.block I m 2 (R.g.tilt B) ≤ T.envelope c I R.g) :
    (T.requests α β I s D m U).defect G ≤
      ((T.envelope c I R.g).cap - Module.finrank ℚ K * (R.h₁.area + R.h₂.area))
       + Module.finrank ℚ K * (R.extra.area - R.free.area) := by
  refine (defect_triangle _ (T.extra c R β ⊔ G) _).trans (add_le_add ?_ ?_)
  · refine (defect_mono (T.cleared α β c hm R)
      (T.shorter_pull c R hm ha hb)).trans ((defect_pull_le _ _ _).trans ?_)
    rw [shorter, defect_of_ge, T.cap_blocks I hm R.order]
    refine (sup_le ?_ ?_).trans h
    · exact (T.block_one_le_two _ _ _).trans (T.block_mono I _ _ R.shorter)
    · exact T.block_mono I _ _ (R.order.trans R.shorter)
  · have hj : 1 ≤ 2 := by decide
    have free := hb _ (T.ceil_block I m 1 R.cold)
    rw [defect, sup_right_idem, ← defect]
    refine (defect_mono le_rfl free).trans ((defect_pull_le _ _ _).trans ?_)
    rw [defect_of_ge (T.block_mono I _ _ R.free_le), T.cap_block I hm hj,
      T.cap_block I hm hj, Nat.cast_one, one_mul, one_mul, mul_sub]

end Frame

/-! ## Net tile price -/

theorem sum_remainder (s : Input K) (v : FinPlace K) {I : Band}
    (F : Fold v.resPrime I) (A U : ℝ) :
    ∑ D ∈ F.parts, ∑ m ∈ F.shifts D, remainder s v A U (tile v.resPrime D m) =
      remainder s v A U I := by
  simp only [remainder, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    F.sum_len, F.sum_width, F.sum_psi]

theorem eventually_priced (s : Input K) (v : FinPlace K) (P : Prism v.resPrime K)
    {A : ℝ} (hA : (s.flag v).w/2 ≤ A) (D : Band) (m : ℕ) :
    ∀ᶠ U in atTop, ∀ᶠ b in ample v.resPrime, Priced s v P b A U D m := by
  obtain ⟨c⟩ := Clearing.exists_clearing s v P m
  obtain ⟨H, discount⟩ := c.discount
  obtain ⟨B, hB, contains⟩ := c.contains
  filter_upwards [Design.eventually v.resPrime D m _ hA c.nonneg c.shift H hB] with U h
  filter_upwards [h, ample_shifts v.resPrime m] with b hd hm
  obtain ⟨R⟩ := hd
  intro ι u L T I Y _ _ α β G ha hb
  refine (T.savings c R hm ha hb (contains hm T I R.g)).trans ?_
  refine (add_le_add (sub_le_sub_right (discount hm T I R.high) _) le_rfl).trans_eq ?_
  have net := R.net
  rw [remainder, tile, Band.len_scale, Band.width_scale]
  unfold tile at net
  linear_combination (Module.finrank ℚ K : ℝ) * net

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_OverlapMeet
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}

namespace FlagOverlap
open ScaledModel (overlapCoords)

variable {I : Sector} {A U : ℝ} {F : Fold v.resPrime s.band}

/-! ## Coordinates and taps -/

theorem rows_surj : Function.Surjective (rows (s := s) (b := b)) :=
  fun x => ⟨Sum.elim x 0, rfl⟩

theorem slot_eq (τ : Gal(K/ℚ)) (x : Coord s b) :
    entry (s.slot τ) x = cipher (s.slot τ) x +
      (modO _ (hot s v τ) * alpha s b x + modO _ (cold s v τ) * beta s b x) := by
  have he (i) : s.L (s.slot τ) i =
      hot s v τ * (s.flag v).α i + cold s v τ * (s.flag v).β i :=
    Flag.coords ..
  change x _ = x _ - (∑ i, modO _ (s.L (s.slot τ) i) * x (.inr i)) +
    (_ * (∑ i, ((s.flag v).α i : b.alphabet K) * x (.inr i)) +
     _ * (∑ i, ((s.flag v).β i : b.alphabet K) * x (.inr i)))
  simp only [he, map_add, map_mul, map_intCast, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum, sub_add_cancel]

/-! ## Markers -/

variable (T : Frame L P b)

theorem covers {Q : BProbe L I (fun _ => Coord s b)} (f) {t : ℝ}
    (ht : 0 ≤ t) (h : listen t f ≤ Q) :
    T.Covers (lit T f) Q t := by
  intro R hr
  unfold lit
  rw [← pull_pull]
  exact (pull_mono _ ((le_tap ht).mpr (hr.pull ht _))).trans h

theorem marker_ceil (hu : 0 ≤ U) : (marker T F I U).Ceil U :=
  ceil_finset_sup hu fun _ _ => ceil_finset_sup hu fun _ _ => ceil_finset_sup hu fun _ _ =>
    (T.ceil_jet I _ 2 ((Strip.le_rect hu).mp le_rfl).2).pull hu _

theorem cap_marker :
    (marker T F I U).cap = (T.mark F I 2 (fun D => Strip.rect b D U)).cap := by
  rw [← cap_pull (fun _ => rows) (T.mark F I 2 _) (Eventually.of_forall fun _ => rows_surj)]
  simp only [Frame.mark, pull_finset_sup, pull_pull]
  rfl

/-! ## Defect -/

theorem supply_slot (hu : 0 ≤ U) (D : Band) (m : ℕ) :
    Finset.univ.sup (want T I U D m) ≤ taps A U ⊔
      T.requests (lit T (alpha s b)) (lit T (beta s b)) I s D m U := by
  apply Finset.sup_le
  intro τ _
  let j := s.slot τ
  let f := lit T (cipher j)
  let g := T.C.row (lit T (alpha s b)) (lit T (beta s b))
    (P.of (hot s v τ)) (P.of (cold s v τ))
  have he : ∀ᶠ i in u, ∀ x, lit T (entry j) i x = (f+g) i x := by
    filter_upwards [T.compatible (hot s v τ), T.compatible (cold s v τ)] with i h1 h2 x
    have lp (a) : lit T a i x = T.literal i (a x) := rfl
    simp only [f, g, lp, j, Pi.add_apply, AddMonoidHom.add_apply, Coeff.row_apply,
      slot_eq, map_add, map_mul, h1, h2]
  refine (pull_congr _ he).trans_le ((pull_add_le _ _ _).trans (sup_le_sup ?_ ?_))
  · apply covers T _ hu
    · exact le_sup_of_le_left (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl)
    · exact T.ceil_jet _ _ _ ((Strip.le_rect hu).mp le_rfl).2
  · unfold Frame.requests
    exact Finset.le_sup_of_le (Finset.mem_univ τ) le_rfl

private theorem defect_sum {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {α : Type} (d : Finset α) (f : α → BProbe L I X) (Q : BProbe L I X) :
    (d.sup f).defect Q ≤ ∑ i ∈ d, (f i).defect Q :=
  (defect_mono le_rfl (Finset.sup_le (f := fun _ => Q) (fun _ _ => le_rfl))).trans
    (defect_finset_sup d f (fun _ => Q))

theorem defect_marker (hA : (s.flag v).w/2 ≤ A) (hu : 0 ≤ U)
    (h : ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, Priced s v P b A U D m) :
    (marker T F I U).defect (taps A U) ≤ remainder s v A U s.band := by
  rw [← sum_remainder s v F]
  refine (defect_sum ..).trans (Finset.sum_le_sum fun D hd =>
    (defect_sum ..).trans (Finset.sum_le_sum fun m hm => ?_))
  refine (defect_mono (supply_slot T (A := A) hu D m) le_rfl).trans ?_
  rw [sup_comm, defect, sup_right_idem, ← defect]
  apply h D hd m hm T
  · apply covers
    · linarith only [hA, (s.flag v).w_nonneg]
    · exact le_sup_of_le_right le_sup_left
  · exact covers T _ (sub_nonneg.mpr hA) (le_sup_of_le_right le_sup_right)

theorem eventually_gain [IsGalois ℚ K] (P : Prism v.resPrime K)
    (F : Fold v.resPrime s.band) (hA : (s.flag v).w/2 ≤ A) :
    ∀ᶠ U in atTop, ∀ᶠ b in ample v.resPrime,
      ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} (T : Frame L P b) (I : Sector),
        gain s v A (F.loss P) ≤ (meet T F I A U).cap := by
  have h : ∀ᶠ U in atTop, ∀ᶠ b in ample v.resPrime, ∀ D ∈ F.parts, ∀ m ∈ F.shifts D,
      Priced s v P b A U D m := by
    apply double_finset
    intro D _
    apply double_finset
    exact fun m _ => eventually_priced s v P hA D m
  filter_upwards [h, F.eventually_active P 2 1 one_pos] with U hp ha
  filter_upwards [hp, ha] with b price active
  simp only [Band.scale_one] at active
  intro ι u L T I
  have hd := defect_marker T (I := I) hA active.pos price
  rw [defect_inf, cap_marker, T.cap_mark active I (by decide) le_rfl, remainder,
    Nat.cast_ofNat] at hd
  rw [gain, meet]
  linear_combination hd

end FlagOverlap
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_OverlapDescent
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Input K}
variable {b : Budget v.resPrime}

namespace FlagOverlap
open ScaledModel (overlapCoords)

variable {I : Sector} {A U : ℝ} {F : Fold v.resPrime s.band}

section
omit [NumberField K]

theorem surj_lower {n n' : ℕ} (α : Type) (h : n ∣ n') :
    ∀ᶠ (i : ι) in u, Function.Surjective (lower (K := K) (α := α) h i) := by
  filter_upwards [surj_down (K := K) h] with i hi x
  choose y hy using fun k => hi (x k)
  exact ⟨y, funext hy⟩

theorem lower_modO {n n' : ℕ} {α : Type} (h : n ∣ n') (i : ι) (x : α → 𝓞 K) :
    lower h i (fun k => modO _ (x k)) = fun k => modO _ (x k) :=
  funext (fun _ => down_modO h i _)

end

variable (T : Frame L P b)

theorem kill_jet {i : Slot v.resPrime K} (hi : i.1 ≤ b.shifts)
    {g : Strip b} {e : ℕ} (hl : g.Low (e * threshold v.resPrime i.1)) :
    T.C.star ((v.resPrime.val ^ (e*2) : ℕ) : P.R) (T.jet I i 2 g) = ⊥ := by
  let a := (v.resPrime.val : P.R)
  let t := P.teich i.1 v.resPrime.val
  have k := T.C.kill_down (T.jet_le I i 2 g) (T.kill_teich_p_pow I _ _ hl)
  have d : P.eta i ∣ a - t := (P.xi_def i.1) ▸ P.eta_dvd_xi i
  have d' : P.eta i ^ 2 ∣ (a^e - t^e)^2 :=
    pow_dvd_pow_of_dvd (d.trans (sub_dvd_pow_sub_pow ..)) 2
  have d'' : t^e ∣ (a^e)^2 - (a^e - t^e)^2 :=
    (dvd_of_eq (sub_sub_cancel (a^e) (t^e)).symm).trans (sub_dvd_pow_sub_pow ..)
  rw [Nat.cast_pow, pow_mul, T.C.star_congr (T.C.kill_dvd k d'')]
  exact T.C.kill_dvd (T.kill_jet I hi le_rfl g) d'

theorem kill_marker (hu : 0 ≤ U)
    (hs : ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, m ≤ b.shifts)
    {e : ℕ} (h : s.band.hi * U ≤ e * Real.log v.resPrime.val) :
    (marker T F I U).pull (mulAll (v.resPrime.val ^ (e*2))) = ⊥ := by
  simp only [marker, pull_finset_sup]
  refine le_bot_iff.mp (Finset.sup_le fun D hd =>
    Finset.sup_le fun m hm => Finset.sup_le fun τ _ => ?_)
  let i := branch v m τ
  let a := v.resPrime.val ^ (e*2)
  have hl : (Strip.rect b D U).Low (e * threshold v.resPrime m) := by
    obtain ⟨onD, hc⟩ := (Strip.le_rect (b := b) (D := D) hu).mp le_rfl
    refine (onD.low hc).mono ?_
    rw [threshold, ← mul_div_assoc, ← factor, le_div_iff₀' (factor_pos v.resPrime m), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (Band.le_iff.mp (F.tile_le hd hm)).2 hu).trans h
  let Q := T.jet I i 2 (Strip.rect b D U)
  have hk : (Q.pull T.lit).pull (mulBy (a : 𝓞 K)) = ⊥ := by
    rw [T.lit_mulBy, map_natCast, kill_jet T (i := i) (hs D hd m hm) hl, pull_bot]
  have he := congrArg (fun q => q.pull (fun _ => entry (s.slot τ))) hk
  simp only [pull_pull, pull_bot] at he
  rw [want, pull_pull]
  exact he.le

/-- Descend to precision fixed from U. -/
theorem descend (hu : 0 ≤ U)
    (hs : ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, m ≤ b.shifts)
    {e : ℕ} (h : s.band.hi * U ≤ e * Real.log v.resPrime.val)
    (hd : v.resPrime.val ^ (e*2) ∣ v.resPrime.val ^ b.n) :
    ∃ Q : BProbe L I (fun _ => overlapCoords s → ModO K (v.resPrime.val ^ (e*2))),
      Q.pull (lower hd) = meet T F I A U ∧ Q.Ceil U := by
  apply exists_descend hu ((marker_ceil T hu).of_le inf_le_left) (lower hd) (surj_lower _ hd)
    (mulAll (v.resPrime.val ^ (e*2)))
  · exact le_bot_iff.mp ((pull_mono _ inf_le_left).trans_eq (kill_marker T hu hs h))
  · intro i x hx
    choose y hy using fun k => down_ker hd i (x k) (congrFun hx k)
    exact ⟨y, funext hy⟩

end FlagOverlap
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Extraction
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

namespace FlagOverlap
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe
open ScaledModel (overlapCoords)

variable {c : Cut} {d : ℝ}

/-! ## Supply above the basal height -/

section

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y : ι → Type}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]
variable {P Q : BProbe L c.J X} {G : BProbe L c.J Y} {x : W.Val X}

theorem Gets.mono (hx : Gets W c d P x) (h : Q ≤ P) : Gets W c d Q x :=
  World.Has.mono hx (Probe.focus_mono c.le (Probe.shift_le_shift_iff.mpr h))

theorem gets_sup : Gets W c d (P ⊔ Q) x ↔ Gets W c d P x ∧ Gets W c d Q x := by
  unfold Gets
  rw [raw_sup, Probe.shift_sup, Probe.focus_sup _ _ _ c.le, World.has_sup]

theorem gets_bot :
    Gets W c d ⊥ x ↔ W.Has (Probe.mask c.J 0 (up d) : Probe L c.I X) x := by
  rw [Gets, raw_bot, Probe.shift_tap, zero_add]; rfl

theorem gets_all {α : Type*} {S : Finset α} {f : α → BProbe L c.J X}
    (hx : Gets W c d ⊥ x) (h : ∀ i ∈ S, Gets W c d (f i) x) :
    Gets W c d (S.sup f) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa
  | insert _ _ _ ih =>
    rw [Finset.sup_insert, gets_sup]
    rw [Finset.forall_mem_insert] at h
    exact ⟨h.1, ih h.2⟩

theorem gets_pull (hd : 0 ≤ d) {f : ∀ i, X i →+ Y i}
    (hx : Gets W c d ⊥ x) :
    Gets W c d (G.pull f) x ↔ Gets W c d G (fun i w => f i (x i w)) := by
  have h : ∀ r ∈ c.J, temp r 0 ≤ temp r (up d) := fun _ _ => by simpa
  rw [gets_bot] at hx
  unfold Gets
  rw [raw_pull, Probe.shift_pull, zero_add, Probe.pull_raise _ _ h, Probe.focus_sup _ _ _ c.le,
    ← Probe.pull_focus _ _ _ c.le, World.has_sup, World.has_pull]
  exact ⟨fun hh => hh.1.2, fun hy => ⟨⟨hx.mono (Probe.tap_le_mask c.le h), hy⟩, hx⟩⟩

theorem gets_cool (hd : 0 ≤ d) (hx : Gets W c d ⊥ x)
    (hp : W.Supplies c P x) : Gets W c d (P.cool d) x := by
  rw [Gets, shift_cool P hd, Probe.focus_sup _ _ _ c.le, World.has_sup]
  exact ⟨hp, gets_bot.mp hx⟩

variable {K : Type} [Field K] [NumberField K]
variable {α : Type} {x : α → W.Val (fun _ => 𝓞 K)}

theorem basal [Finite α] (hx : ∀ i, W.HasTapMod c d 0 (x i)) (n : ℕ) [NeZero n] :
    Gets W c d ⊥ (reduceTuple n W x) :=
  gets_bot.mpr ((World.has_mask_pi (X := (fun _ _ => ModO K n)) c.le _).mpr fun i =>
    (hx i).send_exact (fun _ => (modO n).toAddMonoidHom))

theorem gets_lower [Finite α] {n m : ℕ} [NeZero m] [NeZero n]
    {P : BProbe L c.J (fun _ => α → ModO K m)}
    (hd : 0 ≤ d) (hx : ∀ i, W.HasTapMod c d 0 (x i)) (h : m ∣ n) :
    Gets W c d (P.pull (lower h)) (reduceTuple n W x) ↔ Gets W c d P (reduceTuple m W x) := by
  rw [gets_pull hd (basal hx n)]
  exact iff_of_eq (congrArg (Gets W c d P)
    (funext fun i => funext fun w => lower_modO h i (fun j => x j i w)))

end

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b}

variable {s : Spectral.Input K} {F : Fold v.resPrime s.band}
variable {A U : ℝ} {x : overlapCoords s → W.Val (fun _ => 𝓞 K)}

/-! ## Taps -/

theorem gets_listen (hd : 0 ≤ d) (hx : ∀ i, W.HasTapMod c d 0 (x i)) {t : ℝ} (ht : 0 ≤ t)
    (f : Coord s b →+ b.alphabet K) {y} (hy : W.HasTapMod c (d+t) 0 y)
    (he : ∀ i w, f (reduceTuple _ W x i w) = modO _ (y i w)) :
    Gets W c d (listen t f) (reduceTuple _ W x) := by
  rw [listen, gets_pull hd (basal hx _), Gets, raw_tap ht, Probe.shift_tap, add_comm, ← up_add]
  simp_rw [he]
  exact hy.send_exact fun _ => (modO _).toAddMonoidHom

theorem gets_flag (hd : 0 ≤ d) (hx : ∀ i, W.HasTapMod c d 0 (x i)) {t : ℝ} (ht : 0 ≤ t)
    {f : Fin 2 → ℤ} (hy : W.HasTapMod c (d+t) 0 (∑ j, f j • x (.inr j))) :
    Gets W c d (listen t (flag (b := b) f)) (reduceTuple _ W x) := by
  refine gets_listen hd hx ht _ hy fun i w => ?_
  simp [flag, reduceTuple, zsmul_eq_mul]

theorem by_taps (hd : 0 ≤ d) (hu : 0 ≤ U) (hA : (s.flag v).w/2 ≤ A)
    (hx : ∀ i, W.HasTapMod c d 0 (x i))
    (hc : ∀ i, W.HasTapMod c (d+U) 0 (x (.inl i) - ∑ j, s.L i j • x (.inr j)))
    (ha : W.HasTapMod c (d+(A + (s.flag v).w/2)) 0 (∑ j, (s.flag v).α j • x (.inr j)))
    (hb : W.HasTapMod c (d+(A - (s.flag v).w/2)) 0 (∑ j, (s.flag v).β j • x (.inr j))) :
    Gets W c d (meet T F c.J A U) (reduceTuple _ W x) := by
  rw [meet]
  refine Gets.mono ?_ inf_le_right
  rw [taps, gets_sup, gets_sup]
  refine ⟨?_, gets_flag hd hx (by linarith only [hA, (s.flag v).w_nonneg]) ha,
    gets_flag hd hx (sub_nonneg.mpr hA) hb⟩
  refine gets_all (basal hx _) fun i _ => gets_listen hd hx hu _ (hc i) fun _ _ => ?_
  simp [cipher, reduceTuple]

/-! ## Markers -/

theorem eventually_sized (F : Fold v.resPrime s.band) (hd : 0 ≤ d) (hu : 0 ≤ U) :
    ∀ᶠ b in ample v.resPrime, Sized F b d U := by
  have hs : ∀ᶠ b in ample v.resPrime,
      ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, m ≤ b.shifts := by
    simp only [eventually_all_finset]; exact fun _ _ _ _ => ample_shifts ..
  have hf : ∀ᶠ b in ample v.resPrime, ∀ D ∈ F.parts,
      (Strip.rect b D (d+U)).Flat D (d+U) :=
    (eventually_all_finset _).mpr fun _ _ => ample_rect _ _ (add_nonneg hd hu)
  filter_upwards [hs, hf] with b hs hf
  exact ⟨hs,hf⟩

theorem by_marker [Profiles] (h : Ready T) (hd : 0 ≤ d) (hu : 0 ≤ U) (hs : Sized F b d U)
    (hx : ∀ i, W.HasTapMod c d 0 (x i))
    (hf : ∀ τ, L.Feeds W c ⟨τ, s.band.scale κ h.pos⟩ (d+U) (x (.inl (s.slot τ)))) :
    Gets W c d (meet T F c.J A U) (reduceTuple _ W x) := by
  rw [meet]
  refine Gets.mono ?_ inf_le_left
  refine gets_all (basal hx _) fun D hD => gets_all (basal hx _) fun m hm =>
    gets_all (basal hx _) fun τ _ => ?_
  rw [want, gets_pull hd (basal hx _)]
  let y := x (.inl (s.slot τ))
  change Gets W c d _ (T.push W y)
  have h₀ : Gets W c d ⊥ (T.push W y) :=
    gets_bot.mpr ((hx _).send_exact fun i => (T.global i).toAddMonoidHom)
  let g := Strip.rect b D (d+U)
  have flat : g.Flat D (d+U) := hs.flat D hD
  have wants : g.Wants (freq v κ m) (s.band.scale κ h.pos) (d+U) := by
    refine ⟨flat.ceil, fun r _ hr => flat.onBand fun hmem => hr ?_⟩
    rw [freq, mul_assoc, Band.mul_mem_scale]
    exact F.tile_le hD hm ((D.mul_mem_scale ..).mpr hmem)
  refine (gets_cool hd h₀ (h.feeds (hs.shifts D hD m hm) (hf τ) wants)).mono ?_
  rw [T.jet_cool _ _ _ _ hd]
  obtain ⟨ho,hc⟩ := (Strip.le_rect (b := b) (D := D) hu).mp le_rfl
  refine T.jet_mono _ _ _ (ho.le fun r hr => (hc r (D.mem_pos hr)).trans ?_)
  rw [g.cool_apply hd, flat.of_mem hr, add_sub_cancel_left]
  exact le_max_right ..

end FlagOverlap
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Leaf
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Calibration.State.X_splice _root_.OAI.NumberTheory.Beal.Calibration.State.Z_splice _root_.OAI.NumberTheory.Beal.Calibration.State.scale_ask _root_.OAI.NumberTheory.Beal.Calibration.State.splice_splice _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.Fontaine.D_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.atShift_ξ _root_.OAI.NumberTheory.Beal.Jets.Fontaine.bracket_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_const _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_incl _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_xi _root_.OAI.NumberTheory.Beal.Jets.Fontaine.frob_br _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_dual _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_jet _root_.OAI.NumberTheory.Beal.Jets.Fontaine.snd_dual_param _root_.OAI.NumberTheory.Beal.Jets.Fontaine.θ_param _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_hi _root_.OAI.NumberTheory.Beal.NeutralSubstitution.logBand_lo _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Sensor.bandAt_scale _root_.OAI.NumberTheory.Beal.Sensor.bandAt_zero _root_.OAI.NumberTheory.Beal.Sensor.prob_scale _root_.OAI.NumberTheory.Beal.Sensor.ratio_bandAt _root_.OAI.NumberTheory.Beal.Sensor.ratio_scale _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.band_scale _root_.OAI.NumberTheory.Beal.WindowPrice.Mux.base_scale _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_add _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_ask _root_.OAI.NumberTheory.Beal.WindowPrice.TapList.view_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

variable [Profiles] {s : Spectral.Input K} {F : Fold v.resPrime s.band}

-- q852 port: OpenAI's ProbeCalculus.Definitions hides these bodies from importers (module system); this proof relies on that
seal OAI.NumberTheory.Beal.ProbeCalculus.Probe OAI.NumberTheory.Beal.ProbeCalculus.Probe.focus OAI.NumberTheory.Beal.ProbeCalculus.Probe.instLattice OAI.NumberTheory.Beal.ProbeCalculus.Probe.len OAI.NumberTheory.Beal.ProbeCalculus.Probe.pi OAI.NumberTheory.Beal.ProbeCalculus.Probe.prod OAI.NumberTheory.Beal.ProbeCalculus.Probe.pull OAI.NumberTheory.Beal.ProbeCalculus.Probe.read OAI.NumberTheory.Beal.ProbeCalculus.Probe.res OAI.NumberTheory.Beal.ProbeCalculus.Probe.shiftSeq OAI.NumberTheory.Beal.ProbeCalculus.Probe.tapSeq OAI.NumberTheory.Beal.ProbeCalculus.Probe.transfer OAI.NumberTheory.Beal.ProbeCalculus.Read OAI.NumberTheory.Beal.ProbeCalculus.Read.comap OAI.NumberTheory.Beal.ProbeCalculus.Read.cost OAI.NumberTheory.Beal.ProbeCalculus.Read.instOrderBot OAI.NumberTheory.Beal.ProbeCalculus.Read.instSemilatticeSup OAI.NumberTheory.Beal.ProbeCalculus.Read.Interp OAI.NumberTheory.Beal.ProbeCalculus.Read.raise OAI.NumberTheory.Beal.ProbeCalculus.Read.tapSeq OAI.NumberTheory.Beal.ProbeCalculus.Read.UB OAI.NumberTheory.Beal.ProbeCalculus.Samples OAI.NumberTheory.Beal.ProbeCalculus.World OAI.NumberTheory.Beal.ProbeCalculus.World.Assigns OAI.NumberTheory.Beal.ProbeCalculus.World.AtSeq OAI.NumberTheory.Beal.ProbeCalculus.World.Has OAI.NumberTheory.Beal.ProbeCalculus.World.Sees OAI.NumberTheory.Beal.ProbeCalculus.World.shiftSeq OAI.NumberTheory.Beal.ProbeCalculus.World.Typed in
theorem Ready.leafPack [IsGalois ℚ K] {g : Band → Strip b} {t : ℝ}
    (h : Ready T) (a : F.Active P 1 g t (1/2) (by norm_num)) (I : Sector) :
    Nonempty (L.LeafPack h.pos s I t (F.loss P)) := by
  let M := T.mark F I 1 g
  refine ⟨⟨v.resPrime.val ^ b.n, M.raw, M.floor, ?_, ?_⟩⟩
  · rw [Probe.cap_zero, M.len_raw, T.cap_mark a I le_rfl (by decide)]
    norm_num
  intro W x ht hf hp τ
  let D₀ := s.band.scale (κ/2) (div_pos h.pos (by norm_num))
  refine ScaledModel.RealizesProfile.of_cover (s := F.parts.sigma F.shifts)
    (f := fun i r => g i.1 (r / freq v κ i.2)) ?_
    (fun _ _ => (scaled_win h.pos _ _).toRadial) (D₀.window_up ..).toRadial ?_
  · rintro ⟨D, m⟩ hi
    obtain ⟨hd, hm⟩ := Finset.mem_sigma.mp hi
    apply (h.iff_realizesProfile (a.shifts_ok D hd m hm) (ht _) (hf _)).mp
    apply World.supplies_full.mpr
    have sl := (T.mark_le F (Q := M)).mp le_rfl D hd m hm τ
    exact (has_pull.mp (hp.mono (raw_mono sl))).2
  · intro r _
    by_cases hr : r ∈ D₀
    · obtain ⟨D, hd, m, hm, he⟩ := F.tile_cover ((Band.mem_scale ..).mp hr)
      refine ⟨⟨D,m⟩, Finset.mem_sigma.mpr ⟨hd,hm⟩, ?_⟩
      rw [D₀.up_of_mem _ _ hr, max_eq_right a.pos]
      apply le_of_eq
      symm
      apply (a.flat D hd).of_mem
      rw [Band.mem_scale]
      rw [tile, Band.mem_scale] at he
      rwa [show r / freq v κ m / (1/2) = r / (κ/2) / factor v.resPrime m by
        simp only [freq, factor, div_eq_mul_inv, mul_inv_rev, inv_inv]; ring]
    · obtain ⟨D, hd, m, hm, _⟩ := F.tile_cover s.band.lo_mem
      refine ⟨⟨D,m⟩, Finset.mem_sigma.mpr ⟨hd,hm⟩, ?_⟩
      rw [D₀.up_of_notMem _ _ hr]
      exact (g D).nonneg _

theorem eventually_leaf [IsGalois ℚ K] (h : Available v P) (F : Fold v.resPrime s.band) :
    ∀ᶠ t in atTop, ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ) (I : Sector),
      Nonempty (L.LeafPack hk s I t (F.loss P)) := by
  filter_upwards [F.eventually_active P 1 (1/2) (by norm_num)] with t ht
  obtain ⟨b, hb⟩ := ht.exists
  intro κ L hk I
  obtain ⟨T, hr⟩ := h L hk b
  exact Ready.leafPack (T := T) ⟨hk, hr⟩ hb I

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_FlagOverlap
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

variable [Profiles] {s : Spectral.Input K}

namespace FlagOverlap
open ScaledModel (overlapCoords)

variable {F : Fold v.resPrime s.band} {A U d : ℝ} {c : Cut} {N : ℕ} [NeZero N]

theorem build (h : Ready T)
    (hA : (s.flag v).w/2 ≤ A) (hu : 0 ≤ U) (hd : 0 ≤ d) (hs : Sized F b d U)
    {e : ℕ} (he : s.band.hi * U ≤ e * Real.log v.resPrime.val) (hb : e*2 ≤ b.n)
    (dvd : v.resPrime.val ^ (e*2) ∣ N)
    (hg : gain s v A (F.loss P) ≤ (meet T F c.J A U).cap) :
    Nonempty (L.FlagOverlap h.pos s c d A U (F.loss P) N) := by
  have bd := pow_dvd_pow v.resPrime.val hb
  obtain ⟨Q, hq, ceil⟩ := descend (A := A) (I := c.J) T hu hs.shifts he bd
  let R := Q.pull (lower dvd)
  have hc : gain s v A (F.loss P) ≤ R.cap := by
    unfold R
    rwa [cap_pull _ _ (surj_lower ..), ← cap_pull (lower bd) Q (surj_lower ..), hq]
  have via {W : World L.series} {x : overlapCoords s → W.Val (fun _ => 𝓞 K)}
      (hx : ∀ i, W.HasTapMod c d 0 (x i)) :
      Gets W c d R (reduceTuple _ W x) ↔
      Gets W c d (meet T F c.J A U) (reduceTuple _ W x) := by
    rw [← hq, gets_lower hd hx bd]
    exact gets_lower hd hx dvd
  refine ⟨⟨R.raw.shift (up d), ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [Probe.shift_tap, zero_add] using
      (Probe.shift_le_shift_iff (a := up d)).mpr R.floor
  · rw [add_comm d U, up_add, ← Probe.shift_tap]
    exact Probe.shift_le_shift_iff.mpr (ceil.pull hu _)
  · rw [Probe.cap, Probe.len_shift, add_sub_cancel_right, ← R.scale_cap]
    exact (scale_le _ _).mpr hc
  · intro W x hx hf
    exact (via hx).mpr (by_marker h hd hu hs hx hf)
  · intro W x hx hc ha hb
    exact (via hx).mpr (by_taps hd hu hA hx hc ha hb)

end FlagOverlap

open FlagOverlap

theorem flagOverlap [IsGalois ℚ K] (lower : Lower K)
    (s : Spectral.Input K) (v : FinPlace K) (A : ℝ) (hA : (s.flag v).w/2 ≤ A) :
    ∃ loss : ℝ, 0 ≤ loss ∧
    (∀ᶠ t in atTop, ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ) (I : Sector),
      Nonempty (L.LeafPack hk s I t loss)) ∧
    (∀ᶠ U in atTop, ∃ q : ℕ, 0 < q ∧
      ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ)
        (N : ℕ) [NeZero N] (_ : q ∣ N) (c : Cut) (d : ℝ) (_ : 0 ≤ d),
        Nonempty (L.FlagOverlap hk s c d A U loss N)) := by
  obtain ⟨P, hp⟩ := lower v
  obtain ⟨F⟩ := Fold.exists_fold v.resPrime s.band
  refine ⟨F.loss P, F.loss_nonneg P, eventually_leaf hp F, ?_⟩
  filter_upwards [eventually_ge_atTop 0, eventually_gain P F hA] with U hu hg
  obtain ⟨e, he⟩ := exists_nat_gt (s.band.hi * U / Real.log v.resPrime.val)
  rw [div_lt_iff₀ (log_prime_pos _)] at he
  refine ⟨v.resPrime.val ^ (e*2), pow_pos v.resPrime.prop.pos _, ?_⟩
  intro κ L hk N _ dvd c d hd
  obtain ⟨b, price, size, _, _, big⟩ :=
    (hg.and ((eventually_sized F hd hu).and (ample_ge _ 0 0 (e*2)))).exists
  obtain ⟨T, hr⟩ := hp L hk b
  exact FlagOverlap.build ⟨hk, hr⟩ hA hu hd size he.le big dvd (price T _)

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Sweep
attribute [-instance] _root_.OAI.NumberTheory.Beal.Jets.ample_neBot _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

/-! ## Sweep pack -/

open OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}

theorem sweep [Profiles] (lower : Lower K) (L : ScaledModel v κ) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1)
    (c : Cut) (B : Band) (simple : B.hi ≤ v.resPrime.val * B.lo)
    (H : ℝ) (pos : 0 < H) :
    Nonempty (L.SweepPack c B H) := by
  obtain ⟨P, av⟩ := lower v
  obtain ⟨b, T, h, room, _, _⟩ := available av L hk (need κ B H) 0 0
  exact ⟨Sweep.pack T ⟨hk, simple, pos.le, room⟩ c h hu⟩

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_Taper
attribute [-instance] _root_.OAI.NumberTheory.Beal.Jets.ample_neBot _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

theorem taper [Profiles] (lower : Lower K) (L : ScaledModel v κ) (hk : 0 < κ)
    (hu : v.abv (discr K) = 1)
    (a : Angle) (D : Band) (simple : D.hi ≤ v.resPrime.val * D.lo)
    (H : ℝ) (pos : 0 < H) (low : H * D.hi ≤ κ * Real.log v.resPrime.val)
    (N : ℕ) [NeZero N] (dvd : v.resPrime.val ^ 2 ∣ N) :
    Nonempty (L.TaperPack a D H N) := by
  obtain ⟨P, av⟩ := lower v
  obtain ⟨b, T, h, room, _, _⟩ := available av L hk (need κ D H) 0 0
  exact ⟨Taper.pack (T := T) ⟨h, ⟨hk, simple, pos.le, room⟩, low, dvd, hu⟩⟩

end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_LateGhost
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Build.listen_l _root_.OAI.NumberTheory.Beal.Jets.Build.listen_r
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ABC.Witt.W
open OAI.NumberTheory.Beal.Jets

variable {R T : Type} [CommRing R] [CommRing T]
variable {p : ℕ} [Fact p.Prime] {n m : ℕ}

lemma late_teich (h : n ≤ m+1) (x : R) :
    late (p := p) h (teich (Red.mk p x)) = Red.mk (p^n) (x ^ (p^m)) := by
  simpa using late_trunc (p := p) h (teich x)

end OAI.NumberTheory.ABC.Witt.W
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_StageRings
attribute [-instance] _root_.OAI.NumberTheory.Beal.Jets.Strip.instDistribLattice _root_.OAI.NumberTheory.Beal.Jets.Strip.instLattice _root_.OAI.NumberTheory.Beal.Jets.Strip.instMax _root_.OAI.NumberTheory.Beal.Jets.Strip.instMin _root_.OAI.NumberTheory.Beal.Jets.Strip.instOrderBot _root_.OAI.NumberTheory.Beal.Jets.Strip.instPartialOrder _root_.OAI.NumberTheory.Beal.Jets.ample_neBot _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.Strip.area_bot _root_.OAI.NumberTheory.Beal.Jets.Strip.bot_apply _root_.OAI.NumberTheory.Beal.Jets.Strip.inf_apply _root_.OAI.NumberTheory.Beal.Jets.Strip.sup_apply _root_.OAI.NumberTheory.Beal.Jets.Strip.tilt_zero _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.LocalModel.BoseImpl.π_select _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ScaledModel.av_cp _root_.OAI.NumberTheory.Beal.ScaledModel.cp_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.cp_one _root_.OAI.NumberTheory.Beal.ScaledModel.cp_zero _root_.OAI.NumberTheory.Beal.ScaledModel.sec_embedding _root_.OAI.NumberTheory.Beal.ScaledModel.sec_intCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_natCast _root_.OAI.NumberTheory.Beal.ScaledModel.sec_one _root_.OAI.NumberTheory.Beal.ScaledModel.sec_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.Transcendence.Arith NumberField
open OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (b : Budget v.resPrime)

lemma branch_def (τ : Gal(K/ℚ)) (j : Z.ι) (x : 𝓞 K) :
    branch Z b τ j x = Red.mk _ (Z.glob j (τ⁻¹ • x)) := by
  rw [branch, RingHom.comp_apply, RingHom.comp_apply]
  simp

end OAI.NumberTheory.Beal.Jets.Build
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_WittGerm
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Witt vectors of germs to germs of truncated Witt vectors

Simple infrastructure for local jet coefficient maps. We use dependent
ring families (the stage ring varies).
-/

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.ABC.Witt Filter

variable {ι : Type}
variable (u : Filter ι) (X : ι → Type) [∀ i, CommRing (X i)]

namespace GermRing

variable {X}

variable {u}

lemma cast_zero {n : ℕ} (h : ∀ i, (n : X i) = 0) :
    (n : GermRing u X) = 0 := by
  rw [← map_natCast (mk u), eq_zero]
  simpa only [Pi.natCast_apply] using Eventually.of_forall h

variable {Y : ι → Type} [∀ i, CommRing (Y i)]

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

private lemma descW_map (x : W p n (∀ i, X i)) :
    descW (W.map (mk u) x) = rawW x :=
  RingHom.liftOfSurjective_comp_apply ..

lemma witt_teich (x : ∀ i, X i) :
    witt (n := n) (WittVector.teichmuller p (mk u x)) =
      mk u (fun i => W.teich (x i)) := by
  change descW (W.teich (mk u x)) = _
  rw [← W.map_teich, descW_map, rawW]
  simp only [RingHom.comp_apply]
  refine congrArg (mk u) (funext fun i => W.map_teich (Pi.evalRingHom X i) x)

end GermRing
end OAI.NumberTheory.Beal.Jets
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Place
attribute [-instance] _root_.OAI.NumberTheory.Beal.Jets.Strip.instDistribLattice _root_.OAI.NumberTheory.Beal.Jets.Strip.instLattice _root_.OAI.NumberTheory.Beal.Jets.Strip.instMax _root_.OAI.NumberTheory.Beal.Jets.Strip.instMin _root_.OAI.NumberTheory.Beal.Jets.Strip.instOrderBot _root_.OAI.NumberTheory.Beal.Jets.Strip.instPartialOrder _root_.OAI.NumberTheory.Beal.Jets.ample_neBot _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Beal.Jets.Chart.len _root_.OAI.NumberTheory.Beal.Jets.Coeff.kill_ker _root_.OAI.NumberTheory.Beal.Jets.Coeff.loss_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_bot _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_one _root_.OAI.NumberTheory.Beal.Jets.Coeff.star_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.D_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.atShift_ξ _root_.OAI.NumberTheory.Beal.Jets.Fontaine.bracket_zero _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_const _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_incl _root_.OAI.NumberTheory.Beal.Jets.Fontaine.ev_xi _root_.OAI.NumberTheory.Beal.Jets.Fontaine.frob_br _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_dual _root_.OAI.NumberTheory.Beal.Jets.Fontaine.fst_jet _root_.OAI.NumberTheory.Beal.Jets.Fontaine.snd_dual_param _root_.OAI.NumberTheory.Beal.Jets.Fontaine.θ_param _root_.OAI.NumberTheory.Beal.Jets.Frame.F_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.block_bot _root_.OAI.NumberTheory.Beal.Jets.Frame.jet_bot _root_.OAI.NumberTheory.Beal.Jets.Prism.contacts_empty _root_.OAI.NumberTheory.Beal.Jets.Strip.area_bot _root_.OAI.NumberTheory.Beal.Jets.Strip.bot_apply _root_.OAI.NumberTheory.Beal.Jets.Strip.inf_apply _root_.OAI.NumberTheory.Beal.Jets.Strip.sup_apply _root_.OAI.NumberTheory.Beal.Jets.Strip.tilt_zero _root_.OAI.NumberTheory.Beal.Jets.down_modO _root_.OAI.NumberTheory.Beal.Jets.freq_zero _root_.OAI.NumberTheory.Beal.Jets.reduce_modO _root_.OAI.NumberTheory.Beal.LocalModel.BoseImpl.π_select _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.exact_std _root_.OAI.NumberTheory.Beal.NeutralSubstitution.Box.unitDet_std _root_.OAI.NumberTheory.Beal.ProbeCalculus.World.hasResidue_zero _root_.OAI.NumberTheory.Beal.Weighted.mem_overPrimes _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.premium _root_.OAI.NumberTheory.Beal.WindowPrice.Cmd.read _root_.OAI.NumberTheory.Beal.WindowPrice.Test.premium_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_add _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_run _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_sum _root_.OAI.NumberTheory.Beal.WindowPrice.Test.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.read_zero _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_one _root_.OAI.NumberTheory.Beal.WindowPrice.Win.slope_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.mem_pPlaces _root_.OAI.NumberTheory.Beal.Jets.Fontaine.v_abv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets.Build

open OAI.NumberTheory.Transcendence.Arith NumberField Filter OAI.NumberTheory.ABC.Witt

variable {K : Type} [Field K] [NumberField K]
variable {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) (b : Budget v.resPrime) {P : Prism v.resPrime K}

local notation "p" => v.resPrime.val
local notation "u" => Z.U.toFilter
local notation "G" => GermRing u
local notation "mk" => GermRing.mk u

private lemma sectionRed_def (k : ℕ) (x : OC v.resPrime) :
    sectionRed Z k x = mk (fun j => Red.mk k (Z.sec x j)) :=
  GermRing.map_mk _ _

private theorem exists_germ (h : P.Lifts) : ∃ φ, PlacedGerm (P := P) Z b φ := by
  let o : 𝓞 K →+* G (X Z b) := (mk).comp (RingHom.pi (fun _ => Over.r))
  let f : WittVector p (G (fun j => Red p (Z.R j))) →+* G (X Z b) :=
    (GermRing.map (fun _ => Over.l)).comp GermRing.witt
  obtain ⟨φ,ho,ht⟩ := h.lift (2*b.n) (GermRing.cast_zero (fun _ => Red.cast_self))
    (sectionRed Z p) o f
  refine ⟨φ, ho, fun {x} hx => ?_⟩
  obtain ⟨z,hz,he⟩ := ht x hx
  refine ⟨z,?_,he⟩
  unfold f at hz
  rw [hz, sectionRed_def, RingHom.comp_apply, GermRing.witt_teich, GermRing.map_mk]

private lemma evalHom_def (i : Slot v.resPrime K) (x : P.R) :
    evalHom Z b i x = mk (fun j => Red.mk _ (Z.sec (P.ev i x) j)) :=
  sectionRed_def Z _ _

private lemma eval_germ (h : P.Lifts) {φ} (hφ : PlacedGerm (P := P) Z b φ)
    (s : ℕ) (τ : Gal(K/ℚ)) :
    (GermRing.map (listen Z b s τ)).comp φ = evalHom Z b (s, emb v τ) := by
  apply h.hom_ext
  · refine ⟨b.n, ?_⟩
    rw [← Nat.cast_pow]
    exact GermRing.cast_zero (fun _ => Red.cast_self)
  · intro x
    rw [RingHom.comp_apply, hφ.of, GermRing.map_mk, evalHom_def, P.ev_of, GermRing.eq]
    refine Eventually.of_forall fun j => ?_
    rw [listen_r, branch_def, emb_apply, ← Z.sec_embedding]
    rfl
  · intro x hx
    obtain ⟨z,hz,he⟩ := hφ.teich hx
    have he' : P.ev (s, emb v τ) x = (z : ℂ_[p]) ^ (p ^ (2*b.n+s)) := by
      rw [pow_add, pow_mul, ← he (emb v τ)]
      simpa only [zero_add] using P.teich_consistent hx 0 s (emb v τ) (emb v τ)
    rw [RingHom.comp_apply, hz, GermRing.map_mk, evalHom_def, he', GermRing.eq]
    filter_upwards [Z.sec_pow z.property (p^(2*b.n+s))] with j hj
    rw [listen_l, late, W.late_teich, hj]

theorem place (h : P.Lifts) : ∃ C, Placed (P := P) Z b C := by
  obtain ⟨φ,hφ⟩ := exists_germ Z b h
  choose f hf using fun x => GermRing.surj _ (φ x)
  let C : Coeff Z.U P.R (X Z b) := {
    rep := f
    one := (GermRing.eq (y := 1)).mp (by rw [hf, map_one, map_one])
    add := fun x y => (GermRing.eq (y := f x + f y)).mp (by rw [hf, map_add, map_add, hf, hf])
    mul := fun x y => (GermRing.eq (y := f x * f y)).mp (by rw [hf, map_mul, map_mul, hf, hf])
  }
  refine ⟨C, ⟨?_, ?_, ?_⟩⟩
  · intro x
    simpa only [lit_modO] using GermRing.eq.mp ((hf _).trans (hφ.of x))
  · intro x hx hne
    obtain ⟨z,hz,he⟩ := hφ.teich hx
    refine ⟨z, z.property, ?_, ?_, GermRing.eq.mp ((hf _).trans hz)⟩
    · intro h0
      exact P.teich_ne hx hne (0, emb v 1)
        (by rw [he, h0, zero_pow (pow_ne_zero _ v.resPrime.prop.ne_zero)])
    · intro i
      rw [P.teich_w hx i (0, i.2), Prism.w, he, norm_pow, Real.log_pow]
      simp
  · intro s τ
    have := DFunLike.congr_fun (eval_germ Z b h hφ s τ) (P.eta (s, emb v τ))
    rw [RingHom.comp_apply, ← hf, GermRing.map_mk, evalHom_def,
      P.ev_eta_self, GermRing.eq] at this
    simpa using this

end OAI.NumberTheory.Beal.Jets.Build
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_Lower
attribute [-instance] _root_.OAI.NumberTheory.Beal.Jets.Strip.instDistribLattice _root_.OAI.NumberTheory.Beal.Jets.ample_neBot _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Filter NumberField Build

namespace Build

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
variable {v : FinPlace K} {κ : ℝ}

variable (Z : ScaledModel v κ) [Z.WindowLaws] (hκ : 0 < κ) (b : Budget v.resPrime)

variable {Z hκ b}
variable {s : Slot v.resPrime K}

local notation "G" => ghost Z hκ b

variable {P : Prism v.resPrime K} {C : Coeff Z.U P.R (X Z b)}

variable (hκ)

private lemma realized (hC : Placed Z b C) : Realized (assemble hκ hC) := by
  intro n hn τ g W c x ht ha
  let l (j : Z.ι) (z : 𝓞 K) := lit Z b j (modO _ z)
  let y := τ⁻¹ • x
  let z : W.Val Z.R := fun j ω => Z.glob j (y j ω)
  change W.Has ((G (n, emb v τ) c.J g).raw.focus c.I 0) (fun j ω => l j (x j ω)) ↔ _
  have ty : W.Typed c.I y := ht.map (fun _ => (τ⁻¹ • ·))
  have ay : W.At 0 y := ha.map (fun _ => (τ⁻¹ • ·))
  have em : (reindex v).symm (emb v τ) = τ := (reindex v).symm_apply_apply τ
  rw [ghost, dite_eq_left (show (n, emb v τ).1 ≤ b.shifts from hn), em, BProbe.raw_pull,
      ← Probe.pull_focus _ _ _ c.le, World.has_pull,
      and_iff_right (World.has_tap.mpr ⟨ht.map l, ha.map l⟩)]
  have e : (fun j ω => (listen Z b n τ j).toAddMonoidHom (l j (x j ω))) =
      fun j ω => (Red.mk _).toAddMonoidHom (z j ω) := by
    funext j ω
    change listen _ _ _ _ _ (lit _ _ _ (modO _ _)) = _
    rw [lit_modO, listen_r, branch_def]
    rfl
  rw [e]
  have hp := (high Z hκ b hn).has_focus c g z
  rw [and_iff_right (World.has_tap.mpr ⟨ty.map _,ay.map _⟩)] at hp
  rw [← hp]
  exact ⟨fun h => ⟨ty,ay,h⟩, fun h => h.has⟩

end Build

/-- The lower jet theorem. The hypotheses are two other components:
the profile laws, and the arithmetic prisms. -/
theorem lower [Profiles] (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (h : Prisms K) : Lower K := by
  intro v
  obtain ⟨P,hP⟩ := h v.resPrime
  refine ⟨P, ?_⟩
  intro κ Z hκ b
  obtain ⟨_,hC⟩ := place Z b hP
  exact ⟨_, realized hκ hC⟩

end OAI.NumberTheory.Beal.Jets
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_FontaineWitt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

theorem nonempty_fontaine (p : Nat.Primes) : Nonempty (Fontaine p) :=
  ⟨WittBuild.model p⟩

end OAI.NumberTheory.Beal.Jets
end
end

section
-- module Solutions.OAIQ852BL.Beal_Jets_PrismConstruction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

open NumberField

namespace Fontaine

variable {p : Nat.Primes} (F : Fontaine p)
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-! ## First-order formula -/

open DualNumber TrivSqZeroExt

/-! ## Prism -/

variable (K)

lemma lifts : (F.prism K).Lifts where
  lift m A B _ _ hp c o f := by
    obtain ⟨g,hg⟩ := F.lift m hp c
    refine ⟨F.pair (f.comp g) o, F.pair_const _ _, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,hθ⟩ := hg y hy
    refine ⟨z,(F.pair_incl ..).trans (congrArg f hz), fun σ => (F.ev_incl ..).trans ?_⟩
    rw [F.atShift_T _ hy, hθ, pow_zero, pow_one]
  hom_ext hp f g ho ht := by
    have h := F.hom_ext hp (f.comp (F.incl K)) (g.comp (F.incl K)) (fun x hx =>
      ht _ ⟨x,hx,rfl⟩)
    exact F.pair_ext (RingHom.congr_fun h) ho

end Fontaine

/-- The coefficient prisms for the local jet construction. -/
theorem prisms (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] : Prisms K := by
  intro p
  obtain ⟨F⟩ := nonempty_fontaine p
  exact ⟨_, F.lifts K⟩

end OAI.NumberTheory.Beal.Jets
end
end

section
-- module Solutions.OAIQ852BL.Beal_JetBounds_LocalJets
attribute [-instance] _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Jets

theorem jets [Profiles] (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] :
    JetAPI K := by
  have h := lower K (prisms K)
  exact {
    taper := fun L => taper h L
    sweep := fun L => sweep h L
    flagOverlap := flagOverlap h
    realizesProfile_frob := fun hk hu _ hw hl _ _ _ hx => (realizesProfile_frob_iff h hk hu hw hl).mp hx
    feeds_frob := fun hk hu _ hw _ _ _ ha ht hl le _ _ _ hx hy =>
      feeds_frob h hk hu hw ha ht hl le hx hy
    covers := fun hk hu _ _ _ _ ht hc hl _ _ _ hx => covers h hk hu ht hc hl hx
  }

end OAI.NumberTheory.Beal.Jets
end

section
-- module Solutions.OAIQ852BL.Beal_PrimeEstimate_Laplace
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Laplace transforms used for PNT

We transfer the integral formula on ℒ-series to log scale. Applied to constant
coefficients and von Mangoldt, this allows us to handle the zeta function and
its logarithmic derivative somewhat in parallel.
-/

section
noncomputable section

open MeasureTheory Complex Set Filter Asymptotics

namespace OAI.NumberTheory.Beal.PrimeEstimate

variable {f g : ℝ → ℝ} {a C D : ℝ} {s : ℂ}

lemma Growth.nonneg (h : Growth f a C) : 0 ≤ C := by
  simpa using (abs_nonneg _).trans (h.bound 0 le_rfl)

lemma Growth.bound_mul (h : Growth f a C) (s : ℂ) (x : ℝ) (hx : 0 ≤ x) :
    ‖(f x : ℂ) * exp (-s*x)‖ ≤ C * Real.exp ((a-s.re)*x) := by
  rw [norm_mul,norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,neg_re,norm_real, Real.norm_eq_abs,
    sub_eq_add_neg, add_mul, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.bound x hx) (by positivity)

lemma Growth.integrable (h : Growth f a C) (hs : a < s.re) :
    Integrable (fun x : ℝ => (f x : ℂ) * exp (-s*x)) (volume.restrict (Ioi 0)) := by
  have hm := h.meas
  exact ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0).integrable.const_mul C).mono'
    (by fun_prop) ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => h.bound_mul s x hx.le)

lemma Growth.norm_lap (h : Growth f a C) (hs : a < s.re) :
    ‖lap f s‖ ≤ C / (s.re - a) := by
  apply (norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0).integrable.const_mul C)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => h.bound_mul s x hx.le)).trans
  rw [integral_const_mul,integral_exp_mul_Ioi (sub_neg.mpr hs), mul_zero, Real.exp_zero,
    neg_div, ← div_neg, neg_sub, mul_one_div]

lemma Growth.differentiable (h : Growth f a C) (hs : a < s.re) :
    DifferentiableAt ℂ (lap f) s := by
  have hm := h.meas
  let b := (s.re-a)/4
  have hb : 0 < b := by unfold b; linarith
  have hn : {z : ℂ | a + 2*b < z.re} ∈ nhds s :=
    (isOpen_lt continuous_const continuous_re).mem_nhds
      (show a + 2*b < s.re by unfold b; linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z x => (f x : ℂ) * exp (-z*x)) hn
    (Eventually.of_forall fun _ => ?_) (h.integrable hs)
    (F' := fun z x => (f x : ℂ) * exp (-z*x) * (-(x : ℂ))) ?_ ?_
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) 0).integrable.const_mul (C/b))
    ?_).2.differentiableAt
  · fun_prop
  · fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx z hz
    change 0 < x at hx
    change a + 2 * b < z.re at hz
    have hc := h.nonneg
    rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hx.le]
    have hx' : x ≤ b⁻¹ * Real.exp (b*x) :=
      (le_inv_mul_iff₀ hb).mpr (by linarith [Real.add_one_le_exp (b*x)])
    calc
      _ ≤ (C * Real.exp ((a-z.re)*x)) * (b⁻¹ * Real.exp (b*x)) :=
        mul_le_mul (h.bound_mul z x hx.le) hx' hx.le (by positivity)
      _ = C/b * Real.exp ((a-z.re+b)*x) := by rw [add_mul, Real.exp_add]; ring
      _ ≤ C/b * Real.exp (-b*x) := by gcongr; linarith
  · refine Eventually.of_forall fun x z _ => ?_
    simpa [← mul_assoc] using
      (((hasDerivAt_id' z).neg.mul_const (x : ℂ)).cexp.const_mul (f x : ℂ))

lemma Growth.sub (hf : Growth f a C) (hg : Growth g a D) :
    Growth (fun x => f x - g x) a (C+D) :=
  ⟨hf.meas.sub hg.meas, fun x hx => by
    rw [add_mul]; exact (abs_sub _ _).trans (add_le_add (hf.bound x hx) (hg.bound x hx))⟩

lemma growth_exp : Growth Real.exp 1 1 :=
  ⟨Real.measurable_exp, fun x _ => by rw [abs_of_pos (Real.exp_pos _), one_mul, one_mul]⟩

lemma lap_sub_exp (hf : Growth f 1 C) (hs : 1 < s.re) :
    lap (fun x => f x - Real.exp x) s = lap f s - 1/(s-1) := by
  have he : lap Real.exp s = 1/(s-1) := by
    have he (x : ℝ) : (Real.exp x : ℂ) * exp (-s * x) = exp ((1-s)*x) := by
      rw [ofReal_exp, ← exp_add]
      congr 1
      ring
    simp_rw [lap, he]
    rw [integral_exp_mul_complex_Ioi (by simpa using hs)]
    rw [← neg_sub s 1]
    simp only [ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq]
  rw [← he]
  unfold lap
  simp only [ofReal_sub, sub_mul]
  exact integral_sub (hf.integrable hs) (growth_exp.integrable hs)

lemma lseries_lap (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (hf : Growth f 1 C)
    (he : ∀ x, f x = ∑ k ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, c k) (hs : 1 < s.re) :
    LSeries (fun n => (c n : ℂ)) s = s * lap f s := by
  have hi : Real.exp '' Ioi 0 = Ioi 1 := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact Real.one_lt_exp_iff.mpr hx
    · intro (ht : 1 < t)
      exact ⟨Real.log t,Real.log_pos ht,Real.exp_log (by linarith)⟩
  rw [LSeries_eq_mul_integral_of_nonneg c zero_le_one hs _ hc, ← hi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  · congr 1
    unfold lap
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    rw [abs_of_pos (Real.exp_pos _), real_smul, he, ofReal_sum, mul_left_comm,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
      ← ofReal_log (Real.exp_pos x).le, Real.log_exp, ofReal_exp, ← exp_add]
    rw [show (x : ℂ) + (x : ℂ)* -(s+1) = -s*x by ring]
  · refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h := hf.bound _ (Real.log_nonneg hn')
    rw [he,one_mul,Real.exp_log (by linarith), Nat.floor_natCast] at h
    simpa [Real.norm_eq_abs] using h

end OAI.NumberTheory.Beal.PrimeEstimate
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_PrimeEstimate_Right
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Right half-plane ingredients for the zero-free strip -/

section
noncomputable section

open Complex Filter ArithmeticFunction Chebyshev
open scoped ArithmeticFunction.Moebius

namespace OAI.NumberTheory.Beal.PrimeEstimate

variable {s : ℂ}

lemma growth_A : Growth A 1 1 := by
  unfold A
  refine ⟨by fun_prop, fun x _ => ?_⟩
  rw [abs_of_nonneg (by positivity),one_mul,one_mul]
  exact Nat.floor_le (by positivity)

lemma growth_floorErr : Growth (fun x => A x - Real.exp x) 0 1 := by
  refine ⟨growth_A.meas.sub Real.measurable_exp, fun x _ => ?_⟩
  rw [zero_mul,Real.exp_zero,one_mul,A]
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one (Real.exp x)],
    by linarith [Nat.floor_le (Real.exp_pos x).le]⟩

lemma A_series (hs : 1 < s.re) : LSeries 1 s = s * lap A s := by
  have h := lseries_lap (fun _ => 1) (fun _ => zero_le_one) growth_A (by simp [A]) hs
  simp only [ofReal_one] at h
  exact h

lemma F_diff (hs : 0 < s.re) : DifferentiableAt ℂ F s :=
  differentiableAt_id.mul (differentiableAt_const _ |>.add
    ((differentiableAt_id.sub_const _).mul (growth_floorErr.differentiable hs)))

lemma F_bound (hs : 1/2 ≤ s.re) : ‖F s‖ ≤ ‖s‖ * (1 + (‖s‖ + 1) * 2) := by
  rw [F,norm_mul]
  gcongr
  apply (norm_add_le ..).trans
  rw [norm_one,norm_mul]
  gcongr
  · simpa using norm_sub_le s 1
  · exact (growth_floorErr.norm_lap (by linarith)).trans
      ((div_le_iff₀ (by linarith)).mpr (by linarith))

lemma sub_one_ne (hs : 1 < s.re) : s-1 ≠ 0 := by
  intro h
  rw [sub_eq_zero.mp h,one_re] at hs
  exact lt_irrefl _ hs

lemma F_eq (hs : 1 < s.re) : F s = (s-1) * riemannZeta s := by
  rw [← LSeries_one_eq_riemannZeta hs, A_series hs, F, lap_sub_exp growth_A hs]
  have := sub_one_ne hs
  field_simp
  ring

lemma F_ne (hs : 1 < s.re) : F s ≠ 0 := by
  rw [F_eq hs]
  exact mul_ne_zero (sub_one_ne hs) (riemannZeta_ne_zero_of_one_lt_re hs)

lemma W_eq (hs : 1 < s.re) : W s = 1/(s-1) - logDeriv F s := by
  have he : F =ᶠ[nhds s] (fun z => (z-1)*riemannZeta z) :=
    Eventually.mono ((isOpen_lt continuous_const continuous_re).mem_nhds hs) (fun _ h => F_eq h)
  have hL : logDeriv F s = logDeriv (fun z => (fun z => z-1) z * riemannZeta z) s := by
    rw [logDeriv_apply,logDeriv_apply,he.deriv_eq,F_eq hs]
  rw [W,LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,hL,
    logDeriv_mul (f := fun z => z - 1) s (sub_one_ne hs) (riemannZeta_ne_zero_of_one_lt_re hs) (by fun_prop)
      (differentiableAt_riemannZeta (sub_ne_zero.mp (sub_one_ne hs))),
    logDeriv_apply,logDeriv_apply,deriv_sub_const,deriv_id'']
  ring

lemma growth_psi : Growth (fun x => ψ (Real.exp x)) 1 (Real.log 4 + 4) := by
  refine ⟨psi_mono.measurable.comp Real.measurable_exp, ?_⟩
  intro x _
  rw [abs_of_nonneg (psi_nonneg _),one_mul]
  exact psi_le_const_mul_self (Real.exp_pos x).le

lemma W_lap (hs : 1 < s.re) : W s = s * lap (fun x => ψ (Real.exp x)) s := by
  apply lseries_lap _ (fun _ => vonMangoldt_nonneg) growth_psi _ hs
  intro x
  rw [psi, ← Finset.Icc_succ_left_eq_Ioc]
  rfl

lemma growth_error : Growth error 1 (Real.log 4 + 4 + 1) := growth_psi.sub growth_exp

lemma D_eq (hs : 1 < s.re) : D s = W s - 1/(s-1) - 1 := by rw [W_eq hs,D]; ring

lemma D_lap (hs : 1 < s.re) : D s = s * lap error s := by
  unfold error
  rw [D_eq hs,W_lap hs,lap_sub_exp growth_psi hs]
  have := sub_one_ne hs
  field_simp
  ring

lemma D_diff (hs : 0 < s.re) (hne : F s ≠ 0) : DifferentiableAt ℂ D s := by
  have hd : DifferentiableOn ℂ F {s | 0 < s.re} :=
    fun _ h => (F_diff h).differentiableWithinAt
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  exact (differentiableAt_const _).sub
    (((hd.deriv ho).differentiableAt (ho.mem_nhds hs)).div (F_diff hs) hne)

lemma term_re (g : ℕ → ℝ) (s : ℂ) (n : ℕ) :
    (LSeries.term (fun n => (g n : ℂ)) s n).re =
      if n = 0 then 0 else (g n / (n : ℝ)^s.re) * Real.cos (Real.log n * s.im) := by
  rw [LSeries.term_def]
  split
  · rfl
  · rename_i hn
    have hn' : (0:ℝ) < n := by positivity
    rw [cpow_def_of_ne_zero (by exact_mod_cast hn), div_eq_mul_inv, ← exp_neg, mul_re,
      ofReal_re, ofReal_im, zero_mul, sub_zero, exp_re, ← ofReal_natCast,
      ← ofReal_log hn'.le, Real.rpow_def_of_pos hn', neg_re, neg_im, Real.cos_neg,
      Real.exp_neg, mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,zero_mul,sub_zero,add_zero]
    ring

lemma norm_series_le (g : ℕ → ℝ) {f : ℕ → ℂ} (hfg : ∀ n, ‖f n‖ ≤ g n)
    (hf : LSeriesSummable f s)
    (hg : LSeriesSummable (fun n => (g n : ℂ)) s.re) :
    ‖LSeries f s‖ ≤ ‖LSeries (fun n => (g n : ℂ)) s.re‖ := by
  unfold LSeriesSummable at hf hg
  unfold LSeries
  refine ((norm_tsum_le_tsum_norm hf.norm).trans ?_).trans (re_le_norm _)
  rw [re_tsum hg]
  refine hf.norm.tsum_le_tsum (fun n => ?_) (reCLM.summable hg)
  rw [term_re, LSeries.norm_term_eq]
  simp only [ofReal_re,ofReal_im,mul_zero,Real.cos_zero,mul_one]
  split
  · exact le_rfl
  · exact div_le_div_of_nonneg_right (hfg n) (by positivity)

lemma W_bound (hs : 1 < s.re) :
    ‖W s‖ ≤ s.re * ((Real.log 4 + 4) / (s.re - 1)) := by
  have hs' : 1 < (s.re : ℂ).re := hs
  have hw : ‖W s‖ ≤ ‖W s.re‖ :=
    norm_series_le _ (fun n => by simp [abs_of_nonneg vonMangoldt_nonneg])
      (LSeriesSummable_vonMangoldt hs) (LSeriesSummable_vonMangoldt hs')
  rw [W_lap hs',norm_mul,norm_real,Real.norm_of_nonneg (by linarith)] at hw
  exact hw.trans (mul_le_mul_of_nonneg_left (growth_psi.norm_lap hs') (by linarith))

lemma D_bound (hs : 1 < s.re) (hs₂ : s.re ≤ 2) : ‖D s‖ ≤ 20 / (s.re - 1) := by
  have hW : ‖W s‖ ≤ 16 / (s.re - 1) := by
    refine (W_bound hs).trans ?_
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by linarith)
    calc
       _ ≤ 2 * 8 := mul_le_mul hs₂
          (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)])
          (by positivity) (by norm_num)
       _ = _ := by norm_num
  have h₁ : ‖1/(s-1)‖ ≤ 1 / (s.re - 1) := by
    rw [norm_div,norm_one]
    exact one_div_le_one_div_of_le (by linarith) (by simpa using re_le_norm (s-1))
  rw [D_eq hs]
  apply (norm_sub_le ..).trans
  rw [norm_one]
  apply (add_le_add ((norm_sub_le ..).trans (add_le_add hW h₁)) le_rfl).trans
  have h : 0 < s.re - 1 := by linarith
  field_simp
  linarith

lemma F_lower (hs : 1 < s.re) (hs₂ : s.re ≤ 2) :
    (s.re - 1)^2 ≤ 2 * ‖F s‖ := by
  let f (n : ℕ) := (μ n : ℂ)
  have hs' : 1 < (s.re : ℂ).re := hs
  have h : ‖LSeries f s‖ ≤ ‖LSeries 1 s.re‖ := by
    have e : (fun _ : ℕ => ((1 : ℝ) : ℂ)) = 1 := by ext; simp
    rw [← e]
    refine norm_series_le _ (fun n => ?_) (LSeriesSummable_moebius_iff.mpr hs) ?_
    · dsimp [f]
      norm_cast
      exact abs_moebius_le_one
    · rw [e]
      exact LSeriesSummable_one_iff.mpr hs'
  have hpos : 0 < s.re - 1 := sub_pos.mpr hs
  have h₂ : ‖LSeries f s‖ * (s.re-1) ≤ 2 := by
    rw [← le_div_iff₀ hpos]
    apply h.trans
    rw [A_series hs',norm_mul,norm_real,Real.norm_of_nonneg (by linarith)]
    simpa [div_eq_mul_inv] using
      mul_le_mul hs₂ (growth_A.norm_lap hs') (norm_nonneg _) (by norm_num)
  have he : F s * LSeries f s = s-1 := by
    rw [F_eq hs,← LSeries_one_eq_riemannZeta hs,mul_assoc]
    unfold f
    rw [LSeries_one_mul_Lseries_moebius hs,mul_one]
  calc
    _ ≤ ‖s-1‖ * (s.re-1) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by simpa using re_le_norm (s-1)) hpos.le
    _ = (‖LSeries f s‖ * (s.re-1)) * ‖F s‖ := by rw [← he,norm_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)

/-- de la Vallée Poussin positivity. -/
lemma three_four_one {σ : ℝ} (hs : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (W ⟨σ,0⟩).re + 4 * (W ⟨σ,t⟩).re + (W ⟨σ,2*t⟩).re := by
  let f (n : ℕ) := (Λ n : ℂ)
  have h (u : ℝ) : HasSum (fun n => (LSeries.term f ⟨σ,u⟩ n).re) (W ⟨σ,u⟩).re :=
    reCLM.hasSum (show Summable (LSeries.term f ⟨σ,u⟩) from
      LSeriesSummable_vonMangoldt hs).hasSum
  rw [← ((((h 0).mul_left 3).add ((h t).mul_left 4)).add (h (2*t))).tsum_eq]
  apply tsum_nonneg
  intro n
  simp only [f,term_re,mul_zero,Real.cos_zero,mul_one]
  split
  · norm_num
  · rw [mul_left_comm _ 2, Real.cos_two_mul]
    have hnn : 0 ≤ Λ n / (n : ℝ)^σ :=
      div_nonneg vonMangoldt_nonneg (by positivity)
    exact (show 0 ≤ Λ n / (n : ℝ)^σ * (2 * (1 + Real.cos (Real.log n*t))^2)
      from mul_nonneg hnn (by positivity)).trans (by apply le_of_eq; ring)

end OAI.NumberTheory.Beal.PrimeEstimate
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_PrimeEstimate_Inversion
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # smoothed Perron on log scale, via Fourier inversion -/

section
noncomputable section

open MeasureTheory FourierTransform Convolution Complex Filter Set
open scoped Real

namespace OAI.NumberTheory.Beal.PrimeEstimate

lemma error_ii (a b : ℝ) : IntervalIntegrable error volume a b :=
  (Chebyshev.psi_mono.comp Real.exp_monotone).intervalIntegrable.sub
    (Real.continuous_exp.intervalIntegrable _ _)

lemma smooth_cont : Continuous smooth :=
  intervalIntegral.continuous_primitive error_ii 0

variable {σ : ℝ}

private lemma weight_transform (f : ℝ → ℝ) (σ t : ℝ) :
    𝓕 (weight f σ) t = lap f ⟨σ,2*π*t⟩ := by
  rw [Real.fourier_eq', lap, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext x
  simp only [weight,smul_eq_mul,Real.inner_apply]
  by_cases h : x ∈ Ioi 0
  · rw [indicator_of_mem h,indicator_of_mem h,mul_left_comm,← exp_add,mk_eq_add_mul_I]
    congr 2
    push_cast
    ring
  · rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]

private lemma weight_int_error (h : 1 < σ) : Integrable (weight error σ) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr (growth_error.integrable h)

private lemma weight_int_one (h : 1 < σ) : Integrable (weight (fun _ => 1) σ) := by
  have hone : Growth (fun _ => 1) 0 1 := ⟨measurable_const, by simp⟩
  exact (integrable_indicator_iff measurableSet_Ioi).mpr
    (hone.integrable (show 0 < σ by linarith))

private lemma u_int (h : 1 < σ) : Integrable (u σ) :=
  (weight_int_error h).integrable_convolution _ (weight_int_one h)

private lemma u_apply {x : ℝ} (σ : ℝ) (hx : 0 ≤ x) :
    u σ x = smooth x * exp (-(σ : ℂ)*x) := by
  rw [u,convolution_def,smooth,intervalIntegral.integral_of_le hx,
    integral_Ioc_eq_integral_Ioo,← integral_complex_ofReal,← integral_mul_const,
    ← integral_indicator measurableSet_Ioo]
  congr 1
  funext t
  simp only [ContinuousLinearMap.mul_apply', weight,indicator,mem_Ioi,mem_Ioo,sub_pos,
    ofReal_one,one_mul]
  split_ifs with h₁ h₂ <;> try simp_all
  rw [mul_assoc,← exp_add]
  ring_nf

private lemma u_cont {x : ℝ} (σ : ℝ) (hx : 0 < x) : ContinuousAt (u σ) x :=
  ((continuous_ofReal.comp smooth_cont).continuousAt.mul (show ContinuousAt
      (fun t : ℝ => exp (-(σ : ℂ)*t)) x by fun_prop)).congr
    ((eventually_ge_nhds hx).mono fun _ h => (u_apply σ h).symm)

lemma line_ne {s : ℂ} (hs : 0 < s.re) : s ≠ 0 := by
  intro he; rw [he,zero_re] at hs; exact lt_irrefl _ hs

private lemma lap_one {s : ℂ} (hs : 0 < s.re) : lap (fun _ => 1) s = 1/s := by
  unfold lap
  simp only [ofReal_one,one_mul]
  rw [integral_exp_mul_complex_Ioi (by simpa using hs),
    ofReal_zero,mul_zero,exp_zero,neg_div_neg_eq]

private lemma transform (h : 1 < σ) (t : ℝ) :
    𝓕 (u σ) t = kernel ⟨σ,2*π*t⟩ := by
  have hs : 0 < (⟨σ,2*π*t⟩ : ℂ).re := (show 0 < σ by linarith)
  rw [u,Real.fourier_mul_convolution_eq (weight_int_error h) (weight_int_one h),
    weight_transform,weight_transform,kernel,D_lap h,lap_one hs]
  have := line_ne hs
  field_simp

lemma norm_sq_mk (x y : ℝ) : ‖(⟨x,y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← normSq_eq_norm_sq,normSq_apply]
  ring

lemma kernel_right (h : 1 < σ) (h₂ : σ ≤ 2) (v : ℝ) :
    ‖kernel ⟨σ,v⟩‖ ≤ (20/(σ-1)) / (1+v^2) := by
  rw [kernel,norm_div,norm_pow,norm_sq_mk]
  exact div_le_div₀ (div_nonneg (by norm_num) (by linarith)) (D_bound h h₂) (by positivity)
    (add_le_add (by nlinarith) le_rfl)

lemma line_cont (σ : ℝ) : Continuous (fun v : ℝ => (⟨σ,v⟩ : ℂ)) := by
  simp only [mk_eq_add_mul_I]
  fun_prop

lemma kernel_cont (h : 1 < σ) : Continuous (fun v => kernel ⟨σ,v⟩) := by
  refine continuous_iff_continuousAt.mpr fun v => ?_
  have hs : 0 < (⟨σ,v⟩ : ℂ).re := zero_lt_one.trans h
  exact (((D_diff hs (F_ne h)).continuousAt.div (continuousAt_id.pow _) (pow_ne_zero _ (line_ne hs))).comp
    (line_cont σ).continuousAt)

lemma kernel_int (h : 1 < σ) (h₂ : σ ≤ 2) : Integrable (fun v => kernel ⟨σ,v⟩) :=
  (integrable_inv_one_add_sq.const_mul (20/(σ-1))).mono'
    (kernel_cont h).aestronglyMeasurable
    (Eventually.of_forall fun v => by simpa only [div_eq_mul_inv] using kernel_right h h₂ v)

lemma integrand_norm (x : ℝ) (s : ℂ) :
    ‖integrand x s‖ = Real.exp ((s.re-1)*x) * ‖kernel s‖ := by
  simp [integrand, norm_exp, mul_re]

lemma integrand_int (h : 1 < σ) (h₂ : σ ≤ 2) (x : ℝ) :
    Integrable (fun v => integrand x ⟨σ,v⟩) :=
  ((kernel_int h h₂).norm.const_mul (Real.exp ((σ-1)*x))).mono'
    ((((line_cont σ).sub continuous_const).mul continuous_const).cexp.mul
      (kernel_cont h)).aestronglyMeasurable
    (Eventually.of_forall fun _ => (integrand_norm _ _).le)

lemma inversion {x : ℝ} (hx : 0 < x) (h : 1 < σ) (h₂ : σ ≤ 2) :
    ((Real.exp (-x) * smooth x : ℝ) : ℂ) =
      |(2*π)⁻¹| • ∫ v : ℝ, integrand x ⟨σ,v⟩ := by
  have hi : Integrable (𝓕 (u σ)) := by
    rw [funext (transform h)]
    exact (kernel_int h h₂).comp_mul_left' (by positivity)
  have he : ((Real.exp (-x) * smooth x : ℝ) : ℂ) = exp (((σ : ℂ)-1)*x) * u σ x := by
    rw [u_apply σ hx.le, mul_left_comm, ← exp_add]
    push_cast
    ring_nf
  rw [he, ← (u_int h).fourierInv_fourier_eq hi (u_cont σ hx), Real.fourierInv_eq',
    ← integral_const_mul, ← Measure.integral_comp_mul_left]
  congr 1
  funext v
  rw [transform h,integrand,smul_eq_mul,← mul_assoc,← exp_add]
  congr 2
  rw [Real.inner_apply,mk_eq_add_mul_I]
  push_cast
  ring

end OAI.NumberTheory.Beal.PrimeEstimate
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_PrimeEstimate_Disk
attribute [-instance] _root_.OAI.NumberTheory.Beal.Eisenstein.instEuclideanDomain _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Local logarithmic derivative bounds

Classical ingredients of the de la Vallée Poussin argument. We can get a
one-sided bound, saving the contribution of any one nearby zero, by an induction:
divide off the zero; the disk norm / value-at-center ratio drops by a factor ≥2.
When there are no zeros nearby, just use Borel–Carathéodory on a log.
-/

noncomputable section

open Complex Metric

namespace OAI.NumberTheory.Beal.PrimeEstimate

variable {f : ℂ → ℂ} {c : ℂ} {R L : ℝ}

/-- Full derivative bound in the zero-free case. -/
theorem disk_free (hR : 0 < R) (hL : 0 < L)
    (hf : DifferentiableOn ℂ f (ball c R)) (hn : ∀ z ∈ ball c R, f z ≠ 0)
    (hb : ∀ z ∈ ball c R, ‖f z‖ ≤ Real.exp L * ‖f c‖)
    {z : ℂ} (hz : dist z c ≤ R/4) :
    ‖logDeriv f z‖ ≤ 16 * L / R := by
  have hc : c ∈ ball c R := mem_ball_self hR
  have hd : DifferentiableOn ℂ (logDeriv f) (ball c R) :=
    (hf.deriv isOpen_ball).div hf hn
  obtain ⟨g,hc0,hg⟩ := hd.isExactOn_ball.with_val_at c 0
  have hgd : DifferentiableOn ℂ g (ball c R) :=
    fun w hw => (hg w hw).differentiableAt.differentiableWithinAt
  have hlog : Set.EqOn (logDeriv f) (logDeriv (fun w => exp (g w))) (ball c R) := by
    intro w hw
    symm
    rw [logDeriv_apply,(hg w hw).cexp.deriv]
    exact mul_div_cancel_left₀ _ (exp_ne_zero _)
  obtain ⟨a,ha,he⟩ := (logDeriv_eqOn_iff hf hgd.cexp isOpen_ball
    (convex_ball ..).isPreconnected (fun _ _ => exp_ne_zero _) hn).mp hlog
  have hre (w : ℂ) (hw : w ∈ ball c R) : (g w).re ≤ L := by
    have h := hb w hw
    rw [he hw,he hc] at h
    simp only [Pi.smul_apply, smul_eq_mul, hc0, exp_zero, mul_one, norm_mul, norm_exp] at h
    rw [mul_comm (Real.exp L)] at h
    exact Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ (norm_pos_iff.mpr ha)).mp h)
  have hsub : ball z (R/4) ⊆ ball c R :=
    fun w hw => mem_ball.mpr (by linarith [mem_ball.mp hw,dist_triangle w z c])
  have hz' : z ∈ ball z (R/4) := mem_ball_self (by positivity)
  have hnorm (w : ℂ) (hw : w ∈ ball z (R/4)) : ‖g w‖ ≤ 2*L := by
    have hw' : ‖w-c‖ < R/2 := by
      rw [← dist_eq_norm_sub]
      linarith [mem_ball.mp hw,dist_triangle w z c]
    have hm : Set.MapsTo (· + c) (ball 0 R) (ball c R) := by
      intro u hu
      simpa [mem_ball,dist_eq_norm_sub] using hu
    have hh := borelCaratheodory_zero hL
      (hgd.comp (by fun_prop) hm) (fun u hu => hre _ (hm hu)) hR
      (show w-c ∈ ball 0 R from mem_ball_zero_iff.mpr (by linarith)) (by simpa)
    rw [Function.comp_apply,sub_add_cancel] at hh
    exact hh.trans ((div_le_iff₀ (by linarith)).mpr
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
  rw [← (hg z (hsub hz')).deriv, show 16 * L / R = 4 * L / (R/4) by field_simp; ring]
  apply norm_deriv_le_div_of_mapsTo_ball (hgd.mono hsub) _ (by positivity)
  intro w hw
  rw [mem_closedBall, dist_eq_norm_sub]
  linarith [hnorm z hz', hnorm w hw, norm_sub_le (g w) (g z)]

lemma peel_bound (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R))
    {m : ℝ} (hm : 0 < m) (hb : ∀ z ∈ ball c R, ‖f z‖ ≤ m * ‖f c‖)
    {ρ : ℂ} (hr : ρ ∈ ball c (R/4)) (h0 : f ρ = 0) :
    ∀ z ∈ ball c R, ‖dslope f ρ z‖ ≤ (m/2) * ‖dslope f ρ c‖ := by
  intro z hz
  have hn (w : ℂ) : ‖f w‖ = dist w ρ * ‖dslope f ρ w‖ := by
    rw [dist_eq_norm_sub, ← norm_smul, sub_smul_dslope, h0, sub_zero]
  have hr := mem_ball.mp hr
  calc
    _ ≤ m * ‖f c‖ / (R/2) := by
      by_cases h : z ∈ ball ρ (R/2)
      · have hsub : ball ρ (R/2) ⊆ ball c R :=
          fun w hw => mem_ball.mpr (by linarith [mem_ball.mp hw,dist_triangle w ρ c])
        refine norm_dslope_le_div_of_mapsTo_ball (hf.mono hsub) ?_ h
        intro w hw
        rw [mem_closedBall,h0,dist_zero_right]
        exact hb w (hsub hw)
      · rw [le_div_iff₀ (by positivity),mul_comm]
        refine (mul_le_mul_of_nonneg_right (not_lt.mp (mt mem_ball.mpr h)) (norm_nonneg _)).trans ?_
        rw [← hn]
        exact hb z hz
    _ ≤ m * ((R/4) * ‖dslope f ρ c‖) / (R/2) := by
      rw [hn,dist_comm]
      gcongr
    _ = _ := by field_simp <;> ring

/-- The real part bound, with a saving for any given nearby zero. -/
theorem disk_lower (hR : 0 < R) (hL : 0 < L)
    (hf : DifferentiableOn ℂ f (ball c R)) (hc : f c ≠ 0)
    (hl : ∀ z ∈ ball c R, f z = 0 → z.re ≤ c.re)
    (hb : ∀ z ∈ ball c R, ‖f z‖ ≤ Real.exp L * ‖f c‖) :
    -(64 * L / R) ≤ (logDeriv f c).re ∧
      ∀ ρ ∈ ball c (R/4), f ρ = 0 →
      (1 / (c-ρ)).re - 64 * L / R ≤ (logDeriv f c).re := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Real.exp L) (by norm_num : (1:ℝ) < 2)
  have hm : 0 < Real.exp L := Real.exp_pos _
  generalize he : Real.exp L = m at hn hb hm
  replace he := he.symm.le
  have hsub : ball c (R/4) ⊆ ball c R := ball_subset_ball (by linarith)
  induction n generalizing f m with
  | zero =>
    have hh := hb c (mem_ball_self hR)
    rw [pow_zero] at hn
    exact (not_lt_of_ge hh (mul_lt_of_lt_one_left (norm_pos_iff.mpr hc) hn)).elim
  | succ n ih =>
    have bonus (ρ : ℂ) (hr : ρ ∈ ball c (R/4)) (h0 : f ρ = 0) :
        (1 / (c-ρ)).re - 64 * L / R ≤ (logDeriv f c).re := by
      let g := dslope f ρ
      have hprod (w) : (w-ρ) * g w = f w := by
        simpa [h0] using sub_smul_dslope f ρ w
      obtain ⟨hc₁,hc₂⟩ := mul_ne_zero_iff.mp (show (c-ρ) * g c ≠ 0 by rw [hprod]; exact hc)
      have hg : DifferentiableOn ℂ g (ball c R) :=
        (differentiableOn_dslope (isOpen_ball.mem_nhds (hsub hr))).mpr hf
      have hgl (z) (hz : z ∈ ball c R) (h : g z = 0) : z.re ≤ c.re :=
        hl z hz (by rw [← hprod,h,mul_zero])
      rw [pow_succ] at hn
      have hg' := (ih hg hc₂ hgl (m/2) (by linarith)
        (peel_bound hR hf hm hb hr h0) (by positivity) (by linarith)).1
      have heq := logDeriv_mul (f := fun w => w-ρ) c hc₁ hc₂ (by fun_prop)
        (hg.differentiableAt (ball_mem_nhds c hR))
      rw [show (fun z => (fun w => w - ρ) z * g z) = f from funext hprod] at heq
      rw [heq,add_re,logDeriv_apply,deriv_sub_const,deriv_id'']
      exact add_le_add le_rfl hg'
    refine ⟨?_,bonus⟩
    by_cases hnz : ∀ z ∈ ball c (R/4), f z ≠ 0
    · have h := disk_free (by positivity) hL (hf.mono hsub) hnz
        (fun z hz => (hb z (hsub hz)).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _)))
        (z := c) (by rw [dist_self]; positivity)
      rw [show 64*L/R = 16*L/(R/4) by field_simp; ring]
      exact (abs_le.mp ((abs_re_le_norm _).trans h)).1
    · push Not at hnz
      obtain ⟨ρ,hr,h0⟩ := hnz
      refine le_trans ?_ (bonus ρ hr h0)
      suffices 0 ≤ (1 / (c-ρ)).re by linarith
      rw [one_div,inv_re,sub_re]
      exact div_nonneg (sub_nonneg.mpr (hl ρ (hsub hr) h0)) (normSq_nonneg _)

end OAI.NumberTheory.Beal.PrimeEstimate
end
end

section
-- module Solutions.OAIQ852BL.Beal_PrimeEstimate_Strip
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Zero-free strip

Classical de la Vallée Poussin argument for the Riemann zeta function,
using the log derivative lower bound of `Disk`. We use a large parameter
`L` and explicit constants and get strip width `1/(10^9 * L)` up to height
`exp(10*L)` (and indeed a wider strip before estimating the log derivative).
-/

noncomputable section

open Complex Filter Metric

namespace OAI.NumberTheory.Beal.PrimeEstimate

variable {L : ℝ}

lemma Large.pos (h : Large L) : 0 < L := zero_lt_one.trans_le h.one

lemma Large.exp (h : Large L) : 10^24 ≤ Real.exp L :=
  (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h.one)).trans h.big

lemma Large.width_pos (h : Large L) : 0 < width L := by
  have := h.pos
  unfold width
  positivity

lemma Large.width_le (h : Large L) : width L ≤ 1 / 10^9 :=
  one_div_le_one_div_of_le (by norm_num) (le_mul_of_one_le_right (by norm_num) h.one)

lemma Large.height (h : Large L) : 1 ≤ OAI.NumberTheory.Beal.PrimeEstimate.height L :=
  Real.one_le_exp (by linarith [h.one])

lemma eventually_large : ∀ᶠ L in atTop, Large L := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (Real.tendsto_exp_div_pow_atTop 2).eventually (eventually_ge_atTop (10^24))] with L hL hh
  exact ⟨hL,(le_div_iff₀ (by positivity)).mp hh⟩

variable {c : ℂ}

lemma disk_re {z : ℂ} {r : ℝ} (hz : z ∈ ball c r) : c.re - r < z.re := by
  have := re_le_norm (c-z)
  rw [sub_re, ← dist_eq, dist_comm] at this
  linarith [mem_ball.mp hz]

lemma disk_Fdiff (hc : 1 < c.re) : DifferentiableOn ℂ F (ball c (1/2)) :=
  fun _ hz => (F_diff (by linarith [disk_re hz])).differentiableWithinAt

lemma ratio_bound (h : Large L) (hc : 1 + width L ≤ c.re) (hc₂ : c.re ≤ 2)
    (hi : |c.im| ≤ 4 * height L) :
    ∀ z ∈ ball c (1/2), ‖F z‖ ≤ Real.exp (21*L) * ‖F c‖ := by
  intro z hz
  have hc' : 1 < c.re := by linarith [h.width_pos]
  have hz' : 1/2 ≤ z.re := by linarith [disk_re hz]
  have ht := h.height
  have hzsmall : ‖z‖ ≤ 7 * height L := by
    rw [← dist_zero_right]
    apply (dist_triangle z c 0).trans
    rw [dist_zero_right]
    have hn := norm_le_abs_re_add_abs_im c
    rw [abs_of_pos (show 0 < c.re by linarith)] at hn
    linarith [mem_ball.mp hz, dist_comm c z]
  have hcenter : 140 ≤ Real.exp L * ‖F c‖ := by
    have hlow : (width L)^2 / 2 ≤ ‖F c‖ := by
      have hh : (width L)^2 ≤ (c.re-1)^2 :=
        pow_le_pow_left₀ h.width_pos.le (by linarith) 2
      linarith [F_lower hc' hc₂]
    calc
      _ ≤ 10^24 * L^2 * ((width L)^2 / 2) := by
        have := h.pos
        unfold width
        field_simp
        norm_num
      _ ≤ _ := mul_le_mul h.big hlow (by positivity) (by positivity)
  apply (F_bound hz').trans
  calc
    _ ≤ (7 * height L) * (20 * height L) :=
      mul_le_mul hzsmall (by linarith) (by positivity) (by linarith)
    _ = (height L)^2 * 140 := by ring
    _ ≤ (height L)^2 * (Real.exp L * ‖F c‖) := by gcongr
    _ = _ := by
      rw [height, sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add,
        show 10*L + 10*L + L = 21*L by ring]

lemma W_strip (h : Large L) (hc : 1 + width L ≤ c.re) (hc₂ : c.re ≤ 2)
    (hi : |c.im| ≤ 4 * height L) :
    (W c).re ≤ ‖c-1‖⁻¹ + 2688 * L ∧
      ∀ ρ : ℂ, dist ρ c < 1/8 → F ρ = 0 →
        (W c).re ≤ ‖c-1‖⁻¹ + 2688 * L - (1/(c-ρ)).re := by
  have hc' : 1 < c.re := by linarith [h.width_pos]
  have hl (z) (_hz : z ∈ ball c (1/2)) (he : F z = 0) : z.re ≤ c.re :=
    le_of_not_gt fun hg => F_ne (hc'.trans hg) he
  obtain ⟨h₁,h₂⟩ := disk_lower (by norm_num) (by linarith [h.one])
    (disk_Fdiff hc') (F_ne hc') hl (ratio_bound h hc hc₂ hi)
  have hp := re_le_norm (1/(c-1))
  rw [norm_div, norm_one, one_div ‖c-1‖] at hp
  rw [W_eq hc',sub_re]
  refine ⟨by linarith, ?_⟩
  intro ρ hρ he
  linarith [h₂ ρ (mem_ball.mpr (by linarith)) he]

lemma zero_far {z : ℂ} (hz : 1/2 ≤ z.re) (h : F z = 0) : 1/2 ≤ ‖z-1‖ := by
  have hn : z ≠ 0 := by intro he; rw [he, zero_re] at hz; linarith
  rw [F,mul_eq_zero] at h
  have hh := congrArg (fun x => ‖x‖) (eq_neg_of_add_eq_zero_left (h.resolve_left hn))
  rw [norm_one,norm_neg,norm_mul] at hh
  have hb := growth_floorErr.norm_lap (show 0 < z.re by linarith)
  have hb₂ := hb.trans (show 1/(z.re-0) ≤ 2 from (div_le_iff₀ (by linarith)).mpr (by linarith))
  linarith [mul_le_mul_of_nonneg_left hb₂ (norm_nonneg (z-1))]

lemma pole_high (σ t : ℝ) (ht : 1/4 ≤ |t|) :
    ‖(⟨σ,t⟩ : ℂ) - 1‖⁻¹ ≤ 4 := by
  have h : 1/4 ≤ ‖(⟨σ,t⟩ : ℂ) - 1‖ :=
    ht.trans (by simpa using abs_im_le_norm ((⟨σ,t⟩ : ℂ) - 1))
  exact (inv_anti₀ (by norm_num) h).trans (by norm_num)

lemma zero_free (h : Large L) {ρ : ℂ} (hr : 1 - 100 * width L ≤ ρ.re)
    (hi : |ρ.im| ≤ 2 * height L) : F ρ ≠ 0 := by
  intro he
  have hd := h.width_pos
  have hd' := h.width_le
  have hr' : ρ.re ≤ 1 := le_of_not_gt fun hh => F_ne hh he
  have ht := h.height
  let t := ρ.im
  have ht' : 1/4 ≤ |t| := by
    have hn := norm_le_abs_re_add_abs_im (ρ-1)
    rw [sub_re,one_re,abs_of_nonpos (by linarith),sub_im,one_im,sub_zero] at hn
    unfold t
    linarith [zero_far (by linarith) he]
  let σ := 1 + 1000 * width L
  have hs : 1 < σ := by unfold σ; linarith
  have hs' : 1 + width L ≤ σ := by unfold σ; linarith
  have hs₂ : σ ≤ 2 := by unfold σ; linarith
  have hpos := three_four_one hs t
  have h₁ := (W_strip h (c := ⟨σ,0⟩) hs' hs₂
    (show |(0:ℝ)| ≤ 4 * height L by rw [abs_zero]; linarith)).1
  have h₂ := (W_strip h (c := ⟨σ,t⟩) hs' hs₂
    (show |ρ.im| ≤ 4 * height L by linarith)).2 ρ
  have h₃ := (W_strip h (c := ⟨σ,2*t⟩) hs' hs₂
    (show |2*ρ.im| ≤ 4 * height L by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)).1
  have e₁ : ‖(⟨σ,0⟩ : ℂ) - 1‖⁻¹ = 1000000 * L := by
    change ‖(σ : ℂ) - 1‖⁻¹ = _
    rw [← ofReal_one,← ofReal_sub,norm_real,Real.norm_of_nonneg (by linarith)]
    unfold σ width
    rw [add_sub_cancel_left]
    have := h.pos
    field_simp
    ring
  have hp : 0 < σ - ρ.re := by linarith
  have hp' : σ - ρ.re ≤ 1100 * width L := by unfold σ; linarith
  have e : (⟨σ,t⟩ : ℂ) - ρ = ((σ - ρ.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [t]
  have dist' : dist ρ ⟨σ,t⟩ < 1/8 := by
    rw [dist_comm,dist_eq,e,norm_real,Real.norm_of_nonneg hp.le]
    linarith
  specialize h₂ dist' he
  rw [e, ← ofReal_one, ← ofReal_div, ofReal_re, ofReal_one] at h₂
  have hinv : 900000 * L ≤ 1 / (σ - ρ.re) := by
    refine le_trans ?_ (one_div_le_one_div_of_le hp hp')
    have := h.pos
    unfold width
    field_simp
    norm_num
  have ht₂ : 1/4 ≤ |2*t| := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  linarith only [hpos,h₁,h₂,h₃,e₁,hinv,h.one,pole_high σ t ht',pole_high σ _ ht₂]

/-- Logarithmic derivative (with pole subtracted and constant adjusted)
holomorphic and controlled through the strip. -/
theorem D_strip (h : Large L) {z : ℂ} (hl : 1 - width L ≤ z.re)
    (hr : z.re ≤ 1 + width L) (hi : |z.im| ≤ height L) :
    DifferentiableAt ℂ D z ∧ ‖D z‖ ≤ Real.exp L := by
  have hd := h.width_pos
  have hd' := h.width_le
  have ht := h.height
  let c : ℂ := ⟨1 + width L, z.im⟩
  have hc : c.re = 1 + width L := rfl
  have hz : dist z c ≤ 2 * width L := by
    rw [dist_eq]
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [sub_re,sub_im,hc,show z.im - c.im = 0 by simp [c],
      abs_zero,add_zero,abs_of_nonpos (by linarith)]
    linarith
  have hn (w : ℂ) (hw : w ∈ ball c (8 * width L)) : F w ≠ 0 := by
    apply zero_free h (by linarith [disk_re hw])
    have hi' := abs_im_le_norm (w-c)
    rw [sub_im, ← dist_eq, show c.im = z.im from rfl] at hi'
    linarith [abs_sub_abs_le_abs_sub w.im z.im,mem_ball.mp hw]
  refine ⟨D_diff (by linarith) (hn z (mem_ball.mpr (by linarith))), ?_⟩
  have hsub : ball c (8*width L) ⊆ ball c (1/2) := ball_subset_ball (by linarith)
  have hb := ratio_bound h hc.ge (by linarith) (show |z.im| ≤ _ by linarith)
  have hL := h.pos
  have hlog := disk_free (z := z) (by positivity) (by positivity)
    ((disk_Fdiff (by linarith)).mono hsub) hn (fun w hw => hb w (hsub hw)) (by linarith)
  rw [D]
  apply (norm_sub_le ..).trans
  rw [norm_neg,norm_one]
  refine (add_le_add le_rfl hlog).trans (le_trans ?_ h.big)
  rw [show 16 * (21 * L) / (8 * width L) = 42000000000 * L ^ 2 by
    unfold width
    field_simp
    ring]
  linarith [one_le_pow₀ (n := 2) h.one]

end OAI.NumberTheory.Beal.PrimeEstimate
end
end

section
-- module Solutions.OAIQ852BL.Beal_PrimeEstimate_Contour
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Contour shift to estimate the smoothed error -/

noncomputable section
open Complex MeasureTheory Set

namespace OAI.NumberTheory.Beal.PrimeEstimate

lemma shifted {a b T M : ℝ} (hab : a ≤ b) (hw : b-a ≤ T) (hM : 0 ≤ M) (f : ℂ → ℂ)
    (hd : ∀ s : ℂ, s.re ∈ Icc a b → |s.im| ≤ T → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, s.re ∈ Icc a b → |s.im| ≤ T → (s.re = a ∨ |s.im| = T) → ‖f s‖ ≤ M) :
    ‖∫ t in Ioc (-T) T, f ⟨b,t⟩‖ ≤ 4 * T * M := by
  have hT : 0 ≤ T := by linarith
  have ht : -T ≤ T := by linarith
  let h (y : ℝ) := ∫ x in a..b, f ⟨x,y⟩
  let v (x : ℝ) := ∫ y in -T..T, f ⟨x,y⟩
  have he : h (-T) - h T + I * v b - I * v a = 0 := by
    simp only [h,v,mk_eq_add_mul_I]
    apply integral_boundary_rect_eq_zero_of_differentiableOn f ⟨a,-T⟩ ⟨b,T⟩
    simp only [uIcc_of_le hab,uIcc_of_le ht]
    exact fun s hs => (hd s hs.1 (abs_le.mpr hs.2)).differentiableWithinAt
  have hh (y : ℝ) (hy : |y| = T) : ‖h y‖ ≤ M*T := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans
    · gcongr
      rwa [abs_of_nonneg (sub_nonneg.mpr hab)]
    rw [uIoc_of_le hab]
    exact fun x hx => hb _ ⟨hx.1.le,hx.2⟩ hy.le (.inr hy)
  have hv : ‖v a‖ ≤ M*|T - -T| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le ht]
    exact fun y hy => hb _ ⟨le_rfl,hab⟩ (abs_le.mpr ⟨hy.1.le,hy.2⟩) (.inl rfl)
  rw [abs_of_nonneg (by linarith)] at hv
  rw [← intervalIntegral.integral_of_le ht]
  calc
    ‖v b‖ = ‖I * v b‖ := by simp
    _ ≤ ‖I * v a‖ + ‖h (-T) - h T‖ := by
      rw [show I * v b = I * v a - (h (-T) - h T) by linear_combination he]
      exact norm_sub_le ..
    _ ≤ _ := by
      rw [norm_mul,norm_I]
      linarith [hh T (abs_of_nonneg hT), hh (-T) (by simp [abs_of_nonneg hT]),
        norm_sub_le (h (-T)) (h T)]

lemma tail {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B) (f : ℝ → ℂ)
    (hf : ∀ v, ‖f v‖ ≤ B / (1+v^2)) :
    ‖∫ v in (Ioc (-T) T)ᶜ, f v‖ ≤ 2 * B / T := by
  apply (norm_integral_le_of_norm_le
    (integrable_inv_one_add_sq.const_mul B).integrableOn
    (Filter.Eventually.of_forall fun v => by simpa only [div_eq_mul_inv] using hf v)).trans
  rw [integral_const_mul, mul_comm 2, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  have he := integral_add_compl (s := Ioc (-T) T) measurableSet_Ioc integrable_inv_one_add_sq
  rw [integral_univ_inv_one_add_sq,← intervalIntegral.integral_of_le (by linarith),
    integral_inv_one_add_sq,Real.arctan_neg] at he
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := T⁻¹) (C := 1) (f := fun v => (1+v^2)⁻¹)
    (fun v _ => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by nlinarith))
  rw [integral_inv_one_add_sq,Real.arctan_zero,sub_zero,sub_zero, Real.arctan_inv_of_pos hT,
    abs_of_pos (by positivity), Real.norm_eq_abs] at h
  rw [div_eq_mul_inv]
  linarith [(le_abs_self _).trans h]

variable {L x b : ℝ}

lemma rectangle (h : Large L) (hx : 0 ≤ x) (hb : 1 < b)
    (hb' : b ≤ 1 + width L) (hr : (b-1)*x ≤ 1) (hl : 100*L ≤ width L*x) :
    ‖∫ t in Ioc (-height L) (height L), integrand x ⟨b,t⟩‖ ≤
      4 * height L * Real.exp (-18*L) := by
  have hw := h.width_pos
  have hw' := h.width_le
  have hL := h.one
  apply shifted (a := 1 - width L) (by linarith) (by linarith [h.height]) (by positivity)
  · intro s hs hi
    have hd := (D_strip h hs.1 (hs.2.trans hb') hi).1
    have hn : s ^ 2 ≠ 0 := pow_ne_zero _ (line_ne (by linarith [hs.1]))
    unfold integrand kernel
    fun_prop
  intro s hs hi he
  have hD := (D_strip h hs.1 (hs.2.trans hb') hi).2
  have hn : 1/2 ≤ ‖s‖ := by linarith [hs.1,re_le_norm s]
  rw [integrand_norm,kernel,norm_div,norm_pow, ← mul_div_assoc,
    div_le_iff₀ (pow_pos (by linarith) _)]
  apply (mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le).trans
  rw [← Real.exp_add]
  rcases he with he|he
  · have hh : Real.exp (-L) ≤ ‖s‖ ^ 2 := by
      rw [Real.exp_neg]
      exact (inv_anti₀ (by norm_num) h.exp).trans (by nlinarith)
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp,he]
    linarith
  · have hh : height L ^ 2 ≤ ‖s‖ ^ 2 := by
      rw [← he]
      gcongr
      exact abs_im_le_norm s
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
    rw [height,sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hs.2 hx]

theorem smooth_bound (h : Large L)
    (hx : 10^11 * L^2 ≤ x) (hx' : x ≤ 10^13 * L^2) :
    |smooth x| ≤ Real.exp (x - 6*L) := by
  let b := 1 + (Real.exp L)⁻¹
  have he : b - 1 = (Real.exp L)⁻¹ := by dsimp [b] <;> ring
  have hb : 1 < b := by rw [← sub_pos, he]; positivity
  have hL := h.one
  have hb' : b ≤ 1 + width L :=
    add_le_add le_rfl (by
      rw [width,one_div]
      exact inv_anti₀ (by linarith) (by nlinarith [h.big]))
  have hb₂ : b ≤ 2 := by linarith [h.width_le]
  have hr : (b-1)*x ≤ 1 := by
    rw [he, inv_mul_le_iff₀ (by positivity)]
    nlinarith [h.big]
  have hl : 100*L ≤ width L*x := by
    rw [width,one_div, le_inv_mul_iff₀ (by linarith)]
    linarith
  have hx₀ : 0 < x := by nlinarith
  have hright (v : ℝ) : ‖integrand x ⟨b,v⟩‖ ≤ 60 * Real.exp L / (1+v^2) := by
    rw [integrand_norm]
    apply (mul_le_mul ((Real.exp_le_exp.mpr hr).trans Real.exp_one_lt_three.le)
      (kernel_right hb hb₂ v) (norm_nonneg _) (by norm_num)).trans
    rw [he, div_inv_eq_mul]
    apply le_of_eq
    ring
  rw [← mul_le_mul_iff_right₀ (Real.exp_pos (-x)), ← Real.exp_add,
    ← abs_of_pos (Real.exp_pos (-x)), ← abs_mul, ← Real.norm_eq_abs,
    ← norm_real, inversion hx₀ hb hb₂,norm_smul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (by
    rw [Real.norm_eq_abs, abs_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi]))).trans
  rw [← integral_add_compl (s := Ioc (-height L) (height L))
    measurableSet_Ioc (integrand_int hb hb₂ x)]
  apply ((norm_add_le ..).trans (add_le_add
    (rectangle h hx₀.le hb hb' hr hl)
    (tail (zero_lt_one.trans_le h.height) (by positivity) _ hright))).trans
  rw [height,mul_assoc,← Real.exp_add, mul_div_assoc,mul_div_assoc,← Real.exp_sub]
  calc
    _ ≤ 4 * Real.exp (-8*L) + 2 * (60 * Real.exp (-8*L)) := by
      gcongr <;> linarith
    _ = 124 * Real.exp (-8*L) := by ring
    _ ≤ Real.exp L * Real.exp (-8*L) := by
      gcongr
      linarith [h.exp]
    _ ≤ _ := by rw [← Real.exp_add,Real.exp_le_exp]; linarith

end OAI.NumberTheory.Beal.PrimeEstimate
end
end

section
-- module Solutions.OAIQ852BL.Beal_PrimeEstimate_ErrorTerm
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

open Real Filter
open scoped Classical

namespace OAI.NumberTheory.Beal.PrimeEstimate

lemma mem_primes {x : ℝ} {p : Nat.Primes} :
    p ∈ primes x ↔ log p.val ≤ x := by
  simp [primes]

end OAI.NumberTheory.Beal.PrimeEstimate
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_PrimeEstimate_Desmooth
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Desmoothing and removing prime powers -/

open Real Filter Chebyshev MeasureTheory

namespace OAI.NumberTheory.Beal.PrimeEstimate

variable {L x : ℝ}

lemma error_change {s t : ℝ} (h : s ≤ t) :
    error s ≤ error t + (t-s)*exp t := by
  unfold error
  have he : (s-t+1)*exp t ≤ exp s := by
    apply (mul_le_mul_of_nonneg_right (add_one_le_exp (s-t)) (exp_pos _).le).trans
    rw [← exp_add,sub_add_cancel]
  linarith [psi_mono (exp_le_exp.mpr h)]

lemma desmooth {d B : ℝ} (hd : 0 < d)
    (hb : ∀ t ∈ Set.Icc (x-d) (x+d), |smooth t| ≤ d*B) :
    |error x| ≤ 2*B + d*exp (x+d) := by
  let D := d*exp (x+d)
  have e (a b : ℝ) : ∫ t in a..b, error t = smooth b - smooth a :=
    (eq_sub_iff_add_eq'.mpr
      (intervalIntegral.integral_add_adjacent_intervals (error_ii _ _) (error_ii _ _)))
  have hl : x-d ≤ x := by linarith
  have hr : x ≤ x+d := by linarith
  have hx := abs_le.mp (hb x ⟨hl,hr⟩)
  apply abs_le.mpr
  constructor
  · have h : (∫ t in x-d..x, error t) ≤ ∫ _t : ℝ in x-d..x, error x + D :=
      intervalIntegral.integral_mono_on hl (error_ii _ _) intervalIntegrable_const
        (fun t ht => (error_change ht.2).trans (add_le_add le_rfl
          (mul_le_mul (by linarith [ht.1]) (exp_le_exp.mpr hr) (exp_pos _).le hd.le)))
    rw [e, intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at h
    change -(2*B+D) ≤ _
    apply le_of_mul_le_mul_left _ hd
    linarith [(abs_le.mp (hb _ ⟨le_rfl,hl.trans hr⟩)).2]
  · have h : (∫ _t : ℝ in x..x+d, error x - D) ≤ ∫ t in x..x+d, error t :=
      intervalIntegral.integral_mono_on hr intervalIntegrable_const (error_ii _ _)
        (fun t ht => sub_le_iff_le_add.mpr ((error_change ht.1).trans (add_le_add le_rfl
          (mul_le_mul (by linarith [ht.2]) (exp_le_exp.mpr ht.2) (exp_pos _).le hd.le))))
    rw [e, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at h
    change _ ≤ 2*B+D
    apply le_of_mul_le_mul_left _ hd
    linarith [(abs_le.mp (hb _ ⟨hl.trans hr,le_rfl⟩)).2]

lemma psi_estimate (h : Large L) (hx : x = 10^12 * L^2) :
    |error x| ≤ 3 * exp (x - 2*L) := by
  have hL := h.one
  have hd : exp (-3*L) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  apply (desmooth (exp_pos (-3*L)) (B := exp (x-2*L)) ?_).trans
  · rw [← exp_add]
    linarith [exp_le_exp.mpr (show -3*L + (x + exp (-3*L)) ≤ x - 2*L by linarith)]
  rintro t ⟨hl,hr⟩
  apply (smooth_bound h (by nlinarith) (by nlinarith)).trans
  rw [← exp_add,exp_le_exp]
  linarith

lemma theta_estimate (h : Large L) (hx : x = 10^12 * L^2) :
    |θ (exp x) - exp x| ≤ exp (x-L) := by
  have hL := h.one
  have he : √(exp x) = exp (x/2) := by
    rw [sqrt_eq_rpow,rpow_def_of_pos (exp_pos x),log_exp]
    ring_nf
  have hz := abs_psi_sub_theta_le_sqrt_mul_log
    (one_le_exp (show 0 ≤ x by rw [hx]; positivity))
  rw [he,log_exp,mul_right_comm] at hz
  have hz' : |ψ (exp x) - θ (exp x)| ≤ exp (x-2*L) := by
    apply (hz.trans (mul_le_mul_of_nonneg_right
      (show 2*x ≤ exp L by nlinarith [h.big]) (exp_pos _).le)).trans
    rw [← exp_add, exp_le_exp]
    nlinarith
  calc
    _ ≤ |θ (exp x) - ψ (exp x)| + |error x| := abs_sub_le _ _ _
    _ ≤ exp (x-2*L) + 3 * exp (x-2*L) :=
      add_le_add (by rwa [abs_sub_comm]) (psi_estimate h hx)
    _ = 4 * exp (x-2*L) := by ring
    _ ≤ exp L * exp (x-2*L) := mul_le_mul_of_nonneg_right (by linarith [h.exp]) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

lemma th_eq (x : ℝ) : th x = θ (exp x) := by
  rw [th, theta]
  refine Finset.sum_bij (fun p _ => p.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
    (fun _ _ => rfl)
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨p.property.pos,
      Nat.le_floor ((log_le_iff_le_exp (by exact_mod_cast p.property.pos)).mp
        (mem_primes.mp hp))⟩, p.property⟩
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨h,hp⟩
    exact ⟨⟨p,hp⟩, mem_primes.mpr ((log_le_iff_le_exp
      (show (0:ℝ) < p by exact_mod_cast hp.pos)).mpr
      ((Nat.le_floor_iff (exp_pos _).le).mp (Finset.mem_Ioc.mp h).2)), rfl⟩

lemma th_mono : Monotone th :=
  fun _ _ h => by rw [th_eq, th_eq]; exact theta_mono (exp_le_exp.mpr h)

theorem pnt :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, |th x - exp x| ≤ exp (x - c * √x) := by
  have hc : (0:ℝ) < 1/10^6 := by norm_num
  refine ⟨_, hc, ?_⟩
  filter_upwards [(tendsto_sqrt_atTop.const_mul_atTop hc).eventually eventually_large,
    eventually_ge_atTop 0] with x h hx
  rw [th_eq]
  exact theta_estimate h (by rw [mul_pow, sq_sqrt hx]; ring)

end OAI.NumberTheory.Beal.PrimeEstimate
end

section
-- module Solutions.OAIQ852BL.Beal_PrimeEstimate_Main
attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instNonemptyOfNeZeroNat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prime number theorem estimates for Beal (partial summation and completion)

`OAI.NumberTheory.Beal.PrimeEstimate.result` supplies the estimates of `OAI.NumberTheory.Beal.PrimeEstimate.ErrorTerm`. We prove PNT for
rational primes, with classical de la Vallée Poussin error, by a variant of
the classical method.

Roadmap (`OAI/NumberTheory/Beal/PrimeEstimate`):
* `Laplace`, `Right`: zeta function machinery/bounds, especially the transform
  of `error x` (ψ error at exp x).
* `Disk`, `Strip`: local log derivative bounds by induction, and the zero-free
  strip.
* `Inversion`, `Contour`: bound `smooth` (primitive of error) via Fourier
  inversion and contour shift applied directly to the error. The transform is
  regular in particular at 1 as the error subtracts the expected main term.
  Choose the strip with log-height on the scale of √x, controlling both the
  tail and the shifted contour contributions.
* `Desmooth`: deduce bounds for ψ, then for θ (sum of log p).
* This file: deduce estimates on sums of (log p)/p over intervals (simplifying
  later approximations), and existence of primes in short intervals.
-/

noncomputable section
open Real Filter MeasureTheory Set
open scoped Topology

namespace OAI.NumberTheory.Beal.PrimeEstimate

lemma pp (p : P) : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
lemma lp_pos (p : P) : 0 < lp p := log_pos (by exact_mod_cast p.property.one_lt)
lemma wt_nonneg (p : P) : 0 ≤ wt p := div_nonneg (lp_pos p).le (pp p).le

lemma e_ii (a b : ℝ) : IntervalIntegrable e volume a b :=
  ((th_mono.intervalIntegrable.mul_continuousOn
    (continuous_id'.neg.rexp.continuousOn)).sub intervalIntegrable_const)

lemma step_integral {p : P} {x : ℝ} (hp : p ∈ primes x) :
    ∫ t in Ioc 0 x, step p t = wt p - lp p * exp (-x) := by
  have hx : lp p ≤ x := mem_primes.mp hp
  have h : Ioc 0 x ∩ Ici (lp p) = Icc (lp p) x := by
    ext t
    simp only [mem_inter_iff,mem_Ioc,mem_Ici,mem_Icc]
    exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨(lp_pos p).trans_le h.1,h.2⟩,h.1⟩⟩
  rw [step,setIntegral_indicator measurableSet_Ici,h, integral_const_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -exp (-t)) (f' := fun t => exp (-t)) _
      (continuous_id'.neg.rexp.intervalIntegrable _ _)]
  · rw [exp_neg (lp p), lp, exp_log (pp p)]
    unfold wt lp
    ring
  · intro t _
    simpa using! (hasDerivAt_id' t).neg.exp.neg

lemma step_sum {x t : ℝ} (ht : t ≤ x) :
    th t * exp (-t) = ∑ p ∈ primes x, step p t := by
  have h : primes t = (primes x).filter (fun p => lp p ≤ t) := by
    ext p
    rw [Finset.mem_filter,mem_primes,mem_primes]
    exact ⟨fun h => ⟨h.trans ht,h⟩, And.right⟩
  rw [th,h,Finset.sum_mul,Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [step]
  split
  · rw [indicator_of_mem (by assumption)]
    rfl
  · rw [indicator_of_notMem (by assumption)]

lemma cum {x : ℝ} (hx : 0 ≤ x) :
    ∑ p ∈ primes x, wt p = x + 1 + e x + ∫ t in 0..x, e t := by
  have he : (∫ t in 0..x, e t) + x = (∑ p ∈ primes x, wt p) - th x * exp (-x) := by
    calc
      _ = ∫ t in 0..x, e t + 1 := by
        rw [intervalIntegral.integral_add (e_ii ..) intervalIntegrable_const]
        simp
      _ = ∫ t in Ioc 0 x, ∑ p ∈ primes x, step p t := by
        rw [intervalIntegral.integral_of_le hx]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        rw [e,sub_add_cancel,step_sum ht.2]
      _ = _ := by
        rw [integral_finsetSum, th, Finset.sum_mul, ← Finset.sum_sub_distrib]
        · exact Finset.sum_congr rfl fun _ hp => step_integral hp
        · exact fun p _ =>
            ((continuous_const.mul continuous_id'.neg.rexp).intervalIntegrable 0 x).1.integrable.indicator
              measurableSet_Ici
  rw [show th x * exp (-x) = e x + 1 by rw [e]; ring] at he
  linarith

lemma delta_cont (d : ℝ) : Continuous (δ d) := by unfold δ; fun_prop

lemma majorant :
    ∃ d, 0 < d ∧ ∀ᶠ t in atTop,
      0 < t ∧ |e t| ≤ major d t ∧ |e t| ≤ δ d t / 2 := by
  obtain ⟨c,hc,h⟩ := pnt
  let d := c/2
  have hd : 0 < d := by positivity
  refine ⟨d, hd, ?_⟩
  filter_upwards [h, tendsto_sqrt_atTop.eventually (eventually_ge_atTop d),
    eventually_gt_atTop 0, tendsto_sqrt_atTop.eventually
      ((tendsto_exp_mul_div_rpow_atTop 1 d hd).eventually (eventually_ge_atTop (4/d)))]
    with t he ht ht₀ hb
  rw [rpow_one] at hb
  have he' : |e t| ≤ major d t := by
    calc
      _ = |th t - exp t| * exp (-t) := by
        rw [← abs_of_pos (exp_pos (-t)), ← abs_mul]
        rw [sub_mul, ← exp_add, add_neg_cancel, exp_zero,e]
      _ ≤ exp (t - c * √t) * exp (-t) :=
        mul_le_mul_of_nonneg_right he (by positivity)
      _ = δ d t * (1 / exp (d * √t)) := by
        rw [δ,mul_one_div,← exp_sub,← exp_add]
        dsimp [d]
        ring_nf
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        rw [div_le_div_iff₀ hd (by positivity)] at hb
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
  refine ⟨ht₀, he', he'.trans ?_⟩
  rw [major,div_eq_mul_one_div (δ d t)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma major_ii {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) (d : ℝ) :
    IntervalIntegrable (major d) volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hy]
  refine (delta_cont d).continuousOn.mul (continuousOn_const.div
    (continuousOn_const.mul continuousOn_id.sqrt) (fun t ht => ?_))
  have := hx.trans_le ht.1
  positivity

lemma major_deriv (d : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => -(δ d t / 2)) (major d t) t := by
  convert! ((((hasDerivAt_sqrt ht.ne').const_mul (-d)).exp).div_const 2).neg using 1
  all_goals try with_reducible_and_instances rfl
  unfold major δ
  ring

lemma interval_mem {x y : ℝ} {p : P} :
    p ∈ interval x y ↔ lp p ≤ y ∧ x < lp p := by
  rw [interval,Finset.mem_sdiff,mem_primes,mem_primes,not_le]
  rfl

lemma mertens_interval :
    ∃ d, 0 < d ∧ ∃ a, ∀ x y : ℝ, a ≤ x → x ≤ y →
      |(∑ p ∈ interval x y, wt p) - (y-x)| ≤ δ d x := by
  obtain ⟨d,hd,h⟩ := majorant
  obtain ⟨a,ha⟩ := eventually_atTop.1 h
  refine ⟨d,hd,a, fun x y hx hy => ?_⟩
  obtain ⟨hx₀,_,hx'⟩ := ha x hx
  have hy' := (ha y (hx.trans hy)).2.2
  have hi := intervalIntegral.norm_integral_le_of_norm_le hy (f := e)
    (Eventually.of_forall fun t ht => (ha t (hx.trans ht.1.le)).2.1)
    (major_ii hx₀ hy d)
  rw [Real.norm_eq_abs, intervalIntegral.integral_eq_sub_of_hasDerivAt _
    (major_ii hx₀ hy d) (f := fun t => -(δ d t / 2))] at hi
  · have hs : primes x ⊆ primes y :=
      fun _ hp => mem_primes.mpr ((mem_primes.mp hp).trans hy)
    rw [interval,Finset.sum_sdiff_eq_sub hs,cum hx₀.le,cum (hx₀.le.trans hy),abs_le]
    have := intervalIntegral.integral_add_adjacent_intervals (e_ii 0 x) (e_ii x y)
    rw [abs_le] at hx' hy' hi
    constructor <;> linarith
  · rw [uIcc_of_le hy]
    exact fun t ht => major_deriv d (hx₀.trans_le ht.1)

lemma wt_mono {s t : Finset P} (h : s ⊆ t) :
    ∑ p ∈ s, wt p ≤ ∑ p ∈ t, wt p :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun p _ _ => wt_nonneg p)

lemma mertens :
    ∃ d, 0 < d ∧ ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x ≤ y → ∀ s : Finset P,
      (∀ p, x < lp p → lp p < y → p ∈ s) →
      (∀ p ∈ s, x ≤ lp p ∧ lp p ≤ y) →
      |(∑ p ∈ s, wt p) - (y-x)| ≤ δ d x := by
  obtain ⟨d,hd,a,h⟩ := mertens_interval
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_gt_atTop a] with x hx y hy s h₁ h₂
  let W := ∑ p ∈ s, wt p
  refine abs_le.mpr ⟨?_, ?_⟩
  · rcases hy.eq_or_lt with rfl|hy
    · rw [sub_self, sub_zero]
      exact (neg_nonpos.mpr (exp_pos _).le).trans (Finset.sum_nonneg fun p _ => wt_nonneg p)
    have hc : Continuous (fun t => W - (t-x)) := by fun_prop
    apply ge_of_tendsto (hc.continuousWithinAt (s := Iio y) (x := y))
    filter_upwards [Ioo_mem_nhdsLT hy] with t ht
    exact (abs_le.mp (h x t hx.le ht.1.le)).1.trans (sub_le_sub (wt_mono (by
      intro p hp
      exact h₁ p (interval_mem.mp hp).2 ((interval_mem.mp hp).1.trans_lt ht.2))) le_rfl)
  · have hc : Continuous (fun t => W - (y-t)) := by fun_prop
    apply le_of_tendsto_of_tendsto (hc.continuousWithinAt (s := Iio x) (x := x))
      (delta_cont d).continuousWithinAt
    filter_upwards [Ioo_mem_nhdsLT hx] with t ht
    have hs : s ⊆ interval t y :=
      fun p hp => interval_mem.mpr ⟨(h₂ p hp).2,ht.2.trans_le (h₂ p hp).1⟩
    exact (sub_le_sub (wt_mono hs) le_rfl).trans
      (abs_le.mp (h t y ht.1.le (ht.2.le.trans hy))).2

/-- Prime number theorem estimates used for Beal. -/
theorem result : Result where
  theta := pnt
  mertens := mertens
  exists_prime := by
    obtain ⟨d,hd,h⟩ := mertens
    refine ⟨d/2, by positivity, ?_⟩
    filter_upwards [h,eventually_gt_atTop 0] with x h hx
    let y := x + δ (d/2) x
    have hy : x ≤ y := le_add_of_nonneg_right (exp_pos _).le
    change ∃ p, x < lp p ∧ lp p < y
    by_contra! hn
    have he := (abs_le.mp (h y hy ∅
      (fun p hp hq => (hq.not_ge (hn p hp)).elim)
      (by simp))).1
    rw [Finset.sum_empty, show y-x = _ from add_sub_cancel_left x _, zero_sub] at he
    exact (show δ d x < δ (d/2) x from exp_lt_exp.mpr
      (mul_lt_mul_of_pos_right (by linarith) (by positivity))).not_ge
        (neg_le_neg_iff.mp he)

end OAI.NumberTheory.Beal.PrimeEstimate
end
end

section
-- module Solutions.OAIQ852BL.Beal_Profile_RasterBasic
attribute [-instance] _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instLattice _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMax _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instMin _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instOrderBot _root_.OAI.NumberTheory.Beal.ProbeCalculus.BProbe.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Beal.LocalModel.G
open Cone Profile ProbeCalculus MeasureTheory Filter Set
open scoped Topology ENNReal

variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {L : LocalModel B p} {I J : Sector} {S : Shape}
variable {a b h s t k : ℝ} {f g j : ℝ → ℝ}

/-! ### Bose costs -/

variable (μ : Measure ℝ)

/-! ### Shape measure -/

section
variable [Bose]

instance instSpectrumμShape : Spectrum (L.μShape I S b) where
  positive := Measure.ae_sum_iff.mpr fun _ =>
    ae_mono (L.bose.μ_le_logHaar _ _) logHaar_ae_pos
  tail l hl := by
    let := Fintype.ofFinite S.D
    rw [μShape, Measure.sum_apply _ measurableSet_Ici, tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ => L.bose.μ_Ici_lt_top _ _ hl

end

/-! ### Pulls and scalars -/

end OAI.NumberTheory.Beal.LocalModel.G
end
end
end

section
-- module Solutions.OAIQ852BL.Beal_SpectralBound_Inequality
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Spectral

theorem inequality_q852_oai : SpectralInequality := by
  intro K _ _ _ _ s
  have := Cone.costs
  have := bose
  have := univBose
  have := profiles_q852
  have := Degree.penaltyTheory
  obtain ⟨P⟩ := WindowPrice.from_inputs_q852 Gauss.existence_q852 WindowPrice.sensorFormula_q852 K
  have := Jets.jets K
  have h := SpectralBound.source_q852 P s (NeutralSubstitution.rule_q852 PrimeEstimate.result P s)
  exact SpectralBound.bound_q852 PrimeEstimate.result h (Calibration.calibrate_q852 s P)

end OAI.NumberTheory.Beal.Spectral
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Spectral.inequality_q852_oai := @OAI.NumberTheory.Beal.Spectral.inequality_q852_oai
