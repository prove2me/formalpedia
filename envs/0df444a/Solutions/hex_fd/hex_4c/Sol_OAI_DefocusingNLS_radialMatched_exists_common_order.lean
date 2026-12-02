-- Prove2me | solution 1 for OAI.DefocusingNLS.radialMatched_exists_common_order
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:41:22.533122+00:00
-- url     : https://prove2.me/submissions/dfae3a22-b3e8-4d2d-a44b-2d313e34b5cb

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Asymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Rev
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Interval.Set.Infinite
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
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Definitions.hex_92.hex_98.Def_DefocusingNLSTorus
import Definitions.hex_d1.hex_a7.Def_OAIQ533NLSB010
import Theorems.hex_ff.hex_a4.Thm_OAI_DefocusingNLS_radialMatched_contour_spectral_stability

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_UniformCutoffLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Strong convergence from vanishing fixed cutoffs and a uniform reciprocal remainder -/

open Filter Topology

namespace DefocusingNLS

theorem tendsto_zero_of_uniform_cutoff {E : Type*} [SeminormedAddCommGroup E]
    (f : ℕ → E) (g : (R : ℝ) → 1 ≤ R → ℕ → E) (C : ℝ) (hC : 0 ≤ C)
    (hg : ∀ (R : ℝ) (hR : 1 ≤ R), Tendsto (g R hR) atTop (𝓝 0))
    (hrem : ∀ (R : ℝ) (hR : 1 ≤ R), ∀ n, ‖f n - g R hR n‖ ≤ C / R) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := 1 + 2 * C / ε
  have hR : 1 ≤ R := by
    dsimp [R]
    linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) hε.le]
  have hRp : 0 < R := by linarith
  have hmul : ε * R = ε + 2 * C := by
    dsimp [R]
    field_simp
  have hsmall : C / R < ε / 2 := by
    rw [div_lt_iff₀ hRp]
    nlinarith
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp (hg R hR) (ε / 2) (by positivity)
  refine ⟨n₀, ?_⟩
  intro n hn
  have hl := hn₀ n hn
  rw [dist_zero_right] at hl ⊢
  have hb := norm_add_le (f n - g R hR n) (g R hR n)
  rw [sub_add_cancel] at hb
  calc
    ‖f n‖ ≤ ‖f n - g R hR n‖ + ‖g R hR n‖ := hb
    _ ≤ C / R + ‖g R hR n‖ := add_le_add (hrem R hR n) le_rfl
    _ < ε := by linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ApproximateNullLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Preservation of a null limit under arbitrarily close null approximations -/

open Filter Topology

namespace DefocusingNLS

theorem tendsto_zero_of_null_approximations {E : Type*} [SeminormedAddCommGroup E]
    (f : ℕ → E)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ g : ℕ → E, Tendsto g atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ‖f n - g n‖ ≤ ε) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hg, hclose⟩ := happrox (ε / 2) (by positivity)
  have hs : ∀ᶠ n in atTop, ‖g n‖ < ε / 2 := by
    obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp hg (ε / 2) (by positivity)
    exact eventually_atTop.2 ⟨n₁, fun n hn => by
      simpa only [dist_zero_right] using hn₁ n hn⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hclose.and hs)
  refine ⟨n₀, ?_⟩
  intro n hn
  rw [dist_zero_right]
  have h := hn₀ n hn
  calc
    ‖f n‖ ≤ ‖f n - g n‖ + ‖g n‖ := norm_le_norm_sub_add _ _
    _ < ε := by linarith [h.1, h.2]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_GaussianFourier
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Almost-sure Sobolev summability of the Gaussian Fourier coefficients

The underlying independent coefficients are constructed using Mathlib's
countable product measure. Their weighted square sum is almost surely finite
at the exact threshold `α > k + 6` from Corollary 1.2.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DefocusingNLS

instance instIsProbabilityMeasureForallSubtypeEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexFourierGaussianLaw : IsProbabilityMeasure fourierGaussianLaw := by
  unfold fourierGaussianLaw
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevMultiplication
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierConjugate_apply _root_.OAI.DefocusingNLS.fourierConjugate_involutive _root_.OAI.DefocusingNLS.fourierConjugate_norm _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevConjugation_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevRealBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Sobolev multiplication agrees with pointwise multiplication on the torus -/

namespace DefocusingNLS

theorem frequencyCoordinates_add (m n : frequencyLattice) (j : Fin 12) :
    frequencyCoordinates (m + n) j = frequencyCoordinates m j + frequencyCoordinates n j := by
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_add, frequencyCoordinates_coe]
  rfl

theorem torusCharacter_frequency_add (m n : frequencyLattice) (x : SchrodingerTorus) :
    torusCharacter (m + n) x = torusCharacter m x * torusCharacter n x := by
  change (∏ j, fourier (frequencyCoordinates (m + n) j) (x j)) = _
  simp only [frequencyCoordinates_add, fourier_add]
  exact Finset.prod_mul_distrib

/-- Collect an absolutely convergent double series by the sum of its frequencies. -/
theorem tsum_frequency_convolution (a b : frequencyLattice → ℂ)
    (ha : Summable (fun n => ‖a n‖)) (hb : Summable (fun n => ‖b n‖)) :
    (∑' n, a n) * (∑' n, b n) = ∑' n, ∑' m, a m * b (n - m) := by
  let D : frequencyLattice × frequencyLattice → ℂ := fun p => a p.1 * b p.2
  let C : frequencyLattice × frequencyLattice → ℂ := fun p => a p.2 * b (p.1 - p.2)
  have heq : D = C ∘ frequencySumEquiv := by
    funext p
    change a p.1 * b p.2 = a p.1 * b (p.1 + p.2 - p.1)
    rw [add_sub_cancel_left]
  have hD : Summable D := summable_mul_of_summable_norm ha hb
  have hC : Summable C := frequencySumEquiv.summable_iff.mp (heq ▸ hD)
  calc
    _ = ∑' p, D p := tsum_mul_tsum_of_summable_norm ha hb
    _ = ∑' p, C p := by rw [heq]; exact frequencySumEquiv.tsum_eq C
    _ = ∑' n, ∑' m, C (n,m) := hC.tsum_prod

/-- The absolutely convergent Fourier Cauchy product on the actual torus. -/
theorem tsum_fourier_product (a b : frequencyLattice → ℂ)
    (ha : Summable (fun n => ‖a n‖)) (hb : Summable (fun n => ‖b n‖))
    (x : SchrodingerTorus) :
    (∑' n, a n * torusCharacter n x) * (∑' n, b n * torusCharacter n x) =
      ∑' n, (∑' m, a m * b (n - m)) * torusCharacter n x := by
  have ha' : Summable (fun n => ‖a n * torusCharacter n x‖) := by simpa using ha
  have hb' : Summable (fun n => ‖b n * torusCharacter n x‖) := by simpa using hb
  rw [tsum_frequency_convolution _ _ ha' hb']
  apply tsum_congr
  intro n
  rw [← tsum_mul_right]
  apply tsum_congr
  intro m
  have hchar : torusCharacter m x * torusCharacter (n - m) x = torusCharacter n x := by
    rw [← torusCharacter_frequency_add, add_sub_cancel]
  calc
    _ = (a m * b (n - m)) * (torusCharacter m x * torusCharacter (n - m) x) := by ring
    _ = _ := by rw [hchar]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevConjugation
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Complex conjugation in the Fourier Sobolev model -/

open scoped ENNReal ComplexConjugate

namespace DefocusingNLS

theorem frequencyCoordinates_neg (n : frequencyLattice) (j : Fin 12) :
    frequencyCoordinates (-n) j = -frequencyCoordinates n j := by
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_neg, frequencyCoordinates_coe]
  rfl

theorem torusCharacter_neg (n : frequencyLattice) (x : SchrodingerTorus) :
    torusCharacter (-n) x = conj (torusCharacter n x) := by
  change (∏ j, fourier (frequencyCoordinates (-n) j) (x j)) =
    conj (∏ j, fourier (frequencyCoordinates n j) (x j))
  simp only [frequencyCoordinates_neg, fourier_neg, map_prod]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingTorus
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform point observation for the expanding-torus norm

Torus coordinates are normalized by the expanding scale. The coefficient norm
is exactly the volume-weighted `Y_L` norm, with no change of Fourier weight.
-/

open Filter Topology

namespace DefocusingNLS

theorem expandingTorusFunction_point_bound (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (f : FourierL2) (x : SchrodingerTorus) :
    ‖expandingTorusFunction a k L f x‖ ≤ expandingEmbeddingBound a k * ‖f‖ :=
  (ContinuousMap.norm_coe_le_norm _ x).trans
    (expandingTorusFunction_norm_le a k L ha ha1 hk hL f)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingMultiplication
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The uniform expanding-torus algebra -/

namespace DefocusingNLS

/-- The uniform algebra product agrees with the product of represented functions. -/
theorem expandingTorusFunction_product (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f g : FourierL2) :
    expandingTorusFunction a k L (expandingProduct a k L ha ha1 hk hL f g) =
      expandingTorusFunction a k L f * expandingTorusFunction a k L g := by
  ext x
  simp only [ContinuousMap.mul_apply, expandingTorusFunction_apply a k L ha ha1 hk hL,
    expandingProduct_coefficient]
  exact (tsum_fourier_product (expandingFourierCoefficient a k L f)
    (expandingFourierCoefficient a k L g)
    (summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL f)
    (summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL g) x).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingNonlinearity
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.schwartzOddPower_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual odd-power map on the expanding-torus norm -/

open scoped ComplexConjugate

namespace DefocusingNLS

theorem expandingTorusFunction_conjugate (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (f : FourierL2) (x : SchrodingerTorus) :
    expandingTorusFunction a k L (fourierConjugate f) x =
      conj (expandingTorusFunction a k L f x) := by
  rw [expandingTorusFunction_apply a k L ha ha1 hk hL,
    expandingTorusFunction_apply a k L ha ha1 hk hL, Complex.conj_tsum,
    ← (Equiv.neg frequencyLattice).tsum_eq
      (fun n => expandingFourierCoefficient a k L (fourierConjugate f) n * torusCharacter n x)]
  simp only [Equiv.neg_apply, expandingFourierCoefficient_conjugate, neg_neg,
    torusCharacter_neg, map_mul]

theorem expandingOddPower_apply (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ)
    (f : FourierL2) (x : SchrodingerTorus) :
    expandingTorusFunction a k L (expandingOddPower a k L ha ha1 hk hL m f) x =
      oddPowerNonlinearity m (expandingTorusFunction a k L f x) := by
  induction m with
  | zero => simp [expandingOddPower, oddPowerNonlinearity]
  | succ m ih =>
    simp only [expandingOddPower, expandingTorusFunction_product a k L ha ha1 hk hL,
      ContinuousMap.mul_apply, expandingTorusFunction_conjugate a k L ha ha1 hk hL, ih]
    simp only [oddPowerNonlinearity, pow_succ, starRingEnd_apply]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingScaleTransfer
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Canonical transfer between expanding-torus norms

The transfer keeps the physical Fourier coefficients in normalized coordinates
and has the exact growth bound `(M / L)^a` when `1 ≤ L ≤ M`.
-/

open scoped ENNReal

namespace DefocusingNLS

theorem expandingScaleTransfer_norm_le (a k L M : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hLM : L ≤ M) :
    ‖expandingScaleTransfer a k L M ha hk hL hLM‖ ≤ (M / L) ^ a := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) a)
  exact expandingTransferVector_norm_le a k L M ha hk hL hLM

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingEnergyComponents
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The two exact energy components on an expanding torus

The normalized Fourier space has a fixed Hilbert norm.  These two bounded
observations recover the low and high terms of the radius-dependent norm.
-/

open scoped ENNReal

namespace DefocusingNLS

theorem fourierEnergyComponent_norm_sq (w : frequencyLattice → ℝ)
    (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1) (f : FourierL2) :
    ‖fourierEnergyComponent w hw f‖ ^ 2 = ∑' n, w n * ‖f n‖ ^ 2 := by
  have he := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
    (fourierEnergyComponent w hw f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at he
  rw [he]
  apply tsum_congr
  intro n
  rw [fourierEnergyComponent_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw n).1]

theorem summable_fourierEnergyComponent (w : frequencyLattice → ℝ)
    (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1) (f : FourierL2) :
    Summable (fun n => w n * ‖f n‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (fourierEnergyComponent w hw f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  convert h.summable using 1
  all_goals try with_reducible_and_instances rfl
  funext n
  rw [fourierEnergyComponent_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hw n).1]

theorem expandingEnergy_norm_sq (a k L : ℝ) (hL : 1 ≤ L) (f : FourierL2) :
    ‖f‖ ^ 2 = ‖expandingLowEnergy a k L hL f‖ ^ 2 +
      ‖expandingHighEnergy a k L hL f‖ ^ 2 := by
  have hl := summable_fourierEnergyComponent (expandingLowFraction a k L)
    (expandingLowFraction_bounds a k L hL) f
  have hh := summable_fourierEnergyComponent (fun n => 1 - expandingLowFraction a k L n)
    (fun n => ⟨sub_nonneg.mpr (expandingLowFraction_bounds a k L hL n).2,
      sub_le_self _ (expandingLowFraction_bounds a k L hL n).1⟩) f
  rw [expandingLowEnergy, expandingHighEnergy, fourierEnergyComponent_norm_sq,
    fourierEnergyComponent_norm_sq, ← hl.tsum_add hh]
  have he := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at he
  rw [he]
  apply tsum_congr
  intro n
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFourierMeasure
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The Fourier measure of the manuscript's homogeneous Hilbert space

Its L² norm is exactly the sum of the two homogeneous Sobolev energies,
with the radian Plancherel factor (2π)^(-12). The measure is locally finite
and has temperate growth, which permits the library's Schwartz density theorem.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousFourierMeasure_openPos (a k : ℝ) (ha1 : a < 1) (hk : 8 < k) :
    (homogeneousFourierMeasure a k).IsOpenPosMeasure := by
  have hn : ∀ᵐ ξ : E ∂volume, ξ ≠ 0 := by
    simp only [ae_iff, not_not, Set.ofPred_eq_eq_singleton]
    exact measure_singleton _
  have hd : ∀ᵐ ξ : E ∂volume, ENNReal.ofReal (homogeneousFourierWeight a k ξ) ≠ 0 := by
    filter_upwards [hn] with ξ hξ
    exact (ENNReal.ofReal_pos.mpr (homogeneousFourierWeight_pos a k ξ hξ)).ne'
  exact (withDensity_absolutelyContinuous'
    (continuous_homogeneousFourierWeight a k ha1 hk).measurable.ennreal_ofReal.aemeasurable
    hd).isOpenPosMeasure

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousEnergyInterpolation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The low homogeneous energy is controlled by L² and the high energy

This is the elementary frequency splitting used for the compact interior
potential term. The indices are exactly 6-a and k from the manuscript.
-/

open MeasureTheory Filter Topology
open scoped SchwartzMap FourierTransform

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem low_weight_interpolation (a k ε : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
      x ^ (2 * (6 - a)) ≤ ε * x ^ (2 * k) + C := by
  let R := max 1 ε⁻¹
  have hR : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  refine ⟨R ^ (2 * (6 - a)), Real.rpow_nonneg hRpos.le _, ?_⟩
  intro x hx
  by_cases hsmall : x ≤ R
  · exact (Real.rpow_le_rpow hx hsmall (by linarith)).trans
      (le_add_of_nonneg_left (mul_nonneg hε.le (Real.rpow_nonneg hx _)))
  · have hlarge : R ≤ x := (lt_of_not_ge hsmall).le
    have hx1 : 1 ≤ x := hR.trans hlarge
    have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hi : x⁻¹ ≤ ε := by
      have hR' : ε⁻¹ ≤ x := (le_max_right _ _).trans hlarge
      have hp : 1 ≤ ε * x := by
        simpa only [mul_inv_cancel₀ hε.ne'] using mul_le_mul_of_nonneg_left hR' hε.le
      exact (inv_le_iff_one_le_mul₀ hxpos).mpr hp
    calc
      x ^ (2 * (6 - a)) = x ^ (2 * k) * x ^ (2 * (6 - a) - 2 * k) := by
        rw [← Real.rpow_add hxpos]
        congr 1
        ring
      _ ≤ x ^ (2 * k) * x ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (Real.rpow_nonneg hx _)
      _ ≤ x ^ (2 * k) * ε := by rw [Real.rpow_neg_one]; gcongr
      _ ≤ ε * x ^ (2 * k) + R ^ (2 * (6 - a)) := by
        nlinarith [Real.rpow_nonneg hRpos.le (2 * (6 - a))]

theorem homogeneousLowEnergy_interpolation (a k ε : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → ℂ,
      Integrable (fun ξ => ‖f ξ‖ ^ 2) →
      Integrable (fun ξ => ‖ξ‖ ^ (2 * k) * ‖f ξ‖ ^ 2) →
      homogeneousFrequencyEnergy (6 - a) f ≤
        ε * homogeneousFrequencyEnergy k f + C * homogeneousFrequencyEnergy 0 f := by
  obtain ⟨C, hC, hweight⟩ := low_weight_interpolation a k ε ha ha1 hk hε
  refine ⟨C, hC, ?_⟩
  intro f h0 hh
  have hmajor := (hh.const_mul ε).add (h0.const_mul C)
  have hbound : ∀ ξ : E, ‖ξ‖ ^ (2 * (6 - a)) * ‖f ξ‖ ^ 2 ≤
      ε * (‖ξ‖ ^ (2 * k) * ‖f ξ‖ ^ 2) + C * ‖f ξ‖ ^ 2 := by
    intro ξ
    have h := mul_le_mul_of_nonneg_right (hweight ‖ξ‖ (norm_nonneg _)) (sq_nonneg ‖f ξ‖)
    nlinarith
  have hi := integral_mono_of_nonneg (ae_of_all _ (fun ξ =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg ‖f ξ‖)))
      hmajor (ae_of_all _ hbound)
  simpa only [Pi.add_apply, integral_add (hh.const_mul ε) (h0.const_mul C), integral_const_mul,
    homogeneousFrequencyEnergy, mul_zero, Real.rpow_zero, one_mul] using hi

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCZero
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual continuous functions represented by the homogeneous space

Every Y vector has an integrable Fourier representative. Its inverse Fourier
integral is continuous, vanishes at infinity, and obeys a uniform norm bound.
-/

open Filter MeasureTheory Topology
open scoped ENNReal FourierTransform SchwartzMap ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

/-- The inverse Fourier normalization recovers every Schwartz function exactly. -/
theorem inverseRadianFourier_kernel (χ : 𝓢(E, ℂ)) (y : E) :
    inverseRadianFourier (radianFourierKernel χ) y = χ y := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hi : (𝓕 (𝓕 χ : 𝓢(E, ℂ)) : 𝓢(E, ℂ)) (-y) = χ y := by
    have h := congrArg (fun ψ : 𝓢(E, ℂ) => ψ y)
      (FourierTransform.fourierInv_fourier_eq (F := 𝓢(E, ℂ)) χ)
    exact h
  change (((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) *
    radianFourierIntegral (fun ξ => (𝓕 χ) ((2 * Real.pi)⁻¹ • ξ)) (-y) = χ y
  rw [radianFourier_dilation (2 * Real.pi) hp, radianFourierIntegral_eq_fourier]
  simp only [smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  have hi' : (𝓕 ((𝓕 χ : 𝓢(E, ℂ)) : E → ℂ)) (-y) = χ y := hi
  rw [hi']
  change ((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) : ℂ) *
    ((((2 * Real.pi) ^ (12 : ℕ) : ℝ) : ℂ) * χ y) = χ y
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero 12 hp.ne'),
    Complex.ofReal_one, one_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalMap
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded linear physical realization of the homogeneous space

Almost-everywhere arithmetic of the Fourier representatives becomes exact
arithmetic of the inverse Fourier functions.
-/

open MeasureTheory
open scoped SchwartzMap ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

/-- The physical map agrees with the original Schwartz function on the dense domain. -/
theorem homogeneousPhysicalCLM_Schwartz (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (χ : 𝓢(E, ℂ)) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk (homogeneousSchwartzEmbedding a k ha ha1 hk χ) y =
      χ y := by
  let := homogeneousFourierMeasure_temperate a k ha ha1 hk
  have he : (homogeneousSchwartzEmbedding a k ha ha1 hk χ : E → ℂ) =ᵐ[volume]
      radianFourierKernel χ := by
    rw [homogeneousSchwartzEmbedding_apply]
    exact (SchwartzMap.coeFn_toLp _ _ _).filter_mono
      (volume_absolutelyContinuous_homogeneousFourierMeasure a k ha1 hk).ae_le
  change inverseRadianFourier (homogeneousSchwartzEmbedding a k ha ha1 hk χ) y = χ y
  rw [inverseRadianFourier_congr_ae he, inverseRadianFourier_kernel]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFreePhysical
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The whole-space free group has the manuscript's physical-space formula -/

open MeasureTheory
open scoped SchwartzMap ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem inverseRadianFourier_dilation (R : ℝ) (hR : 0 < R) (f : E → ℂ) (y : E) :
    inverseRadianFourier (fun ξ => f (R • ξ)) y =
      (((R⁻¹) ^ (12 : ℕ) : ℝ) : ℂ) * inverseRadianFourier f (R⁻¹ • y) := by
  have h := radianFourier_dilation R⁻¹ (inv_pos.mpr hR) f (-y)
  simp only [inv_inv, smul_neg] at h
  change radianFourierIntegral (fun ξ => f (R • ξ)) (-y) =
    (((R⁻¹) ^ (12 : ℕ) : ℝ) : ℂ) * radianFourierIntegral f (-(R⁻¹ • y)) at h
  unfold inverseRadianFourier
  rw [h]
  ring_nf

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDilation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousConjugation_involutive _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact homogeneous scaling for the dyadic profile-membership estimate -/

open MeasureTheory
open scoped SchwartzMap ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousFourierDilation_energy (a R s : ℝ) (hR : 0 < R) (ψ : 𝓢(E, ℂ)) :
    homogeneousFrequencyEnergy s (homogeneousFourierDilation a R hR ψ) =
      R ^ (12 - 4 * a - 2 * s) * homogeneousFrequencyEnergy s ψ := by
  have he : (homogeneousFourierDilation a R hR ψ : E → ℂ) =
      fun ξ => ((R ^ (12 - 2 * a) : ℝ) : ℂ) * ψ (R • ξ) := by
    funext ξ
    exact homogeneousFourierDilation_apply a R hR ψ ξ
  rw [he]
  have hn (ξ : E) : ‖((R ^ (12 - 2 * a) : ℝ) : ℂ) * ψ (R • ξ)‖ ^ 2 =
      (R ^ (12 - 2 * a)) ^ 2 * ‖ψ (R • ξ)‖ ^ 2 := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hR.le _), mul_pow]
  have hi (ξ : E) :
      ‖ξ‖ ^ (2 * s) * ‖((R ^ (12 - 2 * a) : ℝ) : ℂ) * ψ (R • ξ)‖ ^ 2 =
        (R ^ (12 - 2 * a)) ^ 2 * (‖ξ‖ ^ (2 * s) * ‖ψ (R • ξ)‖ ^ 2) := by
    rw [hn]
    ring
  change (∫ ξ, ‖ξ‖ ^ (2 * s) * ‖((R ^ (12 - 2 * a) : ℝ) : ℂ) * ψ (R • ξ)‖ ^ 2) = _
  simp_rw [hi]
  rw [integral_const_mul]
  change (R ^ (12 - 2 * a)) ^ 2 * homogeneousFrequencyEnergy s (fun ξ => ψ (R • ξ)) = _
  rw [homogeneousFrequencyEnergy_dilation s R hR, ← Real.rpow_natCast,
    ← Real.rpow_mul hR.le, ← mul_assoc, ← Real.rpow_add hR]
  congr 2
  norm_num
  ring

theorem homogeneousFourierDilation_norm_le (a k R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hR : 1 ≤ R) (ψ : 𝓢(E, ℂ)) :
    ‖homogeneousFrequencyEmbedding a k ha ha1 hk
        (homogeneousFourierDilation a R (by linarith) ψ)‖ ≤
      R ^ (-a) * ‖homogeneousFrequencyEmbedding a k ha ha1 hk ψ‖ := by
  have hRp : 0 < R := by linarith
  have hhigh : R ^ (12 - 4 * a - 2 * k) ≤ R ^ (-2 * a) :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hlow : 12 - 4 * a - 2 * (6 - a) = -2 * a := by ring
  have hsq : (R ^ (-a)) ^ 2 = R ^ (-2 * a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hRp.le]
    congr 1
    norm_num
    ring
  have hsquare :
      ‖homogeneousFrequencyEmbedding a k ha ha1 hk
          (homogeneousFourierDilation a R hRp ψ)‖ ^ 2 ≤
        (R ^ (-a) * ‖homogeneousFrequencyEmbedding a k ha ha1 hk ψ‖) ^ 2 := by
    rw [homogeneousFrequencyEmbedding_norm_sq, homogeneousFourierDilation_energy,
      homogeneousFourierDilation_energy, hlow]
    conv_rhs => rw [mul_pow, hsq, homogeneousFrequencyEmbedding_norm_sq]
    have hp : 0 ≤ homogeneousFrequencyEnergy k ψ := integral_nonneg (fun _ => by positivity)
    have hc : 0 ≤ ((2 * Real.pi) ^ (12 : ℕ))⁻¹ := by positivity
    calc
      _ ≤ ((2 * Real.pi) ^ (12 : ℕ))⁻¹ *
          (R ^ (-2 * a) * homogeneousFrequencyEnergy (6 - a) ψ +
            R ^ (-2 * a) * homogeneousFrequencyEnergy k ψ) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hhigh hp)) hc
      _ = _ := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg hRp.le _) (norm_nonneg _))).mp hsquare

theorem homogeneousDilation_on_Schwartz (a k R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hR : 1 ≤ R) (ψ : 𝓢(E, ℂ)) :
    homogeneousDilation a k R ha ha1 hk hR (homogeneousFrequencyEmbedding a k ha ha1 hk ψ) =
      homogeneousFrequencyEmbedding a k ha ha1 hk (homogeneousFourierDilation a R (by linarith) ψ) :=
  LinearMap.extendOfNorm_eq (homogeneousFrequencyEmbedding_dense a k ha ha1 hk)
    ⟨R ^ (-a), homogeneousFourierDilation_norm_le a k R ha ha1 hk hR⟩ ψ

theorem homogeneousDilation_norm_le (a k R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hR : 1 ≤ R) (f : HomogeneousY a k) :
    ‖homogeneousDilation a k R ha ha1 hk hR f‖ ≤ R ^ (-a) * ‖f‖ :=
  LinearMap.norm_extendOfNorm_apply_le (homogeneousFrequencyEmbedding_dense a k ha ha1 hk)
    (R ^ (-a)) (homogeneousFourierDilation_norm_le a k R ha ha1 hk hR) f

theorem inverseRadianFourier_homogeneousDilation (a R : ℝ) (hR : 0 < R)
    (ψ : 𝓢(E, ℂ)) (y : E) :
    inverseRadianFourier (homogeneousFourierDilation a R hR ψ) y =
      (R ^ (-2 * a) : ℝ) * inverseRadianFourier ψ (R⁻¹ • y) := by
  have he : (homogeneousFourierDilation a R hR ψ : E → ℂ) =
      ((R ^ (12 - 2 * a) : ℝ) : ℂ) • (fun ξ => ψ (R • ξ)) := by
    funext ξ
    exact homogeneousFourierDilation_apply a R hR ψ ξ
  rw [he, inverseRadianFourier_smul]
  change ((R ^ (12 - 2 * a) : ℝ) : ℂ) * inverseRadianFourier (fun ξ => ψ (R • ξ)) y = _
  rw [inverseRadianFourier_dilation R hR, ← mul_assoc, ← Complex.ofReal_mul]
  have hc : R ^ (12 - 2 * a) * (R⁻¹) ^ (12 : ℕ) = R ^ (-2 * a) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hR.le, ← Real.rpow_add hR]
    congr 1
    norm_num
    ring
  rw [hc]

/-- The operator is exactly the physical scaling `R^(-2a) f(y/R)`. -/
theorem homogeneousDilation_physical (a k R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hR : 1 ≤ R)
    (f : HomogeneousY a k) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk (homogeneousDilation a k R ha ha1 hk hR f) y =
      (R ^ (-2 * a) : ℝ) * homogeneousPhysicalCLM a k ha ha1 hk f (R⁻¹ • y) := by
  have hev (z : E) : Continuous (fun h : C₀(E, ℂ) => h z) :=
    (BoundedContinuousFunction.evalCLM ℂ z).continuous.comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous
  have hl := ((hev y).comp (homogeneousPhysicalCLM a k ha ha1 hk).continuous).comp
    (homogeneousDilation a k R ha ha1 hk hR).continuous
  have hr : Continuous (fun f : HomogeneousY a k =>
      ((R ^ (-2 * a) : ℝ) : ℂ) * homogeneousPhysicalCLM a k ha ha1 hk f (R⁻¹ • y)) :=
    continuous_const.mul ((hev (R⁻¹ • y)).comp (homogeneousPhysicalCLM a k ha ha1 hk).continuous)
  have he := (homogeneousFrequencyEmbedding_dense a k ha ha1 hk).equalizer hl hr (by
    funext ψ
    change homogeneousPhysicalCLM a k ha ha1 hk
      (homogeneousDilation a k R ha ha1 hk hR (homogeneousFrequencyEmbedding a k ha ha1 hk ψ)) y =
        ((R ^ (-2 * a) : ℝ) : ℂ) * homogeneousPhysicalCLM a k ha ha1 hk
          (homogeneousFrequencyEmbedding a k ha ha1 hk ψ) (R⁻¹ • y)
    rw [homogeneousDilation_on_Schwartz, homogeneousPhysicalCLM_rawSchwartz,
      homogeneousPhysicalCLM_rawSchwartz]
    exact inverseRadianFourier_homogeneousDilation a R (by linarith) ψ y)
  exact congrFun he f

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousConvolutionBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The continuous convolution bound in the exact homogeneous norm -/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

theorem homogeneousAlgebraConstant_nonneg (a k : ℝ) :
    0 ≤ homogeneousAlgebraConstant a k := by
  unfold homogeneousAlgebraConstant
  positivity

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousYConvolution
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous convolution on the faithful homogeneous completion -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousConvolutionPartial_norm_le (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ : 𝓢(E, ℂ)) :
    ‖homogeneousConvolutionPartial a k ha ha1 hk ψ‖ ≤
      homogeneousAlgebraConstant a k * ‖homogeneousFrequencyEmbedding a k ha ha1 hk ψ‖ := by
  apply LinearMap.opNorm_extendOfNorm_le (homogeneousFrequencyEmbedding_dense a k ha ha1 hk)
    (mul_nonneg (homogeneousAlgebraConstant_nonneg a k) (norm_nonneg _))
  exact homogeneousSchwartzConvolution_norm_le a k ha ha1 hk ψ

theorem homogeneousYConvolution_on_Schwartz (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ φ : 𝓢(E, ℂ)) :
    homogeneousYConvolution a k ha ha1 hk
      (homogeneousFrequencyEmbedding a k ha ha1 hk ψ)
      (homogeneousFrequencyEmbedding a k ha ha1 hk φ) =
      homogeneousFrequencyEmbedding a k ha ha1 hk (homogeneousSchwartzConvolution ψ φ) := by
  have h := LinearMap.extendOfNorm_eq
    (f := homogeneousConvolutionPartialLinear a k ha ha1 hk)
    (e := (homogeneousFrequencyEmbedding a k ha ha1 hk).toLinearMap)
    (homogeneousFrequencyEmbedding_dense a k ha ha1 hk)
    ⟨homogeneousAlgebraConstant a k, homogeneousConvolutionPartial_norm_le a k ha ha1 hk⟩ ψ
  change ((homogeneousConvolutionPartialLinear a k ha ha1 hk).extendOfNorm
    (homogeneousFrequencyEmbedding a k ha ha1 hk).toLinearMap
      (homogeneousFrequencyEmbedding a k ha ha1 hk ψ)) _ = _
  exact (congrArg (fun T : HomogeneousY a k →L[ℂ] HomogeneousY a k =>
    T (homogeneousFrequencyEmbedding a k ha ha1 hk φ)) h).trans
      (homogeneousConvolutionPartial_on_Schwartz a k ha ha1 hk ψ φ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousYProduct
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The homogeneous algebra is the actual pointwise physical product -/

open MeasureTheory
open scoped SchwartzMap Convolution FourierTransform ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radianFourierIntegral_schwartzConvolution (ψ φ : 𝓢(E, ℂ)) (ξ : E) :
    radianFourierIntegral (homogeneousSchwartzConvolution ψ φ) ξ =
      radianFourierIntegral ψ ξ * radianFourierIntegral φ ξ := by
  simp only [radianFourierIntegral_eq_fourier]
  have he : (homogeneousSchwartzConvolution ψ φ : E → ℂ) =
      (ψ : E → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (φ : E → ℂ) := by
    funext y
    exact SchwartzMap.convolution_apply _ ψ φ y
  rw [he]
  exact Real.fourier_mul_convolution_eq ψ.integrable φ.integrable _

theorem inverseRadianFourier_normalizedConvolution (ψ φ : 𝓢(E, ℂ)) (y : E) :
    inverseRadianFourier
      (((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) : ℂ) •
        (homogeneousSchwartzConvolution ψ φ : E → ℂ)) y =
      inverseRadianFourier ψ y * inverseRadianFourier φ y := by
  rw [inverseRadianFourier_smul]
  simp only [Pi.smul_apply, smul_eq_mul, inverseRadianFourier,
    radianFourierIntegral_schwartzConvolution]
  ring

theorem homogeneousYProduct_on_Schwartz (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ φ : 𝓢(E, ℂ)) :
    homogeneousYProduct a k ha ha1 hk
      (homogeneousFrequencyEmbedding a k ha ha1 hk ψ)
      (homogeneousFrequencyEmbedding a k ha ha1 hk φ) =
      homogeneousFrequencyEmbedding a k ha ha1 hk
        (((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) : ℂ) •
          homogeneousSchwartzConvolution ψ φ) := by
  simp only [homogeneousYProduct, smul_apply,
    homogeneousYConvolution_on_Schwartz, map_smul]

/-- Multiplication on Y agrees everywhere with multiplication of the represented functions. -/
theorem homogeneousYProduct_physical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f g : HomogeneousY a k) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk (homogeneousYProduct a k ha ha1 hk f g) y =
      homogeneousPhysicalCLM a k ha ha1 hk f y * homogeneousPhysicalCLM a k ha ha1 hk g y := by
  let P := homogeneousPhysicalCLM a k ha ha1 hk
  let B := homogeneousYProduct a k ha ha1 hk
  have hev : Continuous (fun h : C₀(E, ℂ) => h y) :=
    (BoundedContinuousFunction.evalCLM ℂ y).continuous.comp
      ZeroAtInftyContinuousMap.isometry_toBCF.continuous
  have hleft : Continuous (fun p : HomogeneousY a k × HomogeneousY a k => P (B p.1 p.2) y) :=
    (hev.comp P.continuous).comp ((B.continuous.comp continuous_fst).clm_apply continuous_snd)
  have hright : Continuous (fun p : HomogeneousY a k × HomogeneousY a k => P p.1 y * P p.2 y) :=
    ((hev.comp P.continuous).comp continuous_fst).mul
      ((hev.comp P.continuous).comp continuous_snd)
  have he := ((homogeneousFrequencyEmbedding_dense a k ha ha1 hk).prodMap
    (homogeneousFrequencyEmbedding_dense a k ha ha1 hk)).equalizer hleft hright (by
      funext p
      rcases p with ⟨ψ, φ⟩
      change homogeneousPhysicalCLM a k ha ha1 hk
        (homogeneousYProduct a k ha ha1 hk
          (homogeneousFrequencyEmbedding a k ha ha1 hk ψ)
          (homogeneousFrequencyEmbedding a k ha ha1 hk φ)) y =
        homogeneousPhysicalCLM a k ha ha1 hk (homogeneousFrequencyEmbedding a k ha ha1 hk ψ) y *
          homogeneousPhysicalCLM a k ha ha1 hk (homogeneousFrequencyEmbedding a k ha ha1 hk φ) y
      rw [homogeneousYProduct_on_Schwartz, homogeneousPhysicalCLM_rawSchwartz,
        homogeneousPhysicalCLM_rawSchwartz, homogeneousPhysicalCLM_rawSchwartz]
      exact inverseRadianFourier_normalizedConvolution ψ φ y)
  exact congrFun he (f, g)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousConjugation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Complex conjugation on the faithful homogeneous space -/

open MeasureTheory
open scoped SchwartzMap ComplexConjugate ZeroAtInfty

namespace DefocusingNLS

theorem homogeneousConjugation_norm_le (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) :
    ‖homogeneousConjugation a k ha ha1 hk f‖ ≤ ‖f‖ := by
  have h := LinearMap.norm_extendOfNorm_apply_le
    (f := (((homogeneousFrequencyEmbedding a k ha ha1 hk).restrictScalars ℝ).comp
      homogeneousSchwartzConjugation).toLinearMap)
    (e := ((homogeneousFrequencyEmbedding a k ha ha1 hk).restrictScalars ℝ).toLinearMap)
    (homogeneousFrequencyEmbedding_dense a k ha ha1 hk) 1
    (fun χ => by
      change ‖homogeneousFrequencyEmbedding a k ha ha1 hk (homogeneousSchwartzConjugation χ)‖ ≤
        1 * ‖homogeneousFrequencyEmbedding a k ha ha1 hk χ‖
      rw [one_mul]
      exact (homogeneousSchwartzConjugation_norm a k ha ha1 hk χ).le) f
  simpa only [homogeneousConjugation, one_mul] using h

@[simp] theorem homogeneousConjugation_norm (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) :
    ‖homogeneousConjugation a k ha ha1 hk f‖ = ‖f‖ := by
  apply le_antisymm (homogeneousConjugation_norm_le a k ha ha1 hk f)
  simpa only [homogeneousConjugation_involutive] using
    homogeneousConjugation_norm_le a k ha ha1 hk (homogeneousConjugation a k ha ha1 hk f)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousNonlinearity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual odd-power nonlinearity on the whole-space homogeneous algebra -/

open scoped ComplexConjugate ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousOddPower_physical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (f : HomogeneousY a k) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk (homogeneousOddPower a k ha ha1 hk m f) y =
      oddPowerNonlinearity m (homogeneousPhysicalCLM a k ha ha1 hk f y) := by
  induction m with
  | zero => simp [homogeneousOddPower, oddPowerNonlinearity]
  | succ m ih =>
    simp only [homogeneousOddPower, homogeneousYProduct_physical,
      homogeneousConjugation_physical, ih, oddPowerNonlinearity, pow_succ, starRingEnd_apply]
    ring

theorem contDiff_homogeneousOddPower (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) :
    ContDiff ℝ ⊤ (homogeneousOddPower a k ha ha1 hk m) := by
  induction m with
  | zero => exact contDiff_id
  | succ m ih =>
    exact ((homogeneousRealProduct a k ha ha1 hk).contDiff.comp
      (((homogeneousRealProduct a k ha ha1 hk).contDiff.comp ih).clm_apply
        (homogeneousConjugation a k ha ha1 hk).contDiff)).clm_apply contDiff_id

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLinearization
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual pointwise linearized potential on the homogeneous space -/

open Set
open scoped ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousOddPower_fderiv_physical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (q v : HomogeneousY a k) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk (fderiv ℝ (homogeneousOddPower a k ha ha1 hk m) q v) y =
      oddPowerDerivative m (homogeneousPhysicalCLM a k ha ha1 hk q y)
        (homogeneousPhysicalCLM a k ha ha1 hk v y) := by
  let L := (homogeneousPointEvaluation a k ha ha1 hk y).restrictScalars ℝ
  have hL (f : HomogeneousY a k) : L f = homogeneousPhysicalCLM a k ha ha1 hk f y := rfl
  have hN := ((contDiff_homogeneousOddPower a k ha ha1 hk m).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) q).hasFDerivAt
  have hleft := L.hasFDerivAt.comp q hN
  have hright := (hasFDerivAt_oddPowerNonlinearity m (L q)).comp q L.hasFDerivAt
  have heq : (fun f : HomogeneousY a k => L (homogeneousOddPower a k ha ha1 hk m f)) =
      (fun f : HomogeneousY a k => oddPowerNonlinearity m (L f)) := by
    funext f
    simpa only [hL] using homogeneousOddPower_physical a k ha ha1 hk m f y
  have hderiv : L.comp (fderiv ℝ (homogeneousOddPower a k ha ha1 hk m) q) =
      (oddPowerDerivative m (L q)).comp L := by
    apply hleft.unique
    simpa only [Function.comp_def, ← heq] using hright
  have h := congrArg (fun T : HomogeneousY a k →L[ℝ] ℂ => T v) hderiv
  simpa only [ContinuousLinearMap.comp_apply, hL] using h

theorem homogeneousLinearizedPotential_physical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (q v : HomogeneousY a k) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk (homogeneousLinearizedPotential a k ha ha1 hk m q v) y =
      -Complex.I * oddPowerDerivative m (homogeneousPhysicalCLM a k ha ha1 hk q y)
        (homogeneousPhysicalCLM a k ha ha1 hk v y) := by
  simp only [homogeneousLinearizedPotential, smul_apply, map_smul,
    ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, homogeneousOddPower_fderiv_physical]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDyadicSeries
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A quantitative dyadic criterion for membership in the faithful Y space

Summable bounds on normalized annular pieces give convergence in Y and
identify the physical representative of the sum.
-/

open MeasureTheory

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousDyadicPiece_norm_le (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (v : ℕ → HomogeneousY a k) (C : ℝ) (hC : ∀ n, ‖v n‖ ≤ C) (n : ℕ) :
    ‖homogeneousDyadicPiece a k ha ha1 hk v n‖ ≤ C * (2 ^ (-a) : ℝ) ^ n := by
  have h := homogeneousDilation_norm_le a k ((2 : ℝ) ^ n) ha ha1 hk
    (one_le_pow₀ (by norm_num)) (v n)
  rw [← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (hC n) (by positivity)).trans_eq (mul_comm _ _))

theorem summable_homogeneousDyadicPiece (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (v : ℕ → HomogeneousY a k) (C : ℝ) (hC : ∀ n, ‖v n‖ ≤ C) :
    Summable (homogeneousDyadicPiece a k ha ha1 hk v) := by
  have hr : ‖(2 ^ (-a) : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  exact ((summable_geometric_of_norm_lt_one hr).mul_left C).of_norm_bounded
    (homogeneousDyadicPiece_norm_le a k ha ha1 hk v C hC)

theorem homogeneousDyadicSeries_norm_le (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (v : ℕ → HomogeneousY a k) (C : ℝ) (hC : ∀ n, ‖v n‖ ≤ C) :
    ‖∑' n, homogeneousDyadicPiece a k ha ha1 hk v n‖ ≤ C / (1 - 2 ^ (-a)) := by
  have hr : ‖(2 ^ (-a) : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  simpa only [div_eq_mul_inv] using tsum_of_norm_bounded
    ((hasSum_geometric_of_norm_lt_one hr).mul_left C)
    (homogeneousDyadicPiece_norm_le a k ha ha1 hk v C hC)

theorem homogeneousDyadicSeries_physical (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (v : ℕ → HomogeneousY a k) (C : ℝ) (hC : ∀ n, ‖v n‖ ≤ C) (y : E) :
    homogeneousPhysicalCLM a k ha ha1 hk
      (∑' n, homogeneousDyadicPiece a k ha ha1 hk v n) y =
      ∑' n, (((2 : ℝ) ^ n) ^ (-2 * a) : ℝ) *
        homogeneousPhysicalCLM a k ha ha1 hk (v n) (((2 : ℝ) ^ n)⁻¹ • y) := by
  have hsum := (homogeneousPointEvaluation a k ha ha1 hk y).map_tsum
    (summable_homogeneousDyadicPiece a k ha ha1 hk v C hC)
  change homogeneousPhysicalCLM a k ha ha1 hk
    (∑' n, homogeneousDyadicPiece a k ha ha1 hk v n) y =
      ∑' n, homogeneousPhysicalCLM a k ha ha1 hk (homogeneousDyadicPiece a k ha ha1 hk v n) y at hsum
  rw [hsum]
  apply tsum_congr
  intro n
  exact homogeneousDilation_physical a k ((2 : ℝ) ^ n) ha ha1 hk
    (one_le_pow₀ (by norm_num)) (v n) y

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSymbolBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite Schwartz-jet control for normalized profile pieces

Continuity of the actual Schwartz-to-Y embedding reduces the remaining
annular estimate to finitely many weighted physical derivatives.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem exists_homogeneousSymbolJet_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (ψ : 𝓢(E, ℂ)) (D : ℝ), 0 ≤ D →
      (∀ n ≤ N, ∀ x : E, (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n ψ x‖ ≤ D) →
      ‖homogeneousSchwartzEmbedding a k ha ha1 hk ψ‖ ≤ C * D := by
  let T := (homogeneousSchwartzEmbedding a k ha ha1 hk).restrictScalars ℝ
  let q : Seminorm ℝ 𝓢(E, ℂ) := (normSeminorm ℝ (HomogeneousY a k)).comp T.toLinearMap
  have hq : Continuous q := T.continuous.norm
  obtain ⟨S, C, _, hC⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℝ E ℂ) q hq
  let N := S.sup (fun p : ℕ × ℕ => max p.1 p.2)
  refine ⟨N, C, C.coe_nonneg, ?_⟩
  intro ψ D hD hjet
  have hsemi : ∀ p ∈ S, schwartzSeminormFamily ℝ E ℂ p ψ ≤ D := by
    intro p hp
    have hpN : max p.1 p.2 ≤ N := Finset.le_sup (f := fun q : ℕ × ℕ => max q.1 q.2) hp
    have hi : p.1 ≤ N := (le_max_left _ _).trans hpN
    have hn : p.2 ≤ N := (le_max_right _ _).trans hpN
    apply SchwartzMap.seminorm_le_bound ℝ p.1 p.2 ψ hD
    intro x
    have hweight : ‖x‖ ^ p.1 ≤ (1 + ‖x‖) ^ N := by
      calc
        _ ≤ (1 + ‖x‖) ^ p.1 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
        _ ≤ _ := pow_le_pow_right₀ (by linarith [norm_nonneg x]) hi
    exact (mul_le_mul_of_nonneg_right hweight (norm_nonneg _)).trans (hjet p.2 hn x)
  have hsup : S.sup (schwartzSeminormFamily ℝ E ℂ) ψ ≤ D := by
    exact Seminorm.finset_sup_apply_le hD hsemi
  have hb := hC ψ
  change ‖homogeneousSchwartzEmbedding a k ha ha1 hk ψ‖ ≤ (C : ℝ) * _ at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hsup C.coe_nonneg)

/-- Uniform jets of the normalized annuli suffice for the dyadic Y reconstruction. -/
theorem exists_homogeneous_from_schwartz_annuli (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (ψ : ℕ → 𝓢(E, ℂ)) (D : ℝ), 0 ≤ D →
      (∀ j n, n ≤ N → ∀ x : E,
        (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n (ψ j) x‖ ≤ D) →
      ∃ q : HomogeneousY a k,
        (∀ y : E, homogeneousPhysicalCLM a k ha ha1 hk q y =
          ∑' j, (((2 : ℝ) ^ j) ^ (-2 * a) : ℝ) * ψ j (((2 : ℝ) ^ j)⁻¹ • y)) ∧
        ‖q‖ ≤ C * D / (1 - 2 ^ (-a)) := by
  obtain ⟨N, C, hC, hCb⟩ := exists_homogeneousSymbolJet_bound a k ha ha1 hk
  refine ⟨N, C, hC, ?_⟩
  intro ψ D hD hjet
  let v : ℕ → HomogeneousY a k := fun j => homogeneousSchwartzEmbedding a k ha ha1 hk (ψ j)
  have hv : ∀ j, ‖v j‖ ≤ C * D := fun j => hCb (ψ j) D hD (hjet j)
  refine ⟨∑' j, homogeneousDyadicPiece a k ha ha1 hk v j, ?_,
    homogeneousDyadicSeries_norm_le a k ha ha1 hk v (C * D) hv⟩
  intro y
  rw [homogeneousDyadicSeries_physical a k ha ha1 hk v (C * D) hv]
  apply tsum_congr
  intro j
  rw [show v j = homogeneousSchwartzEmbedding a k ha ha1 hk (ψ j) from rfl,
    homogeneousPhysicalCLM_Schwartz]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousAnnulusScaling
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Symbol estimates after normalization of a physical annulus

These estimates use the actual decay order `2 * a` of the profile.  The scale
factors cancel in every derivative, before applying a fixed annular cutoff.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem normalizedPhysicalProfile_jet_norm (a R : ℝ) (hR : 0 < R)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (normalizedPhysicalProfile a R Q) x‖ =
      R ^ (2 * a) * R ^ n * ‖iteratedFDeriv ℝ n Q (R • x)‖ := by
  have hin : ContDiff ℝ ∞ (fun x : E => Q (R • x)) :=
    hQ.comp (contDiff_id.const_smul R)
  unfold normalizedPhysicalProfile
  rw [iteratedFDeriv_const_smul_apply' ((hin.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).contDiffAt)]
  rw [iteratedFDeriv_comp_const_smul R (hQ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hR.le _),
    abs_of_nonneg (pow_nonneg hR.le n)]
  ring

theorem normalizedPhysicalProfile_symbol_bound (a R D : ℝ) (hR : 0 < R)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (n : ℕ) (x : E) (hx : x ≠ 0)
    (hD : ‖iteratedFDeriv ℝ n Q (R • x)‖ ≤
      D * ‖R • x‖ ^ (-2 * a - (n : ℝ))) :
    ‖iteratedFDeriv ℝ n (normalizedPhysicalProfile a R Q) x‖ ≤
      D * ‖x‖ ^ (-2 * a - (n : ℝ)) := by
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcancel : R ^ (2 * a) * R ^ n * ‖R • x‖ ^ (-2 * a - (n : ℝ)) =
      ‖x‖ ^ (-2 * a - (n : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR,
      Real.mul_rpow hR.le hxp.le, ← Real.rpow_natCast]
    calc
      _ = (R ^ (2 * a) * R ^ (n : ℝ) * R ^ (-2 * a - (n : ℝ))) *
          ‖x‖ ^ (-2 * a - (n : ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add hR, ← Real.rpow_add hR]
        have he : 2 * a + (n : ℝ) + (-2 * a - (n : ℝ)) = 0 := by ring
        rw [he, Real.rpow_zero, one_mul]
  rw [normalizedPhysicalProfile_jet_norm a R hR Q hQ n x]
  calc
    _ ≤ R ^ (2 * a) * R ^ n * (D * ‖R • x‖ ^ (-2 * a - (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hD (mul_nonneg (Real.rpow_nonneg hR.le _) (pow_nonneg hR.le n))
    _ = D * (R ^ (2 * a) * R ^ n * ‖R • x‖ ^ (-2 * a - (n : ℝ))) := by ring
    _ = _ := by rw [hcancel]

theorem normalizedPhysicalProfile_annulus_bound (a R D : ℝ) (ha : 0 < a)
    (hR : 0 < R) (hD : 0 ≤ D) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (N n : ℕ) (hn : n ≤ N) (x : E) (hx : (1 / 2 : ℝ) ≤ ‖x‖)
    (hsymbol : ‖iteratedFDeriv ℝ n Q (R • x)‖ ≤
      D * ‖R • x‖ ^ (-2 * a - (n : ℝ))) :
    ‖iteratedFDeriv ℝ n (normalizedPhysicalProfile a R Q) x‖ ≤
      D * (1 / 2 : ℝ) ^ (-2 * a - (N : ℝ)) := by
  have hxp : 0 < ‖x‖ := by linarith
  have hn' : (n : ℝ) ≤ N := by exact_mod_cast hn
  have hp : ‖x‖ ^ (-2 * a - (n : ℝ)) ≤ (1 / 2 : ℝ) ^ (-2 * a - (N : ℝ)) := by
    calc
      _ ≤ (1 / 2 : ℝ) ^ (-2 * a - (n : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hx
          (by have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _; linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
        (by linarith)
  exact (normalizedPhysicalProfile_symbol_bound a R D hR Q hQ n x
    (norm_pos_iff.mp hxp) hsymbol).trans (mul_le_mul_of_nonneg_left hp hD)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousAnnulusBounds
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform Schwartz estimates for normalized annular profile pieces -/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousAnnulusPiece_rescale (a R : ℝ) (hR : 0 < R) (κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ)) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (y : E) :
    (R ^ (-2 * a) : ℝ) * homogeneousAnnulusPiece a R κ hκ Q hQ (R⁻¹ • y) =
      κ (R⁻¹ • y) * Q y := by
  have hy : R • (R⁻¹ • y) = y := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hc : R ^ (-2 * a) * R ^ (2 * a) = 1 := by
    rw [← Real.rpow_add hR]
    have he : -2 * a + 2 * a = 0 := by ring
    rw [he, Real.rpow_zero]
  rw [homogeneousAnnulusPiece_apply, hy]
  change (↑(R ^ (-2 * a)) : ℂ) * (κ (R⁻¹ • y) *
    ((↑(R ^ (2 * a)) : ℂ) * Q y)) = _
  calc
    _ = ((↑(R ^ (-2 * a)) : ℂ) * (↑(R ^ (2 * a)) : ℂ)) *
        (κ (R⁻¹ • y) * Q y) := by ring
    _ = _ := by rw [← Complex.ofReal_mul, hc]; simp

theorem homogeneousAnnulusCutoffConstant_nonneg (κ : 𝓢(E, ℂ)) (N : ℕ) :
    0 ≤ homogeneousAnnulusCutoffConstant κ N := by
  unfold homogeneousAnnulusCutoffConstant
  positivity

theorem homogeneousAnnulusJetConstant_nonneg (a : ℝ) (κ : 𝓢(E, ℂ)) (N : ℕ) :
    0 ≤ homogeneousAnnulusJetConstant a κ N := by
  unfold homogeneousAnnulusJetConstant
  exact mul_nonneg (mul_nonneg (by positivity)
    (homogeneousAnnulusCutoffConstant_nonneg κ N)) (Real.rpow_nonneg (by norm_num) _)

theorem homogeneousAnnulusPiece_jet_bound (a R D : ℝ) (ha : 0 < a)
    (hR : 0 < R) (hD : 0 ≤ D) (κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ))
    (hκann : ∀ x ∈ tsupport (κ : E → ℂ), (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (N : ℕ)
    (hsymbol : ∀ n ≤ N, ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ)))
    (n : ℕ) (hn : n ≤ N) (x : E) :
    (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n
      (homogeneousAnnulusPiece a R κ hκ Q hQ) x‖ ≤
      homogeneousAnnulusJetConstant a κ N * D := by
  let B := D * (1 / 2 : ℝ) ^ (-2 * a - (N : ℝ))
  have hB : 0 ≤ B := mul_nonneg hD (Real.rpow_nonneg (by norm_num) _)
  by_cases hx : x ∈ tsupport (κ : E → ℂ)
  · have hxann := hκann x hx
    have hxs : x ≠ 0 := norm_pos_iff.mp (by linarith [hxann.1])
    have hj (j : ℕ) (hjN : j ≤ N) :
        ‖iteratedFDeriv ℝ j (normalizedPhysicalProfile a R Q) x‖ ≤ B := by
      apply normalizedPhysicalProfile_annulus_bound a R D ha hR hD Q hQ N j hjN x hxann.1
      exact hsymbol j hjN (R • x) (smul_ne_zero hR.ne' hxs)
    have hprod : ‖iteratedFDeriv ℝ n
        (homogeneousAnnulusPiece a R κ hκ Q hQ) x‖ ≤
        (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i κ) * B := by
      change ‖iteratedFDeriv ℝ n
        (fun y => κ y * normalizedPhysicalProfile a R Q y) x‖ ≤ _
      refine (norm_iteratedFDeriv_mul_le κ.smooth'
        (normalizedPhysicalProfile_contDiff a R Q hQ) x (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).trans ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _hi
      have hiN : n - i ≤ N := (Nat.sub_le n i).trans hn
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ κ i x)
          (Nat.cast_nonneg _))
        (hj (n - i) hiN) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _))
    have hsum : (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i κ) ≤
        homogeneousAnnulusCutoffConstant κ N := by
      unfold homogeneousAnnulusCutoffConstant
      exact Finset.single_le_sum
        (f := fun j : ℕ => ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 i κ)
        (fun j _ => by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    have hweight : (1 + ‖x‖) ^ N ≤ (3 : ℝ) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith [hxann.2]) _
    calc
      _ ≤ 3 ^ N * (homogeneousAnnulusCutoffConstant κ N * B) :=
        mul_le_mul hweight (hprod.trans (mul_le_mul_of_nonneg_right hsum hB))
          (norm_nonneg _) (by positivity)
      _ = _ := by unfold homogeneousAnnulusJetConstant B; ring
  · have hzero : iteratedFDeriv ℝ n
        (homogeneousAnnulusPiece a R κ hκ Q hQ) x = 0 := by
      by_contra hne
      have hm : x ∈ tsupport (fun y => κ y * normalizedPhysicalProfile a R Q y) :=
        support_iteratedFDeriv_subset n hne
      exact hx (tsupport_mul_subset_left hm)
    rw [hzero, norm_zero, mul_zero]
    exact mul_nonneg (homogeneousAnnulusJetConstant_nonneg a κ N) hD

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzTorusSampling
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Schwartz Fourier sampling in the exact expanding-torus space

The sampled coefficients carry the physical volume factor `(2πL)⁻¹²`.
Their exact `Y_L` vectors have norms bounded independently of `L ≥ 1`.
-/

open scoped SchwartzMap ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartzTorusSample_coefficient (a k L : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (hL : 1 ≤ L) (K : 𝓢(E, ℂ)) (n : frequencyLattice) :
    expandingFourierCoefficient a k L (schwartzTorusSample a k L ha1 hk hL K) n =
      schwartzLatticeCoefficient L K n := by
  change (((expandingSobolevWeight a k L n)⁻¹ : ℝ) : ℂ) *
      ((expandingSobolevWeight a k L n : ℂ) * schwartzLatticeCoefficient L K n) = _
  rw [← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (expandingSobolevWeight_pos a k L hL n).ne']
  simp

theorem exists_schwartzTorusSample_norm_bound (a k : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (K : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, ∀ hL : 1 ≤ L,
      ‖schwartzTorusSample a k L ha1 hk hL K‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := exists_weightedSchwartz_torus_sampling_bound a k ha1 hk K
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ?_⟩
  intro L hL
  have hn := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
    (schwartzTorusSample a k L ha1 hk hL K)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hn
  have hsq : ‖schwartzTorusSample a k L ha1 hk hL K‖ ^ 2 ≤ C := by
    rw [hn]
    exact (hb L hL).2
  nlinarith [Real.sq_sqrt hC, Real.sqrt_nonneg C,
    norm_nonneg (schwartzTorusSample a k L ha1 hk hL K)]

theorem schwartzTorusSample_function (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (K : 𝓢(E, ℂ)) (x : SchrodingerTorus) :
    expandingTorusFunction a k L (schwartzTorusSample a k L ha1 hk hL K) x =
      ∑' n, schwartzLatticeCoefficient L K n * torusCharacter n x := by
  rw [expandingTorusFunction_apply a k L ha ha1 hk hL]
  simp only [schwartzTorusSample_coefficient]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzSamplingDilation
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact dilation of the sampled expanding-torus vector

An annulus of physical radius R is sampled at effective period L/R.  The
canonical scale transfer gives exactly the decay factor R^(-a) for 1 ≤ R ≤ L.
-/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartzTorusSample_homogeneousDilation_norm_le (a k R L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (hR : 1 ≤ R) (hRL : R ≤ L) (K : 𝓢(E, ℂ)) :
    ‖schwartzTorusSample a k L ha1 hk (hR.trans hRL)
        (homogeneousFourierDilation a R (by linarith) K)‖ ≤
      R ^ (-a) * ‖schwartzTorusSample a k (L / R) ha1 hk
        ((le_div_iff₀ (by linarith : 0 < R)).mpr (by simpa using hRL)) K‖ := by
  have hRp : 0 < R := by linarith
  have hLp : 0 < L := by linarith
  have hLR : 1 ≤ L / R := (le_div_iff₀ hRp).mpr (by simpa using hRL)
  have hratio : L / (L / R) = R := by field_simp
  have hp : R ^ (-2 * a) * R ^ a = R ^ (-a) := by
    rw [← Real.rpow_add hRp]
    congr 1
    ring
  rw [schwartzTorusSample_homogeneousDilation a k R L ha ha1 hk hR hRL,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hRp.le _)]
  calc
    _ ≤ R ^ (-2 * a) * ((L / (L / R)) ^ a *
        ‖schwartzTorusSample a k (L / R) ha1 hk hLR K‖) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hRp.le _)
      exact (expandingScaleTransfer a k (L / R) L ha hk hLR
        (div_le_self hLp.le hR)).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right
            (expandingScaleTransfer_norm_le a k (L / R) L ha hk hLR
              (div_le_self hLp.le hR)) (norm_nonneg _))
    _ = _ := by rw [hratio, ← mul_assoc, hp]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzScaledCutoff
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform finite jets after a slowly varying cutoff

On normalized annuli the extra cutoff is χ(δ x), with 0 < δ ≤ 1.  Its
derivatives cost no inverse scale, so the same finite jet bound is uniform in δ.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartzCutoffJetConstant_nonneg (χ : 𝓢(E, ℂ)) (N : ℕ) :
    0 ≤ schwartzCutoffJetConstant χ N := by
  unfold schwartzCutoffJetConstant
  positivity

theorem schwartzScaledCutoff_jet_bound (δ D : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hD : 0 ≤ D) (χ ψ : 𝓢(E, ℂ)) (hψ : HasCompactSupport (ψ : E → ℂ))
    (N : ℕ)
    (hjet : ∀ n ≤ N, ∀ x : E, (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n ψ x‖ ≤ D)
    (n : ℕ) (hn : n ≤ N) (x : E) :
    (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n (schwartzScaledCutoff δ χ ψ hψ) x‖ ≤
      schwartzCutoffJetConstant χ N * D := by
  have hχ (j : ℕ) : ‖iteratedFDeriv ℝ j (fun y : E => χ (δ • y)) x‖ ≤
      SchwartzMap.seminorm ℝ 0 j χ := by
    have hd : iteratedFDeriv ℝ j (fun y : E => χ (δ • y)) x =
        δ ^ j • iteratedFDeriv ℝ j χ (δ • x) := by
      simpa only using! congrFun
        (iteratedFDeriv_comp_const_smul δ (χ.smooth'.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))) x
    rw [hd]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hδ j)]
    calc
      _ ≤ 1 * SchwartzMap.seminorm ℝ 0 j χ :=
        mul_le_mul (pow_le_one₀ hδ.le hδ1)
          (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ χ j (δ • x))
          (norm_nonneg _) (by positivity)
      _ = _ := one_mul _
  have hp : ‖iteratedFDeriv ℝ n (schwartzScaledCutoff δ χ ψ hψ) x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i ψ x‖ *
          ‖iteratedFDeriv ℝ (n - i) (fun y : E => χ (δ • y)) x‖ := by
    exact norm_iteratedFDeriv_mul_le ψ.smooth'
      (χ.smooth'.comp (contDiff_id.const_smul δ)) x (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hsum : (∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 (n - i) χ) ≤
      schwartzCutoffJetConstant χ N := by
    unfold schwartzCutoffJetConstant
    exact Finset.single_le_sum (f := fun j : ℕ => ∑ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 (j - i) χ)
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  calc
    _ ≤ (1 + ‖x‖) ^ N * (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ x‖ *
          ‖iteratedFDeriv ℝ (n - i) (fun y : E => χ (δ • y)) x‖) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ((1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ i ψ x‖) *
          ‖iteratedFDeriv ℝ (n - i) (fun y : E => χ (δ • y)) x‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * D *
        SchwartzMap.seminorm ℝ 0 (n - i) χ := by
      apply Finset.sum_le_sum
      intro i hi
      have hiN : i ≤ N := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hn
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hjet i hiN x) (Nat.cast_nonneg _))
        (hχ (n - i)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hD)
    _ = (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * SchwartzMap.seminorm ℝ 0 (n - i) χ) * D := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum hD

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzCutoffAnnulusSampling
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform samples of cutoff profile annuli

This combines actual symbol jets, a cutoff varying at scale L, and the exact
radius-R sampling law.  All constants are independent of 1 ≤ R ≤ L.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem cutoffProfileAnnulus_physical (a R L : ℝ) (hR : 0 < R) (hL : 0 < L)
    (χ κ : 𝓢(E, ℂ)) (hκ : HasCompactSupport (κ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (y : E) :
    schwartzPhysicalDilation a R hR (cutoffProfileAnnulus a R L χ κ hκ Q hQ) y =
      κ (R⁻¹ • y) * Q y * χ (L⁻¹ • y) := by
  have harg : (R / L) • (R⁻¹ • y) = L⁻¹ • y := by
    rw [smul_smul]
    congr 1
    field_simp
  rw [schwartzPhysicalDilation_apply]
  change (R ^ (-2 * a) : ℝ) *
    (homogeneousAnnulusPiece a R κ hκ Q hQ (R⁻¹ • y) *
      χ ((R / L) • (R⁻¹ • y))) = _
  rw [harg, ← mul_assoc, homogeneousAnnulusPiece_rescale a R hR]

theorem exists_cutoffProfileAnnulus_sampling_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ κ : 𝓢(E, ℂ)) (hκ : HasCompactSupport (κ : E → ℂ))
    (hκann : ∀ x ∈ tsupport (κ : E → ℂ), (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
      (D : ℝ), 0 ≤ D →
      (∀ n ≤ N, ∀ y : E, y ≠ 0 →
        ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) →
      ∀ (R L : ℝ) (hR : 1 ≤ R) (hRL : R ≤ L),
        ‖schwartzTorusSample a k L ha1 hk (hR.trans hRL)
          (radianFourierKernel (schwartzPhysicalDilation a R (by linarith)
            (cutoffProfileAnnulus a R L χ κ hκ Q hQ)))‖ ≤ C * D * R ^ (-a) := by
  obtain ⟨N, C, hC, hbound⟩ := exists_schwartzTorusSample_physicalJet_bound a k ha1 hk
  refine ⟨N, C * schwartzCutoffJetConstant χ N * homogeneousAnnulusJetConstant a κ N,
    mul_nonneg (mul_nonneg hC (schwartzCutoffJetConstant_nonneg χ N))
      (homogeneousAnnulusJetConstant_nonneg a κ N), ?_⟩
  intro Q hQ D hD hsymbol R L hR hRL
  have hRp : 0 < R := by linarith
  have hLp : 0 < L := by linarith
  have hLR : 1 ≤ L / R := (le_div_iff₀ hRp).mpr (by simpa using hRL)
  have hδp : 0 < R / L := div_pos hRp hLp
  have hδ1 : R / L ≤ 1 := (div_le_one hLp).mpr hRL
  have hjet : ∀ n ≤ N, ∀ x : E, (1 + ‖x‖) ^ N *
      ‖iteratedFDeriv ℝ n (cutoffProfileAnnulus a R L χ κ hκ Q hQ) x‖ ≤
        schwartzCutoffJetConstant χ N * (homogeneousAnnulusJetConstant a κ N * D) := by
    intro n hn x
    exact schwartzScaledCutoff_jet_bound (R / L) (homogeneousAnnulusJetConstant a κ N * D)
      hδp hδ1 (mul_nonneg (homogeneousAnnulusJetConstant_nonneg a κ N) hD)
      χ (homogeneousAnnulusPiece a R κ hκ Q hQ)
      (hκ.mul_right (f' := normalizedPhysicalProfile a R Q)) N
      (fun n hn x => homogeneousAnnulusPiece_jet_bound a R D ha hRp hD κ hκ hκann
        Q hQ N hsymbol n hn x) n hn x
  have hj := hbound (cutoffProfileAnnulus a R L χ κ hκ Q hQ)
    (schwartzCutoffJetConstant χ N * (homogeneousAnnulusJetConstant a κ N * D))
    (mul_nonneg (schwartzCutoffJetConstant_nonneg χ N)
      (mul_nonneg (homogeneousAnnulusJetConstant_nonneg a κ N) hD))
    hjet (L / R) hLR
  rw [radianFourierKernel_schwartzPhysicalDilation]
  exact (schwartzTorusSample_homogeneousDilation_norm_le a k R L ha ha1 hk hR hRL
    (radianFourierKernel (cutoffProfileAnnulus a R L χ κ hκ Q hQ))).trans
      ((mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hRp.le _)).trans_eq (by ring))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCommutatorSymbol
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # One frequency gain in the actual ordered derivative commutator

The difference of the two ordered Fourier symbols loses one power of the
large frequency. This is the algebraic input for the high-energy compact
commutator; no compactness or operator estimate is assumed here.
-/

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousOrderedSymbol_sub_le (N : ℕ) (j : Fin (N + 1) → Fin 12) (ξ η : E) :
    ‖homogeneousOrderedSymbol (N + 1) j ξ - homogeneousOrderedSymbol (N + 1) j η‖ ≤
      (N + 1 : ℕ) * ‖ξ - η‖ * (‖ξ‖ + ‖η‖) ^ N := by
  induction N with
  | zero =>
      simp only [homogeneousOrderedSymbol, Fin.prod_univ_succ, Fin.prod_univ_zero, Nat.zero_add, Nat.cast_one,
        one_mul, pow_zero, mul_one]
      rw [← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real]
      exact PiLp.norm_apply_le (ξ - η) (j 0)
  | succ N ih =>
      let R := ‖ξ‖ + ‖η‖
      let d := ‖ξ - η‖
      let A := ((ξ (j 0) : ℂ) * Complex.I)
      let B := ((η (j 0) : ℂ) * Complex.I)
      let P := homogeneousOrderedSymbol (N + 1) (Fin.tail j) ξ
      let Q := homogeneousOrderedSymbol (N + 1) (Fin.tail j) η
      have hR : 0 ≤ R := by dsimp [R] <;> positivity
      have hd : 0 ≤ d := norm_nonneg _
      have hA' : ‖A‖ ≤ ‖ξ‖ := by
        simpa only [A, norm_mul, Complex.norm_real, Complex.norm_I, mul_one] using
          PiLp.norm_apply_le ξ (j 0)
      have hA : ‖A‖ ≤ R := hA'.trans (le_add_of_nonneg_right (norm_nonneg η))
      have hAB : ‖A - B‖ ≤ d := by
        dsimp only [A, B, d]
        rw [← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real]
        exact PiLp.norm_apply_le (ξ - η) (j 0)
      have hQ : ‖Q‖ ≤ R ^ (N + 1) := (homogeneousOrderedSymbol_norm_le (N + 1) (Fin.tail j) η).trans
        (pow_le_pow_left₀ (norm_nonneg η) (le_add_of_nonneg_left (norm_nonneg ξ)) _)
      have hPQ : ‖P - Q‖ ≤ (N + 1 : ℕ) * d * R ^ N := ih (Fin.tail j)
      have hξ : homogeneousOrderedSymbol (N + 1 + 1) j ξ = A * P := by
        simpa only [homogeneousOrderedSymbol, A, P, Fin.tail_def] using
          Fin.prod_univ_succ (fun i => (ξ (j i) : ℂ) * Complex.I)
      have hη : homogeneousOrderedSymbol (N + 1 + 1) j η = B * Q := by
        simpa only [homogeneousOrderedSymbol, B, Q, Fin.tail_def] using
          Fin.prod_univ_succ (fun i => (η (j i) : ℂ) * Complex.I)
      rw [hξ, hη]
      calc
        _ = ‖A * (P - Q) + (A - B) * Q‖ := by congr 1; ring
        _ ≤ ‖A‖ * ‖P - Q‖ + ‖A - B‖ * ‖Q‖ := by
          simpa only [norm_mul] using norm_add_le (A * (P - Q)) ((A - B) * Q)
        _ ≤ R * ((N + 1 : ℕ) * d * R ^ N) + d * R ^ (N + 1) := by
          exact add_le_add (mul_le_mul hA hPQ (norm_nonneg _) hR)
            (mul_le_mul hAB hQ (norm_nonneg _) hd)
        _ = _ := by simp only [Nat.cast_add, Nat.cast_one, pow_succ] <;> ring

theorem homogeneousOrderedSymbol_highFrequency (N : ℕ) (j : Fin (N + 1) → Fin 12)
    (ξ η : E) (R : ℝ) (hR : 1 ≤ R) (hη : R ≤ ‖η‖) :
    ‖homogeneousOrderedSymbol (N + 1) j ξ - homogeneousOrderedSymbol (N + 1) j η‖ ≤
      ((N + 1 : ℕ) / R) * ‖ξ - η‖ * (2 + ‖ξ - η‖) ^ N * ‖η‖ ^ (N + 1) := by
  have hη1 : 1 ≤ ‖η‖ := hR.trans hη
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have ht : ‖ξ‖ ≤ ‖ξ - η‖ + ‖η‖ := by
    calc
      ‖ξ‖ = ‖ξ - η + η‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hsum : ‖ξ‖ + ‖η‖ ≤ (2 + ‖ξ - η‖) * ‖η‖ := by
    nlinarith [norm_nonneg (ξ - η), mul_le_mul_of_nonneg_left hη1 (norm_nonneg (ξ - η))]
  have hpow : (‖ξ‖ + ‖η‖) ^ N ≤ (2 + ‖ξ - η‖) ^ N * ‖η‖ ^ N := by
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hsum N
  have hgain : ‖η‖ ^ N ≤ R⁻¹ * ‖η‖ ^ (N + 1) := by
    have hi : R * ‖η‖ ^ N ≤ ‖η‖ ^ (N + 1) := by
      simpa only [pow_succ, mul_comm] using mul_le_mul_of_nonneg_right hη (pow_nonneg (norm_nonneg η) N)
    have hh := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hr.le)
    simpa only [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] using hh
  calc
    _ ≤ (N + 1 : ℕ) * ‖ξ - η‖ * (‖ξ‖ + ‖η‖) ^ N :=
      homogeneousOrderedSymbol_sub_le N j ξ η
    _ ≤ (N + 1 : ℕ) * ‖ξ - η‖ * ((2 + ‖ξ - η‖) ^ N * ‖η‖ ^ N) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ (N + 1 : ℕ) * ‖ξ - η‖ * ((2 + ‖ξ - η‖) ^ N * (R⁻¹ * ‖η‖ ^ (N + 1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgain (by positivity)) (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingOrderedEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Ordered derivative components of the exact torus high energy -/

open scoped ENNReal

namespace DefocusingNLS

theorem expandingOrderedFourierEnergy_norm_sq (a L : ℝ) (N : ℕ) (hL : 1 ≤ L) (f : FourierL2) :
    (∑ j : Fin N → Fin 12, ‖expandingOrderedFourierEnergy a L N hL j f‖ ^ 2) =
      ‖expandingHighEnergy a N L hL f‖ ^ 2 := by
  have hs (j : Fin N → Fin 12) : HasSum
      (fun n => ‖expandingOrderedFourierEnergy a L N hL j f n‖ ^ 2)
      (‖expandingOrderedFourierEnergy a L N hL j f‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (p := 2) (by norm_num) (expandingOrderedFourierEnergy a L N hL j f)
  have hsum := hasSum_sum (s := Finset.univ) (fun j _ => hs j)
  rw [← hsum.tsum_eq, expandingHighEnergy, fourierEnergyComponent_norm_sq]
  apply tsum_congr
  intro n
  simp only [expandingOrderedFourierEnergy_apply, norm_mul, mul_pow]
  rw [← Finset.sum_mul, expandingOrderedMultiplier_sq_sum a L N hL n]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_FourierBoundedMultiplier
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded Fourier multipliers in the exact normalized torus space -/

open scoped ENNReal

namespace DefocusingNLS

theorem fourierBoundedMultiplier_norm_le (c : ℝ) (hc : 0 ≤ c)
    (w : frequencyLattice → ℂ) (hw : ∀ n, ‖w n‖ ≤ c) (f : FourierL2) :
    ‖fourierBoundedMultiplier c hc w hw f‖ ≤ c * ‖f‖ :=
  fourierMultiplierVector_norm_le c hc w hw f

theorem expandingFourierCoefficient_multiplier (a k L c : ℝ) (hc : 0 ≤ c)
    (w : frequencyLattice → ℂ) (hw : ∀ n, ‖w n‖ ≤ c) (f : FourierL2) (n : frequencyLattice) :
    expandingFourierCoefficient a k L (fourierBoundedMultiplier c hc w hw f) n =
      w n * expandingFourierCoefficient a k L f n := by
  simp only [expandingFourierCoefficient, fourierBoundedMultiplier_apply]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPeriodizationFunction
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual continuous periodization in twelve dimensions

Schwartz decay gives local normal convergence of lattice translates.  The
resulting function descends to the genuine product torus.
-/

open Set Filter Topology TopologicalSpace
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem frequencyCoordinatesEquiv_apply (n : frequencyLattice) :
    frequencyCoordinatesEquiv n = frequencyCoordinates n := rfl

theorem summable_norm_schwartz_lattice (K : 𝓢(E, ℂ)) (x : E) :
    Summable (fun n : frequencyLattice => ‖K (x + n)‖) := by
  let S : Compacts E := ⟨{x}, isCompact_singleton⟩
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
    (summable_schwartzLatticeTranslate_restrict K S)
  intro n
  exact ((schwartzLatticeTranslate K n).restrict S).norm_coe_le_norm ⟨x, rfl⟩

theorem schwartzPeriodizedTorus_projection (K : 𝓢(E, ℂ)) (x : E) :
    schwartzPeriodizedTorus K (unitTorusProjection x) = schwartzPeriodization K x := by
  apply schwartzPeriodization_eq_of_projection_eq
  exact Function.rightInverse_surjInv unitTorusProjection_isOpenQuotientMap.surjective _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPeriodizationIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Integration of the genuine lattice periodization

The fundamental-cell integral of a periodized Schwartz function, twisted by
a periodic unit-modulus character, is its whole-space integral.
-/

open Set MeasureTheory TopologicalSpace
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem frequencyCell_isAddFundamentalDomain :
    IsAddFundamentalDomain frequencyLattice frequencyCell (volume : Measure E) := by
  exact ZSpan.isAddFundamentalDomain (EuclideanSpace.basisFun (Fin 12) ℝ).toBasis volume

theorem frequencyCell_isBounded : Bornology.IsBounded frequencyCell :=
  ZSpan.fundamentalDomain_isBounded _

theorem frequencyCell_volume_lt_top : volume frequencyCell < ⊤ :=
  (measure_mono subset_closure).trans_lt frequencyCell_isBounded.isCompact_closure.measure_lt_top

theorem schwartzPeriodization_twisted_integral (K : 𝓢(E, ℂ)) (e : C(E, ℂ))
    (he : ∀ x, ‖e x‖ = 1)
    (hperiod : ∀ (x : E) (n : frequencyLattice), e (x + n) = e x) :
    (∫ x in frequencyCell, e x * schwartzPeriodization K x) = ∫ x, e x * K x := by
  let S : Compacts E := ⟨closure frequencyCell, frequencyCell_isBounded.isCompact_closure⟩
  have hI (n : frequencyLattice) :
      IntegrableOn (fun x : E => e x * K (x + n)) frequencyCell := by
    have hc : Continuous (fun x : E => e x * K (x + n)) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact S.isCompact).mono_set subset_closure
  have hnorm (n : frequencyLattice) (x : E) : ‖e x * K (x + n)‖ = ‖K (x + n)‖ := by
    rw [norm_mul, he, one_mul]
  have hsum : Summable (fun n : frequencyLattice =>
      ∫ x in frequencyCell, ‖e x * K (x + n)‖) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _
      ((summable_schwartzLatticeTranslate_restrict K S).mul_right (volume.real frequencyCell))
    intro n
    rw [← Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    apply norm_setIntegral_le_of_norm_le_const frequencyCell_volume_lt_top
    intro x hx
    rw [norm_norm, hnorm]
    exact ((schwartzLatticeTranslate K n).restrict S).norm_coe_le_norm ⟨x, subset_closure hx⟩
  have hwhole : Integrable (fun x : E => e x * K x) := by
    apply K.integrable.bdd_mul e.continuous.aestronglyMeasurable
    filter_upwards [] with x
    exact (he x).le
  calc
    _ = ∫ x in frequencyCell, ∑' n : frequencyLattice, e x * K (x + n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [schwartzPeriodization_apply, tsum_mul_left]
    _ = ∑' n : frequencyLattice, ∫ x in frequencyCell, e x * K (x + n) :=
      (integral_tsum_of_summable_integral_norm hI hsum).symm
    _ = ∑' n : frequencyLattice, ∫ x in frequencyCell, e ((n : E) + x) * K ((n : E) + x) := by
      apply tsum_congr
      intro n
      apply integral_congr_ae
      filter_upwards [] with x
      rw [add_comm (n : E) x, hperiod]
    _ = _ := (frequencyCell_isAddFundamentalDomain.integral_eq_tsum'' _ hwhole).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPoissonSummation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevRealBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Poisson summation for the actual twelve-dimensional Fourier lattice

The periodic function is the locally normally convergent sum of Schwartz
translates.  Computing its Fourier coefficients on a fundamental cell and
using the existing multivariate Fourier basis identifies its Fourier series.
-/

open Set MeasureTheory
open scoped SchwartzMap FourierTransform RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

attribute [local instance] OAI.DefocusingNLS.instMeasureSpaceUnitAddCircle_solutions
theorem unitTorus_integral_eq_frequencyCell (f : UnitAddTorus (Fin 12) → ℂ) :
    (∫ x : UnitAddTorus (Fin 12), f x) =
      ∫ x in frequencyCell, f (unitTorusProjection x) := by
  let A : Set (Fin 12 → ℝ) := Set.pi Set.univ (fun _ => Ico (0 : ℝ) 1)
  let B : Set (Fin 12 → ℝ) := Set.pi Set.univ (fun _ => Ioc (0 : ℝ) 1)
  have hB : B = {x : Fin 12 → ℝ | ∀ i, x i ∈ Ioc 0 1} := by
    ext x
    simp [B]
  have hAB : A =ᵐ[volume] B := by
    exact Measure.ae_eq_set_pi (fun _ _ => Ico_ae_eq_Ioc)
  have hcell : (WithLp.ofLp : E → Fin 12 → ℝ) ⁻¹' A = frequencyCell := by
    ext x
    simp only [A, frequencyCell, ZSpan.mem_fundamentalDomain, Set.mem_preimage,
      Set.mem_pi, Set.mem_univ, forall_const,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  calc
    _ = ∫ x in B, f (fun j => (x j : UnitAddCircle)) := by
      rw [hB]
      simpa only [zero_add] using!
        UnitAddTorus.integral_preimage f (fun _ => 0)
    _ = ∫ x in A, f (fun j => (x j : UnitAddCircle)) := setIntegral_congr_set hAB.symm
    _ = _ := by
      have h := (PiLp.volume_preserving_ofLp (Fin 12)).setIntegral_preimage_emb
        (MeasurableEquiv.toLp 2 (Fin 12 → ℝ)).symm.measurableEmbedding
        (fun x : Fin 12 → ℝ => f (fun j => (x j : UnitAddCircle))) A
      simpa only [hcell, unitTorusProjection] using! h.symm

theorem integerFourierCharacter_norm (n : frequencyLattice) (x : E) :
    ‖integerFourierCharacter n x‖ = 1 := by
  simp [integerFourierCharacter, UnitAddTorus.mFourier, norm_prod, fourier_apply,
    Circle.norm_coe]

theorem unitTorusProjection_add_lattice (x : E) (n : frequencyLattice) :
    unitTorusProjection (x + n) = unitTorusProjection x := by
  funext j
  change ((x j + (n : E) j : ℝ) : UnitAddCircle) = (x j : UnitAddCircle)
  rw [AddCircle.coe_add, add_eq_left]
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  refine ⟨frequencyCoordinates n j, ?_⟩
  simpa only [zsmul_eq_mul, mul_one] using frequencyCoordinates_coe n j

theorem integerFourierCharacter_periodic (m n : frequencyLattice) (x : E) :
    integerFourierCharacter m (x + n) = integerFourierCharacter m x := by
  change UnitAddTorus.mFourier _ (unitTorusProjection (x + n)) = _
  rw [unitTorusProjection_add_lattice]
  rfl

theorem integerFourierCharacter_exp (n : frequencyLattice) (x : E) :
    integerFourierCharacter n x =
      Complex.exp (((2 * Real.pi * ⟪x, (n : E)⟫ : ℝ) : ℂ) * Complex.I) := by
  simp only [integerFourierCharacter, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    UnitAddTorus.mFourier, unitTorusProjection, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  simp only [PiLp.inner_apply, Real.inner_apply, Complex.ofReal_mul,
    Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← frequencyCoordinates_coe n j]
  push_cast
  ring

theorem schwartzPeriodizedTorus_fourierCoeff (K : 𝓢(E, ℂ)) (n : frequencyLattice) :
    UnitAddTorus.mFourierCoeff (schwartzPeriodizedTorus K) (frequencyCoordinates n) =
      𝓕 (K : E → ℂ) (n : E) := by
  have hneg : -frequencyCoordinates n = frequencyCoordinates (-n) := by
    funext j
    exact (frequencyCoordinates_neg n j).symm
  unfold UnitAddTorus.mFourierCoeff
  rw [unitTorus_integral_eq_frequencyCell]
  simp only [schwartzPeriodizedTorus_projection, smul_eq_mul, hneg]
  change (∫ x in frequencyCell, integerFourierCharacter (-n) x * schwartzPeriodization K x) = _
  rw [schwartzPeriodization_twisted_integral K (integerFourierCharacter (-n))
    (integerFourierCharacter_norm (-n)) (fun x m => integerFourierCharacter_periodic (-n) m x)]
  rw [Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  rw [integerFourierCharacter_exp]
  simp only [Submodule.coe_neg, inner_neg_right, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem schwartz_poisson_summation (K : 𝓢(E, ℂ)) (x : E) :
    (∑' n : frequencyLattice, K (x + n)) =
      ∑' n : frequencyLattice, 𝓕 (K : E → ℂ) (n : E) * integerFourierCharacter n x := by
  have hS : Summable (fun n : frequencyLattice => 𝓕 (K : E → ℂ) (n : E)) := by
    apply Summable.of_norm
    simpa only [zero_add, SchwartzMap.fourier_coe] using!
      summable_norm_schwartz_lattice (𝓕 K) (0 : E)
  have hc : Summable (UnitAddTorus.mFourierCoeff (schwartzPeriodizedTorus K)) := by
    apply frequencyCoordinatesEquiv.toEquiv.summable_iff.mp
    change Summable (fun n : frequencyLattice =>
      UnitAddTorus.mFourierCoeff (schwartzPeriodizedTorus K) (frequencyCoordinates n))
    simpa only [frequencyCoordinatesEquiv_apply, schwartzPeriodizedTorus_fourierCoeff] using hS
  have ht := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hc (unitTorusProjection x)
  have heq := (frequencyCoordinatesEquiv.toEquiv.hasSum_iff).mpr ht
  change HasSum (fun n : frequencyLattice =>
    UnitAddTorus.mFourierCoeff (schwartzPeriodizedTorus K) (frequencyCoordinates n) *
      UnitAddTorus.mFourier (frequencyCoordinates n) (unitTorusProjection x)) _ at heq
  simp only [schwartzPeriodizedTorus_fourierCoeff] at heq
  rw [schwartzPeriodizedTorus_projection, schwartzPeriodization_apply] at heq
  exact heq.tsum_eq.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPhysicalSampling
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousSchwartzEmbedding_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.radianFourierCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The physical function of the uniformly bounded sampled vector

With the exact radian Fourier normalization, the sampled `Y_L` vector is
the periodization of the original physical Schwartz function at period `2πL`.
-/

open scoped SchwartzMap FourierTransform RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem periodizationRescale_apply (L : ℝ) (hL : 0 < L) (ψ : 𝓢(E, ℂ)) (x : E) :
    periodizationRescale L hL ψ x = ψ ((2 * Real.pi * L) • x) := by
  simp [periodizationRescale]

theorem fourier_periodizationRescale (L : ℝ) (hL : 0 < L) (ψ : 𝓢(E, ℂ))
    (n : frequencyLattice) :
    𝓕 (periodizationRescale L hL ψ : E → ℂ) (n : E) =
      schwartzLatticeCoefficient L (radianFourierKernel ψ) n := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hd : 0 < 2 * Real.pi * L := by positivity
  have hstd (f : E → ℂ) : radianFourierIntegral f ((2 * Real.pi) • (n : E)) =
      𝓕 f (n : E) := by
    rw [radianFourierIntegral_eq_fourier, smul_smul, inv_mul_cancel₀ hp, one_smul]
  rw [← hstd]
  have hfun : (periodizationRescale L hL ψ : E → ℂ) =
      fun x => ψ (((2 * Real.pi * L)⁻¹)⁻¹ • x) := by
    funext x
    rw [periodizationRescale_apply, inv_inv]
  rw [hfun, radianFourier_dilation (2 * Real.pi * L)⁻¹ (inv_pos.mpr hd)]
  have harg : (2 * Real.pi * L)⁻¹ • ((2 * Real.pi) • (n : E)) = L⁻¹ • (n : E) := by
    rw [smul_smul]
    congr 1
    field_simp
  rw [harg, inv_pow]
  simp only [schwartzLatticeCoefficient, radianFourierKernel_apply, Complex.real_smul]

theorem integerFourierCharacter_rescale (L : ℝ) (_hL : 0 < L)
    (n : frequencyLattice) (y : E) :
    integerFourierCharacter n ((2 * Real.pi * L)⁻¹ • y) =
      spatialFourierCharacter n (L⁻¹ • y) := by
  rw [integerFourierCharacter_exp]
  unfold spatialFourierCharacter
  simp only [real_inner_smul_left]
  congr 1
  push_cast
  field_simp

theorem schwartz_physical_sampling_series (L : ℝ) (hL : 0 < L)
    (ψ : 𝓢(E, ℂ)) (y : E) :
    (∑' n : frequencyLattice, ψ (y + (2 * Real.pi * L) • (n : E))) =
      ∑' n : frequencyLattice, schwartzLatticeCoefficient L (radianFourierKernel ψ) n *
        spatialFourierCharacter n (L⁻¹ • y) := by
  have h := schwartz_poisson_summation (periodizationRescale L hL ψ)
    ((2 * Real.pi * L)⁻¹ • y)
  have hl (n : frequencyLattice) :
      periodizationRescale L hL ψ ((2 * Real.pi * L)⁻¹ • y + (n : E)) =
        ψ (y + (2 * Real.pi * L) • (n : E)) := by
    rw [periodizationRescale_apply, smul_add, smul_smul,
      mul_inv_cancel₀ (show (2 * Real.pi * L : ℝ) ≠ 0 by positivity), one_smul]
  simpa only [hl, fourier_periodizationRescale, integerFourierCharacter_rescale L hL] using h

theorem schwartzTorusSample_physical (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (ψ : 𝓢(E, ℂ)) (y : E) :
    expandingTorusFunction a k L
        (schwartzTorusSample a k L ha1 hk hL (radianFourierKernel ψ))
        (euclideanToTorus (L⁻¹ • y)) =
      ∑' n : frequencyLattice, ψ (y + (2 * Real.pi * L) • (n : E)) := by
  rw [schwartzTorusSample_function a k L ha ha1 hk hL]
  simp only [torusCharacter_euclidean]
  exact (schwartz_physical_sampling_series L (by linarith) ψ y).symm

theorem one_le_norm_frequencyLattice {n : frequencyLattice} (hn : n ≠ 0) : 1 ≤ ‖n‖ := by
  classical
  have hex : ∃ j : Fin 12, frequencyCoordinates n j ≠ 0 := by
    by_contra! h
    apply hn
    apply frequencyCoordinatesEquiv.injective
    rw [map_zero]
    funext j
    exact h j
  obtain ⟨j, hj⟩ := hex
  have hz : (1 : ℝ) ≤ |(frequencyCoordinates n j : ℝ)| := by
    exact_mod_cast Int.one_le_abs hj
  nlinarith [frequencyCoordinates_sq_le n j, sq_abs (frequencyCoordinates n j : ℝ),
    norm_nonneg n]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_UnitTorusCoefficients
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Recovering the physical coefficients from the continuous Fourier series -/

open MeasureTheory
open scoped RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

attribute [local instance] OAI.DefocusingNLS.instIsProbabilityMeasureUnitAddCircleVolume_solutions
theorem unitTorusCoefficient_mFourier (n m : Fin 12 → ℤ) :
    unitTorusCoefficient n (UnitAddTorus.mFourier m) = if n = m then 1 else 0 := by
  change inner ℂ (UnitAddTorus.mFourierLp 2 n) (UnitAddTorus.mFourierLp 2 m) = _
  exact (orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier) n m

theorem summable_expandingUnitTorusTerm (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) :
    Summable (expandingUnitTorusTerm a k L f) := by
  apply Summable.of_norm
  simpa only [expandingUnitTorusTerm, norm_smul, UnitAddTorus.mFourier_norm, mul_one] using
    summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL f

theorem expandingUnitTorusFunction_coefficient (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (f : FourierL2) (n : frequencyLattice) :
    unitTorusCoefficient (frequencyCoordinates n) (expandingUnitTorusFunction a k L f) =
      expandingFourierCoefficient a k L f n := by
  classical
  have h := (summable_expandingUnitTorusTerm a k L ha ha1 hk hL f).hasSum.mapL
    (unitTorusCoefficient (frequencyCoordinates n))
  have he (m : frequencyLattice) :
      unitTorusCoefficient (frequencyCoordinates n) (expandingUnitTorusTerm a k L f m) =
        if m = n then expandingFourierCoefficient a k L f n else 0 := by
    simp only [expandingUnitTorusTerm, map_smul, unitTorusCoefficient_mFourier,
      smul_eq_mul]
    by_cases hmn : m = n
    · subst m
      simp
    · have hnm : frequencyCoordinates n ≠ frequencyCoordinates m := by
        intro heq
        exact hmn (frequencyCoordinatesEquiv.injective heq.symm)
      simp [hnm, hmn]
  simp_rw [he] at h
  simpa [expandingUnitTorusFunction] using h.tsum_eq.symm

theorem expandingUnitTorusFunction_projection (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (f : FourierL2) (x : E) :
    expandingUnitTorusFunction a k L f (unitTorusProjection x) =
      expandingTorusFunction a k L f (euclideanToTorus ((2 * Real.pi) • x)) := by
  have hs := (summable_expandingUnitTorusTerm a k L ha ha1 hk hL f).hasSum.mapL
    (ContinuousMap.evalCLM (R := ℂ) (unitTorusProjection x))
  have he (n : frequencyLattice) :
      UnitAddTorus.mFourier (frequencyCoordinates n) (unitTorusProjection x) =
        torusCharacter n (euclideanToTorus ((2 * Real.pi) • x)) := by
    change integerFourierCharacter n x = _
    rw [integerFourierCharacter_exp, torusCharacter_euclidean]
    simp only [spatialFourierCharacter, real_inner_smul_left]
  rw [expandingTorusFunction_apply a k L ha ha1 hk hL]
  exact hs.tsum_eq.symm.trans (tsum_congr fun n => by
    change expandingFourierCoefficient a k L f n *
      UnitAddTorus.mFourier (frequencyCoordinates n) (unitTorusProjection x) = _
    rw [he])

theorem expandingFourierCoefficient_eq_of_torus_eq (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (f g : FourierL2)
    (hfg : ∀ x : E, expandingTorusFunction a k L f (euclideanToTorus x) =
      expandingTorusFunction a k L g (euclideanToTorus x)) (n : frequencyLattice) :
    expandingFourierCoefficient a k L f n = expandingFourierCoefficient a k L g n := by
  have he : expandingUnitTorusFunction a k L f = expandingUnitTorusFunction a k L g := by
    ext y
    obtain ⟨x, rfl⟩ := unitTorusProjection_isOpenQuotientMap.surjective y
    rw [expandingUnitTorusFunction_projection a k L ha ha1 hk hL,
      expandingUnitTorusFunction_projection a k L ha ha1 hk hL]
    exact hfg _
  rw [← expandingUnitTorusFunction_coefficient a k L ha ha1 hk hL f n,
    ← expandingUnitTorusFunction_coefficient a k L ha ha1 hk hL g n, he]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusFourierIsometry
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The physical L² realization of the frequency lattice

Reindexing the existing torus Fourier Hilbert basis gives an exact isometry
from the Euclidean lattice model into physical torus L².
-/

open MeasureTheory Set

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)

attribute [local instance] OAI.DefocusingNLS.torusFourierIsometryMeasureSpace
attribute [local instance] OAI.DefocusingNLS.torusFourierIsometryProbability
theorem torusFourierIsometry_coefficient (f : FourierL2) (n : frequencyLattice) :
    UnitAddTorus.mFourierCoeff (torusFourierIsometry f) (frequencyCoordinates n) = f n := by
  rw [← UnitAddTorus.mFourierBasis_repr, HilbertBasis.repr_apply_apply,
    UnitAddTorus.coe_mFourierBasis, ← torusLatticeBasis_apply,
    ← HilbertBasis.repr_apply_apply]
  exact congrArg (fun u : FourierL2 => u n) (torusLatticeBasis.repr.apply_symm_apply f)

theorem torusFourierIsometry_eq_continuous (f : FourierL2) (g : C(T, ℂ))
    (hfg : ∀ n : frequencyLattice, unitTorusCoefficient (frequencyCoordinates n) g = f n) :
    torusFourierIsometry f = g.toLp 2 volume ℂ := by
  apply torusLatticeBasis.repr.injective
  ext n
  simp only [HilbertBasis.repr_apply_apply, torusLatticeBasis_apply]
  change inner ℂ (UnitAddTorus.mFourierLp 2 (frequencyCoordinates n))
      (torusFourierIsometry f) = unitTorusCoefficient (frequencyCoordinates n) g
  rw [hfg, ← torusLatticeBasis_apply, ← HilbertBasis.repr_apply_apply]
  exact congrArg (fun u : FourierL2 => u n) (torusLatticeBasis.repr.apply_symm_apply f)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusL2Product
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Multiplication of torus L² functions by continuous coefficients -/

open MeasureTheory

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)
local notation "H" => Lp ℂ 2 (volume : Measure T)

attribute [local instance] OAI.DefocusingNLS.torusL2ProductMeasureSpace
attribute [local instance] OAI.DefocusingNLS.torusL2ProductProbability
theorem torusL2Product_continuous (V f : C(T, ℂ)) :
    torusL2Product V (f.toLp 2 volume ℂ) = (V * f).toLp 2 volume ℂ := by
  apply Lp.ext
  have hf : (f.toLp 2 volume ℂ : H) =ᵐ[volume] f :=
    ContinuousMap.coeFn_toLp volume f
  have hout : ((V * f).toLp 2 volume ℂ : H) =ᵐ[volume] (V * f) :=
    ContinuousMap.coeFn_toLp volume (V * f)
  filter_upwards [torusL2ProductValue_ae V (f.toLp 2 volume ℂ),
    hf, hout] with x hp hfx houtx
  change torusL2ProductValue V (f.toLp 2 volume ℂ) x = _
  rw [hp, hfx, houtx]
  rfl

theorem torusL2Product_mFourier (m n : Fin 12 → ℤ) :
    torusL2Product (UnitAddTorus.mFourier m) (UnitAddTorus.mFourierLp 2 n) =
      UnitAddTorus.mFourierLp 2 (m + n) := by
  rw [torusL2Product_continuous]
  congr 1
  ext x
  exact (UnitAddTorus.mFourier_add (m := m) (n := n)).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusPhysicalL2
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical-volume normalization of the continuous torus L² realization -/

open MeasureTheory

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)

attribute [local instance] OAI.DefocusingNLS.torusPhysicalL2Measure
attribute [local instance] OAI.DefocusingNLS.torusPhysicalL2Probability
theorem continuousTorusL2_norm_sq (f : C(T, ℂ)) :
    ‖f.toLp 2 volume ℂ‖ ^ 2 = ∫ x : T, ‖f x‖ ^ 2 := by
  have he := real_inner_self_eq_norm_sq (f.toLp 2 volume ℂ)
  rw [L2.inner_def] at he
  rw [← he]
  apply integral_congr_ae
  have hf : (f.toLp 2 volume ℂ : Lp ℂ 2 (volume : Measure T)) =ᵐ[volume] f :=
    ContinuousMap.coeFn_toLp volume f
  filter_upwards [hf] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

theorem torusPhysicalL2Value_norm_sq (L : ℝ) (f : C(T, ℂ)) :
    ‖torusPhysicalL2Value L f‖ ^ 2 =
      (2 * Real.pi * L) ^ 12 * (∫ x : T, ‖f x‖ ^ 2) := by
  rw [torusPhysicalL2Value, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    continuousTorusL2_norm_sq, ← pow_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalFourier
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The unweighted physical Fourier vector and volume-normalized mass -/

open MeasureTheory
open scoped ENNReal

namespace DefocusingNLS

attribute [local instance] OAI.DefocusingNLS.expandingPhysicalFourierMeasure
attribute [local instance] OAI.DefocusingNLS.expandingPhysicalFourierProbability
theorem expandingPhysicalFourier_isometry (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) :
    torusFourierIsometry (expandingPhysicalFourier a k L ha ha1 hk hL f) =
      (expandingUnitTorusFunction a k L f).toLp 2 volume ℂ := by
  apply torusFourierIsometry_eq_continuous
  intro n
  exact expandingUnitTorusFunction_coefficient a k L ha ha1 hk hL f n

theorem expandingPhysicalMassVector_isometry (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) :
    torusFourierIsometry (expandingPhysicalMassVector a k L ha ha1 hk hL f) =
      torusPhysicalL2Value L (expandingUnitTorusFunction a k L f) := by
  have hs := (torusFourierIsometry.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).map_smul
    ((2 * Real.pi * L) ^ 6) (expandingPhysicalFourier a k L ha ha1 hk hL f)
  change torusFourierIsometry ((2 * Real.pi * L) ^ 6 •
    expandingPhysicalFourier a k L ha ha1 hk hL f) =
    (2 * Real.pi * L) ^ 6 • torusFourierIsometry (expandingPhysicalFourier a k L ha ha1 hk hL f) at hs
  rw [expandingPhysicalMassVector, hs, expandingPhysicalFourier_isometry]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingOrderedPhysicalSymbol
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Ordered torus energy in the physical frequency convention -/

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousOrderedSymbol_smul (N : ℕ) (j : Fin N → Fin 12) (c : ℝ) (ξ : E) :
    homogeneousOrderedSymbol N j (c • ξ) = (c : ℂ) ^ N * homogeneousOrderedSymbol N j ξ := by
  unfold homogeneousOrderedSymbol
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  simp_rw [mul_assoc]
  rw [Finset.prod_mul_distrib]
  simp

theorem expandingOrderedPhysical_scale (L : ℝ) (hL : 0 < L) (N : ℕ) :
    (2 * Real.pi * L) ^ 6 * (L⁻¹) ^ N = (2 * Real.pi) ^ 6 * L ^ (6 - (N : ℝ)) := by
  have hp : L ^ (6 - (N : ℝ)) = L ^ (6 : ℕ) * (L⁻¹) ^ N := by
    rw [Real.rpow_sub hL]
    simp only [Real.rpow_natCast, div_eq_mul_inv, inv_pow]
    rw [Real.rpow_ofNat]
  rw [hp, mul_pow]
  ring

theorem expandingOrderedFourierEnergy_physical (a L : ℝ) (N : ℕ) (hL : 1 ≤ L)
    (j : Fin N → Fin 12) (f : FourierL2) (n : frequencyLattice) :
    expandingOrderedFourierEnergy a L N hL j f n =
      ((2 * Real.pi * L) ^ 6 : ℂ) * homogeneousOrderedSymbol N j (L⁻¹ • (n : E)) *
        expandingFourierCoefficient a N L f n := by
  rw [expandingOrderedFourierEnergy_apply, homogeneousOrderedSymbol_smul]
  have hp := congrArg Complex.ofReal (expandingOrderedPhysical_scale L (by linarith) N)
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv] at hp
  unfold expandingOrderedMultiplier expandingFourierCoefficient
  push_cast at hp ⊢
  linear_combination -(homogeneousOrderedSymbol N j n *
    (expandingSobolevWeight a N L n : ℂ)⁻¹ * f n) * hp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_LowWeightInterpolation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform interpolation of the lower Bessel weight against mass -/

namespace DefocusingNLS

theorem lowBesselWeight_interpolation (a k ε : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x r : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ r →
      (x + r ^ 2) ^ (6 - a) ≤ ε * r ^ (2 * k) + C := by
  let D : ℝ := 2 ^ (6 - a)
  have hD : 0 < D := Real.rpow_pos_of_pos (by norm_num) _
  let R := max 1 (D / ε)
  have hR : 1 ≤ R := le_max_left _ _
  have hRp : 0 < R := by linarith
  refine ⟨(1 + R ^ 2) ^ (6 - a), by positivity, ?_⟩
  intro x r hx hx1 hr
  by_cases hsmall : r ≤ R
  · have hr2 : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr hsmall 2
    exact (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)).trans
      (le_add_of_nonneg_left (mul_nonneg hε.le (Real.rpow_nonneg hr _)))
  · have hlarge : R ≤ r := (lt_of_not_ge hsmall).le
    have hr1 : 1 ≤ r := hR.trans hlarge
    have hrp : 0 < r := by linarith
    have hi : D * r⁻¹ ≤ ε := by
      have hd : D / ε ≤ r := (le_max_right _ _).trans hlarge
      have he : D ≤ ε * r := by simpa only [mul_comm] using (div_le_iff₀ hε).mp hd
      exact (div_le_iff₀ hrp).mpr (by simpa only [div_eq_mul_inv, mul_comm] using he)
    have hr2 : 1 ≤ r ^ 2 := by nlinarith
    calc
      (x + r ^ 2) ^ (6 - a) ≤ (2 * r ^ 2) ^ (6 - a) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      _ = D * r ^ (2 * (6 - a)) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg r),
          ← Real.rpow_natCast, ← Real.rpow_mul hr]
        norm_num [D]
      _ = D * (r ^ (2 * k) * r ^ (2 * (6 - a) - 2 * k)) := by
        rw [← Real.rpow_add hrp]
        congr 2
        ring
      _ ≤ D * (r ^ (2 * k) * r ^ (-1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)) (Real.rpow_nonneg hr _)) hD.le
      _ = r ^ (2 * k) * (D * r⁻¹) := by rw [Real.rpow_neg_one]; ring
      _ ≤ r ^ (2 * k) * ε := mul_le_mul_of_nonneg_left hi (Real.rpow_nonneg hr _)
      _ ≤ ε * r ^ (2 * k) + (1 + R ^ 2) ^ (6 - a) := by
        nlinarith [Real.rpow_nonneg (show 0 ≤ 1 + R ^ 2 by positivity) (6 - a)]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingOrderedSymbol
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Scale-uniform frequency gain for the ordered torus commutator -/

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingOrderedFactor_nonneg (a L : ℝ) (N : ℕ) (hL : 1 ≤ L)
    (n : frequencyLattice) : 0 ≤ expandingOrderedFactor a L N n := by
  unfold expandingOrderedFactor
  exact div_nonneg (mul_nonneg (by positivity) (by positivity))
    (expandingSobolevWeight_pos a N L hL n).le

theorem expandingOrderedFactor_radial_le (a L : ℝ) (N : ℕ) (hL : 1 ≤ L)
    (n : frequencyLattice) : expandingOrderedFactor a L N n * ‖n‖ ^ N ≤ 1 := by
  have he := expandingOrderedMultiplier_sq_sum a L N hL n
  have hs : (∑ j : Fin N → Fin 12, ‖expandingOrderedMultiplier a L N j n‖ ^ 2) =
      (expandingOrderedFactor a L N n * ‖n‖ ^ N) ^ 2 := by
    simp only [expandingOrderedMultiplier, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    rw [← Finset.mul_sum, homogeneousOrderedSymbol_sq_sum, Submodule.norm_coe]
    dsimp only [expandingOrderedFactor]
    ring
  rw [hs] at he
  have hl := (expandingLowFraction_bounds a N L hL n).1
  nlinarith

theorem expandingOrderedDifference_high (a L R : ℝ) (N : ℕ)
    (hL : 1 ≤ L) (hR : 1 ≤ R) (j : Fin (N + 1) → Fin 12)
    (m n : frequencyLattice) (hn : R * L ≤ ‖n‖) :
    ‖expandingOrderedDifference a L (N + 1) j m n‖ ≤
      ((N + 1 : ℕ) / R) * (‖m‖ / L) * (2 + ‖m‖ / L) ^ N := by
  have hLp : 0 < L := by linarith
  have hRp : 0 < R := by linarith
  have hnL : L ≤ ‖n‖ := (le_mul_of_one_le_left hLp.le hR).trans hn
  have hnn : 0 < ‖n‖ := hLp.trans_le hnL
  have hsum : ‖(n + m : frequencyLattice)‖ + ‖n‖ ≤
      (2 + ‖m‖ / L) * ‖n‖ := by
    have h := mul_le_mul_of_nonneg_left hnL (div_nonneg (norm_nonneg m) hLp.le)
    have he : (‖m‖ / L) * L = ‖m‖ := div_mul_cancel₀ _ hLp.ne'
    rw [he] at h
    nlinarith [norm_add_le n m]
  have hd := homogeneousOrderedSymbol_sub_le N j (n + m : frequencyLattice) n
  have hdif : ((n + m : frequencyLattice) : E) - (n : E) = (m : E) := by
    change (n : E) + (m : E) - (n : E) = (m : E)
    abel
  rw [hdif, Submodule.norm_coe, Submodule.norm_coe, Submodule.norm_coe] at hd
  have hp : (‖n + m‖ + ‖n‖) ^ N ≤ (2 + ‖m‖ / L) ^ N * ‖n‖ ^ N := by
    simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hsum N
  have hfac := expandingOrderedFactor_radial_le a L (N + 1) hL n
  have hgain : expandingOrderedFactor a L (N + 1) n * ‖n‖ ^ N ≤ (R * L)⁻¹ := by
    rw [← one_div (R * L)]
    apply (le_div_iff₀ (mul_pos hRp hLp)).mpr
    calc
      _ ≤ expandingOrderedFactor a L (N + 1) n * ‖n‖ ^ N * ‖n‖ :=
        mul_le_mul_of_nonneg_left hn (mul_nonneg (expandingOrderedFactor_nonneg _ _ _ hL _) (by positivity))
      _ = expandingOrderedFactor a L (N + 1) n * ‖n‖ ^ (N + 1) := by rw [pow_succ]; ring
      _ ≤ 1 := hfac
  rw [expandingOrderedDifference, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (expandingOrderedFactor_nonneg _ _ _ hL _)]
  calc
    _ ≤ expandingOrderedFactor a L (N + 1) n *
        ((N + 1 : ℕ) * ‖m‖ * ((2 + ‖m‖ / L) ^ N * ‖n‖ ^ N)) :=
      mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hp (by positivity)))
        (expandingOrderedFactor_nonneg _ _ _ hL _)
    _ = ((N + 1 : ℕ) * ‖m‖ * (2 + ‖m‖ / L) ^ N) *
        (expandingOrderedFactor a L (N + 1) n * ‖n‖ ^ N) := by ring
    _ ≤ ((N + 1 : ℕ) * ‖m‖ * (2 + ‖m‖ / L) ^ N) * (R * L)⁻¹ :=
      mul_le_mul_of_nonneg_left hgain (by positivity)
    _ = _ := by rw [mul_inv_rev]; simp only [div_eq_mul_inv] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusFourierTranslation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusL2Coefficient_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Fourier translation is multiplication by the physical character -/

open MeasureTheory
open scoped ENNReal

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)

attribute [local instance] OAI.DefocusingNLS.torusFourierTranslationMeasureSpace
local instance torusFourierTranslationProbability_rb0d109_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem torusFourierIsometry_single (n : frequencyLattice) :
    torusFourierIsometry (lp.single 2 n (1 : ℂ)) =
      UnitAddTorus.mFourierLp 2 (frequencyCoordinates n) := by
  exact (torusLatticeBasis.repr_symm_single n).trans (torusLatticeBasis_apply n)

theorem fourierTranslation_single (m n : frequencyLattice) :
    fourierTranslation m (lp.single 2 n (1 : ℂ)) = lp.single 2 (n + m) (1 : ℂ) := by
  classical
  ext l
  simp only [fourierTranslation_apply, lp.single_apply, Pi.single_apply]
  congr 1
  exact propext sub_eq_iff_eq_add

theorem torusFourierIsometry_translation (m : frequencyLattice) (f : FourierL2) :
    torusFourierIsometry (fourierTranslation m f) =
      torusL2Product (UnitAddTorus.mFourier (frequencyCoordinates m)) (torusFourierIsometry f) := by
  let I := torusFourierIsometry.toContinuousLinearEquiv.toContinuousLinearMap
  let A := I.comp (fourierTranslation m).toContinuousLinearMap
  let B := (torusL2Product (UnitAddTorus.mFourier (frequencyCoordinates m))).comp I
  have hsingle (n : frequencyLattice) : A (lp.single 2 n (1 : ℂ)) = B (lp.single 2 n (1 : ℂ)) := by
    change torusFourierIsometry (fourierTranslation m (lp.single 2 n (1 : ℂ))) =
      torusL2Product _ (torusFourierIsometry (lp.single 2 n (1 : ℂ)))
    rw [fourierTranslation_single, torusFourierIsometry_single,
      torusFourierIsometry_single, torusL2Product_mFourier]
    congr 2
    change frequencyCoordinatesEquiv (n + m) = frequencyCoordinatesEquiv m + frequencyCoordinatesEquiv n
    rw [map_add, add_comm]
  have heq : A = B := by
    apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    intro n
    apply ContinuousLinearMap.ext
    intro c
    change A (lp.single 2 n c) = B (lp.single 2 n c)
    have hc : lp.single (E := fun _ : frequencyLattice => ℂ) 2 n c =
        c • lp.single (E := fun _ : frequencyLattice => ℂ) 2 n (1 : ℂ) := by
      simpa only [smul_eq_mul, mul_one] using lp.single_smul (E := fun _ : frequencyLattice => ℂ) 2 n c (1 : ℂ)
    rw [hc, map_smul, map_smul, hsingle]
  exact congrArg (fun U : FourierL2 →L[ℂ] Lp ℂ 2 (volume : Measure T) => U f) heq

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusFourierProduct
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Absolutely convergent Fourier multiplication in physical L² -/

open MeasureTheory

namespace DefocusingNLS

noncomputable local instance torusFourierProductMeasureSpace_rb0d109_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance torusFourierProductProbability_rb0d109_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem torusFourierIsometry_convolution (a : frequencyLattice → ℂ)
    (ha : Summable (fun n => ‖a n‖)) (f : FourierL2) :
    torusFourierIsometry (fourierConvolution a f) =
      torusL2Product (∑' n, a n • UnitAddTorus.mFourier (frequencyCoordinates n))
        (torusFourierIsometry f) := by
  have hs : Summable (fun n => a n • UnitAddTorus.mFourier (frequencyCoordinates n)) := by
    apply Summable.of_norm
    simpa only [norm_smul, UnitAddTorus.mFourier_norm, mul_one] using ha
  have hleft := (summable_fourierConvolution_terms a ha f).hasSum.mapL
    torusFourierIsometry.toContinuousLinearEquiv.toContinuousLinearMap
  have hright := hs.hasSum.mapL (torusL2Coefficient (torusFourierIsometry f))
  have he : (fun n => torusFourierIsometry (a n • fourierTranslation n f)) =
      (fun n => torusL2Coefficient (torusFourierIsometry f)
        (a n • UnitAddTorus.mFourier (frequencyCoordinates n))) := by
    funext n
    rw [map_smul, map_smul, torusL2Coefficient_apply, torusFourierIsometry_translation]
  apply hleft.unique
  change HasSum (fun n => torusFourierIsometry (a n • fourierTranslation n f)) _
  rw [he]
  exact hright

theorem torusFourierIsometry_expanding_convolution (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (q f : FourierL2) :
    torusFourierIsometry (fourierConvolution (expandingFourierCoefficient a k L q) f) =
      torusL2Product (expandingUnitTorusFunction a k L q) (torusFourierIsometry f) := by
  exact torusFourierIsometry_convolution _
    (summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL q) f

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPrincipalPotential
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The physical principal potential on L²

The actual odd-power derivative acts pointwise on every ordered spatial
derivative. Its L² bound is independent of the derivative order; only the
lower commutator terms require separate compact-error estimates.
-/

open MeasureTheory

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousPrincipalPotential_energy_le (m : ℕ) (Q : E → ℂ) (hQ : Continuous Q)
    (M : ℝ) (hM : 0 ≤ M) (hQB : ∀ x, ‖Q x‖ ^ (2 * m) ≤ M)
    (f : Lp ℂ 2 (volume : Measure E)) :
    inner ℝ f (homogeneousPrincipalPotential m Q hQ M hM hQB f) ≤
      ((2 * (m : ℝ) + 1) * M) * ‖f‖ ^ 2 := by
  calc
    _ ≤ ‖f‖ * ‖homogeneousPrincipalPotential m Q hQ M hM hQB f‖ := real_inner_le_norm _ _
    _ ≤ ‖f‖ * (((2 * (m : ℝ) + 1) * M) * ‖f‖) :=
      mul_le_mul_of_nonneg_left (homogeneousPrincipalAction_norm_le m Q hQ M hM hQB f)
        (norm_nonneg f)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusPrincipalPotential
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The order-independent principal energy estimate on torus L²

The actual odd-power derivative is applied to each physical derivative
component.  Its bound uses the profile supremum, independently of the
number of derivatives; commutators are treated separately.
-/

open MeasureTheory

namespace DefocusingNLS

local notation "E" => UnitAddTorus (Fin 12)

attribute [local instance] OAI.DefocusingNLS.torusPrincipalPotentialMeasureSpace
local instance torusPrincipalPotentialProbability_rb0d109_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem torusPrincipalPotential_energy_le (m : ℕ) (Q : E → ℂ) (hQ : Continuous Q)
    (M : ℝ) (hM : 0 ≤ M) (hQB : ∀ x, ‖Q x‖ ^ (2 * m) ≤ M)
    (f : Lp ℂ 2 (volume : Measure E)) :
    inner ℝ f (torusPrincipalPotential m Q hQ M hM hQB f) ≤
      ((2 * (m : ℝ) + 1) * M) * ‖f‖ ^ 2 := by
  calc
    _ ≤ ‖f‖ * ‖torusPrincipalPotential m Q hQ M hM hQB f‖ := real_inner_le_norm _ _
    _ ≤ ‖f‖ * (((2 * (m : ℝ) + 1) * M) * ‖f‖) :=
      mul_le_mul_of_nonneg_left (torusPrincipalAction_norm_le m Q hQ M hM hQB f)
        (norm_nonneg f)
    _ = _ := by ring

/-- Every ordered derivative receives the same pointwise operator; the
constant is independent of the number of derivatives. -/
theorem torusPrincipalPotential_ordered_energy_le (m N : ℕ)
    (Q : E → ℂ) (hQ : Continuous Q) (M : ℝ) (hM : 0 ≤ M)
    (hQB : ∀ x, ‖Q x‖ ^ (2 * m) ≤ M)
    (f : (Fin N → Fin 12) → Lp ℂ 2 (volume : Measure E)) :
    ∑ j, inner ℝ (f j) (torusPrincipalPotential m Q hQ M hM hQB (f j)) ≤
      ((2 * (m : ℝ) + 1) * M) * ∑ j, ‖f j‖ ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => torusPrincipalPotential_energy_le m Q hQ M hM hQB (f j))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusOrderedEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical ordered components and their principal potential energy

The sum of the squared physical component norms is exactly the high term
of Y_L.  The leading odd-power action has one bound for every derivative
order, using only the profile's pointwise size.
-/

open MeasureTheory

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)

attribute [local instance] OAI.DefocusingNLS.torusOrderedEnergyMeasureSpace
local instance torusOrderedEnergyProbability_rb0d109_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem expandingOrderedPhysicalEnergy_norm (a L : ℝ) (N : ℕ) (hL : 1 ≤ L)
    (j : Fin N → Fin 12) (f : FourierL2) :
    ‖expandingOrderedPhysicalEnergy a L N hL j f‖ =
      ‖expandingOrderedFourierEnergy a L N hL j f‖ :=
  torusFourierIsometry.norm_map _

theorem expandingOrderedPhysicalEnergy_norm_sq (a L : ℝ) (N : ℕ) (hL : 1 ≤ L) (f : FourierL2) :
    (∑ j : Fin N → Fin 12, ‖expandingOrderedPhysicalEnergy a L N hL j f‖ ^ 2) =
      ‖expandingHighEnergy a N L hL f‖ ^ 2 := by
  simp only [expandingOrderedPhysicalEnergy_norm]
  exact expandingOrderedFourierEnergy_norm_sq a L N hL f

theorem expandingOrderedPhysicalEnergy_inner (a L : ℝ) (N : ℕ) (hL : 1 ≤ L) (f g : FourierL2) :
    (∑ j : Fin N → Fin 12, inner ℝ (expandingOrderedPhysicalEnergy a L N hL j f)
      (expandingOrderedPhysicalEnergy a L N hL j g)) =
      inner ℝ (expandingHighEnergy a N L hL f) (expandingHighEnergy a N L hL g) := by
  have h := expandingOrderedPhysicalEnergy_norm_sq a L N hL (f + g)
  simp only [map_add, norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [expandingOrderedPhysicalEnergy_norm_sq a L N hL f,
    expandingOrderedPhysicalEnergy_norm_sq a L N hL g] at h
  linarith

theorem expandingOrderedPrincipal_energy_le (a L : ℝ) (N m : ℕ) (hL : 1 ≤ L)
    (Q : T → ℂ) (hQ : Continuous Q) (M : ℝ) (hM : 0 ≤ M)
    (hQB : ∀ x, ‖Q x‖ ^ (2 * m) ≤ M) (f : FourierL2) :
    (∑ j : Fin N → Fin 12,
      inner ℝ (expandingOrderedPhysicalEnergy a L N hL j f)
        (torusPrincipalPotential m Q hQ M hM hQB (expandingOrderedPhysicalEnergy a L N hL j f))) ≤
      ((2 * (m : ℝ) + 1) * M) * ‖expandingHighEnergy a N L hL f‖ ^ 2 := by
  have h := torusPrincipalPotential_ordered_energy_le m N Q hQ M hM hQB
    (fun j => expandingOrderedPhysicalEnergy a L N hL j f)
  rw [expandingOrderedPhysicalEnergy_norm_sq] at h
  exact h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingProductCommutator
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact Fourier kernel of the physical product commutator -/

namespace DefocusingNLS

theorem expandingOrderedMultiplier_mul_weight (a L : ℝ) (N : ℕ) (hL : 1 ≤ L)
    (j : Fin N → Fin 12) (n : frequencyLattice) :
    expandingOrderedMultiplier a L N j n * (expandingSobolevWeight a N L n : ℂ) =
      (((2 * Real.pi) ^ 6 * L ^ (6 - (N : ℝ)) : ℝ) : ℂ) * homogeneousOrderedSymbol N j n := by
  unfold expandingOrderedMultiplier
  push_cast
  field_simp [(Complex.ofReal_ne_zero.mpr (expandingSobolevWeight_pos a N L hL n).ne')]

theorem expandingProductCommutator_kernel (a L : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hL : 1 ≤ L)
    (j : Fin N → Fin 12) (q f : FourierL2) (n : frequencyLattice) :
    expandingProductCommutator a L N ha ha1 hN hL j q f n =
      ∑' m, expandingFourierCoefficient a N L q m *
        expandingOrderedDifference a L N j m (n - m) * f (n - m) := by
  let C : ℂ := (((2 * Real.pi) ^ 6 * L ^ (6 - (N : ℝ)) : ℝ) : ℂ)
  let A : frequencyLattice → ℂ := fun m => C * homogeneousOrderedSymbol N j n *
    (expandingFourierCoefficient a N L q m * expandingFourierCoefficient a N L f (n - m))
  let B : frequencyLattice → ℂ := fun m => expandingFourierCoefficient a N L q m *
    (expandingOrderedMultiplier a L N j (n - m) * f (n - m))
  have hA : Summable A :=
    (summable_expandingProductTerms a N L ha ha1 hN hL q f n).mul_left _
  have hB : Summable B := by
    have h := (summable_fourierConvolution_terms (expandingFourierCoefficient a N L q)
      (summable_norm_expandingFourierCoefficient a N L ha ha1 hN hL q)
      (expandingOrderedFourierEnergy a L N hL j f)).hasSum.mapL
        (lp.evalCLM ℂ (fun _ : frequencyLattice => ℂ) 2 n)
    have hs := h.summable
    change Summable (fun m => expandingFourierCoefficient a N L q m *
      expandingOrderedFourierEnergy a L N hL j f (n - m)) at hs
    simpa only [expandingOrderedFourierEnergy_apply, B] using hs
  have hterm (m : frequencyLattice) : A m - B m =
      expandingFourierCoefficient a N L q m *
        expandingOrderedDifference a L N j m (n - m) * f (n - m) := by
    have hm : ((n - m : frequencyLattice) : EuclideanSpace ℝ (Fin 12)) + m = n := by
      change (n : EuclideanSpace ℝ (Fin 12)) - m + m = n
      exact sub_add_cancel _ _
    dsimp only [A, B, C, expandingOrderedDifference, expandingOrderedFactor,
      expandingOrderedMultiplier, expandingFourierCoefficient]
    rw [hm]
    push_cast
    ring
  rw [show (fun m => expandingFourierCoefficient a N L q m *
      expandingOrderedDifference a L N j m (n - m) * f (n - m)) =
        (fun m => A m - B m) from funext (fun m => (hterm m).symm), hA.tsum_sub hB]
  change expandingOrderedFourierEnergy a L N hL j
      (expandingProduct a N L ha ha1 hN hL q f) n -
    fourierConvolution (expandingFourierCoefficient a N L q)
      (expandingOrderedFourierEnergy a L N hL j f) n = _
  rw [fourierConvolution_apply _ (summable_norm_expandingFourierCoefficient a N L ha ha1 hN hL q)]
  congr 1
  · change expandingOrderedMultiplier a L N j n *
      ((expandingSobolevWeight a N L n : ℂ) * expandingProductCoefficient a N L q f n) = _
    rw [← mul_assoc, expandingOrderedMultiplier_mul_weight a L N hL]
    exact (tsum_mul_left).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingProductCommutatorBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A uniform high-frequency estimate for the actual product commutator -/

open scoped ENNReal

namespace DefocusingNLS

theorem expandingCommutatorMoment_nonneg (L : ℝ) (hL : 1 ≤ L) (N : ℕ)
    (c : frequencyLattice → ℂ) (m : frequencyLattice) :
    0 ≤ expandingCommutatorMoment L N c m := by
  unfold expandingCommutatorMoment
  positivity

theorem expandingProductCommutator_high_norm_le (a L R : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < ((N + 1 : ℕ) : ℝ))
    (hL : 1 ≤ L) (hR : 1 ≤ R) (j : Fin (N + 1) → Fin 12) (q f : FourierL2)
    (hM : Summable (expandingCommutatorMoment L N (expandingFourierCoefficient a ((N + 1 : ℕ) : ℝ) L q)))
    (hf : ∀ n : frequencyLattice, ‖n‖ < R * L → f n = 0) :
    ‖expandingProductCommutator a L (N + 1) ha ha1 hN hL j q f‖ ≤
      ((N + 1 : ℕ) / R) *
        (∑' m, expandingCommutatorMoment L N (expandingFourierCoefficient a ((N + 1 : ℕ) : ℝ) L q) m) * ‖f‖ := by
  let K := expandingCommutatorMoment L N (expandingFourierCoefficient a ((N + 1 : ℕ) : ℝ) L q)
  let c : ℝ := (N + 1 : ℕ) / R
  let g := fourierConvolution (fun m => (K m : ℂ)) (fourierAbsolute f)
  have hK (m : frequencyLattice) : 0 ≤ K m := expandingCommutatorMoment_nonneg L hL N _ m
  have hc : 0 ≤ c := div_nonneg (by positivity) (by linarith)
  have hKsum : Summable (fun m => ‖(K m : ℂ)‖) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hK _)] using hM
  have hgn (n : frequencyLattice) : ‖g n‖ = ∑' m, K m * ‖f (n - m)‖ := by
    dsimp only [g]
    rw [fourierConvolution_apply _ hKsum]
    simp only [fourierAbsolute_apply, ← Complex.ofReal_mul, ← Complex.ofReal_tsum,
      Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (tsum_nonneg (fun m => mul_nonneg (hK m) (norm_nonneg _)))
  have hpoint (n : frequencyLattice) :
      ‖expandingProductCommutator a L (N + 1) ha ha1 hN hL j q f n‖ ≤ c * ‖g n‖ := by
    let F := fun m => expandingFourierCoefficient a ((N + 1 : ℕ) : ℝ) L q m *
      expandingOrderedDifference a L (N + 1) j m (n - m) * f (n - m)
    have hterm (m : frequencyLattice) : ‖F m‖ ≤ c * (K m * ‖f (n - m)‖) := by
      by_cases h : ‖n - m‖ < R * L
      · simp only [F, hf _ h, mul_zero, norm_zero]
        exact le_rfl
      · have hd := expandingOrderedDifference_high a L R N hL hR j m (n - m) (le_of_not_gt h)
        have hb := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd (norm_nonneg (expandingFourierCoefficient a ((N + 1 : ℕ) : ℝ) L q m)))
          (norm_nonneg (f (n - m)))
        dsimp only [F, K, c, expandingCommutatorMoment]
        rw [norm_mul, norm_mul]
        convert hb using 1 <;> first | rfl | ring
    have hs : Summable (fun m => K m * ‖f (n - m)‖) :=
      Summable.of_nonneg_of_le (fun m => mul_nonneg (hK m) (norm_nonneg _))
        (fun m => mul_le_mul_of_nonneg_left
          (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) f (n - m)) (hK m))
        (hM.mul_right ‖f‖)
    have hF : Summable (fun m => ‖F m‖) :=
      Summable.of_nonneg_of_le (fun m => norm_nonneg _) hterm (hs.mul_left c)
    rw [expandingProductCommutator_kernel]
    change ‖∑' m, F m‖ ≤ c * ‖g n‖
    calc
      _ ≤ ∑' m, ‖F m‖ := norm_tsum_le_tsum_norm hF
      _ ≤ ∑' m, c * (K m * ‖f (n - m)‖) := hF.tsum_le_tsum hterm (hs.mul_left c)
      _ = c * ‖g n‖ := by rw [tsum_mul_left, hgn]
  have hnorm : ‖expandingProductCommutator a L (N + 1) ha ha1 hN hL j q f‖ ≤ ‖(c : ℂ) • g‖ := by
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro n
    simpa only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hc] using hpoint n
  have hg := fourierConvolution_norm_le (fun m => (K m : ℂ)) hKsum (fourierAbsolute f)
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hK _), fourierAbsolute_norm] at hg
  calc
    _ ≤ c * ‖g‖ := by simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc] using hnorm
    _ ≤ c * ((∑' m, K m) * ‖f‖) := mul_le_mul_of_nonneg_left hg hc
    _ = _ := by dsimp only [c, K] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzCommutatorSampling
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform commutator moments of sampled Schwartz coefficients -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem schwartzCommutator_decay (N : ℕ) (K : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E,
      ‖x‖ * (2 + ‖x‖) ^ N * ‖K x‖ ≤ C * ((1 + ‖x‖ ^ 2) ^ (12 : ℕ))⁻¹ := by
  let M : ℝ := 2 ^ (N + 25) *
    (Finset.Iic (N + 25, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) K
  have hM : 0 ≤ M := by dsimp only [M] <;> positivity
  refine ⟨2 ^ N * M, by positivity, ?_⟩
  intro x
  have hbase : (1 + ‖x‖) ^ (N + 25) * ‖K x‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_zero] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
        (m := (N + 25, 0)) (k := N + 25) (n := 0) (by rfl) (by rfl) K x
  have hp : ‖x‖ * (2 + ‖x‖) ^ N ≤ 2 ^ N * (1 + ‖x‖) ^ (N + 1) := by
    calc
      _ ≤ (1 + ‖x‖) * (2 * (1 + ‖x‖)) ^ N := by gcongr <;> linarith [norm_nonneg x]
      _ = _ := by rw [mul_pow, pow_succ]; ring
  have hd : (1 + ‖x‖ ^ 2) ^ 12 ≤ (1 + ‖x‖) ^ 24 := by
    calc
      _ ≤ ((1 + ‖x‖) ^ 2) ^ 12 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg x]) 12
      _ = _ := by rw [← pow_mul]
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < (1 + ‖x‖ ^ 2) ^ (12 : ℕ))).mpr
  calc
    _ ≤ (2 ^ N * (1 + ‖x‖) ^ (N + 1)) * ‖K x‖ * (1 + ‖x‖) ^ 24 := by gcongr
    _ = 2 ^ N * ((1 + ‖x‖) ^ (N + 25) * ‖K x‖) := by
      rw [show N + 25 = (N + 1) + 24 by omega, pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbase (by positivity)

theorem exists_schwartzCommutator_sampling_bound (N : ℕ) (K : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      Summable (expandingCommutatorMoment L N (schwartzLatticeCoefficient L K)) ∧
        (∑' m, expandingCommutatorMoment L N (schwartzLatticeCoefficient L K) m) ≤ C := by
  obtain ⟨D, hD, hd⟩ := schwartzCommutator_decay N K
  refine ⟨((2 * Real.pi) ^ (12 : ℕ))⁻¹ * D * (1 + 2 * Real.pi) ^ (12 : ℕ), by positivity, ?_⟩
  intro L hL
  have hLp : 0 < L := by linarith
  let A : ℝ := ((2 * Real.pi * L) ^ (12 : ℕ))⁻¹ * D
  have hA : 0 ≤ A := by dsimp only [A] <;> positivity
  obtain ⟨hs, hb⟩ := scaledRadialKernel_sum L hL
  have hm (m : frequencyLattice) : expandingCommutatorMoment L N (schwartzLatticeCoefficient L K) m ≤
      A * ((1 + ‖(L⁻¹ : ℝ) • (m : E)‖ ^ 2) ^ (12 : ℕ))⁻¹ := by
    have hn : ‖(L⁻¹ : ℝ) • (m : E)‖ = ‖m‖ / L := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hLp, Submodule.norm_coe, div_eq_inv_mul]
    have he := mul_le_mul_of_nonneg_left (hd ((L⁻¹ : ℝ) • (m : E)))
      (show 0 ≤ ((2 * Real.pi * L) ^ (12 : ℕ))⁻¹ by positivity)
    rw [hn] at he
    dsimp only [expandingCommutatorMoment, schwartzLatticeCoefficient, A]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hn]
    first | (convert he using 1 <;> first | (with_reducible_and_instances rfl) | ring) | exact (le_of_eq (by ring)).trans (he.trans (le_of_eq (by ring)))
  have hsum := Summable.of_nonneg_of_le
    (expandingCommutatorMoment_nonneg L hL N (schwartzLatticeCoefficient L K)) hm (hs.mul_left A)
  refine ⟨hsum, ?_⟩
  calc
    _ ≤ ∑' m : frequencyLattice, A * ((1 + ‖(L⁻¹ : ℝ) • (m : E)‖ ^ 2) ^ (12 : ℕ))⁻¹ :=
      hsum.tsum_le_tsum hm (hs.mul_left A)
    _ = A * ∑' m : frequencyLattice, ((1 + ‖(L⁻¹ : ℝ) • (m : E)‖ ^ 2) ^ (12 : ℕ))⁻¹ := tsum_mul_left
    _ ≤ A * (((1 + 2 * Real.pi) * L) ^ (12 : ℕ)) := mul_le_mul_of_nonneg_left hb hA
    _ = _ := by dsimp only [A]; rw [mul_pow, mul_pow]; field_simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusProductCommutator
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform physical derivative commutators for sampled smooth potentials -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem torusProductCommutator_physical (a L : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hL : 1 ≤ L)
    (j : Fin N → Fin 12) (q f : FourierL2) :
    torusFourierIsometry (expandingProductCommutator a L N ha ha1 hN hL j q f) =
      expandingOrderedPhysicalEnergy a L N hL j (expandingProduct a N L ha ha1 hN hL q f) -
        torusL2Product (expandingUnitTorusFunction a N L q)
          (expandingOrderedPhysicalEnergy a L N hL j f) := by
  change torusFourierIsometry (expandingOrderedFourierEnergy a L N hL j
      (expandingProduct a N L ha ha1 hN hL q f) -
      fourierConvolution (expandingFourierCoefficient a N L q)
        (expandingOrderedFourierEnergy a L N hL j f)) = _
  rw [map_sub, torusFourierIsometry_expanding_convolution a N L ha ha1 hN hL]
  rfl

theorem exists_schwartzProductCommutator_high_bound (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < ((N + 1 : ℕ) : ℝ)) (K : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L R : ℝ) (hL : 1 ≤ L), 1 ≤ R →
      ∀ (j : Fin (N + 1) → Fin 12) (f : FourierL2),
        (∀ n : frequencyLattice, ‖n‖ < R * L → f n = 0) →
      let q := schwartzTorusSample a ((N + 1 : ℕ) : ℝ) L ha1 hN hL K
      ‖expandingOrderedPhysicalEnergy a L (N + 1) hL j
          (expandingProduct a ((N + 1 : ℕ) : ℝ) L ha ha1 hN hL q f) -
        torusL2Product (expandingUnitTorusFunction a ((N + 1 : ℕ) : ℝ) L q)
          (expandingOrderedPhysicalEnergy a L (N + 1) hL j f)‖ ≤ (C / R) * ‖f‖ := by
  obtain ⟨D, hD, hDb⟩ := exists_schwartzCommutator_sampling_bound N K
  refine ⟨(N + 1 : ℕ) * D, by positivity, ?_⟩
  intro L R hL hR j f hf q
  obtain ⟨hs, hb⟩ := hDb L hL
  have hc : expandingFourierCoefficient a ((N + 1 : ℕ) : ℝ) L q = schwartzLatticeCoefficient L K := by
    funext n
    exact schwartzTorusSample_coefficient a ((N + 1 : ℕ) : ℝ) L ha1 hN hL K n
  have h := expandingProductCommutator_high_norm_le a L R N ha ha1 hN hL hR j q f
    (by simpa only [hc] using hs) hf
  rw [hc] at h
  rw [← torusProductCommutator_physical, LinearIsometryEquiv.norm_map]
  calc
    _ ≤ ((N + 1 : ℕ) / R) *
        (∑' m, expandingCommutatorMoment L N (schwartzLatticeCoefficient L K) m) * ‖f‖ := h
    _ ≤ ((N + 1 : ℕ) / R) * D * ‖f‖ := by gcongr
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingProductCommutatorLinear
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Linearity of the physical product commutator in the field -/

namespace DefocusingNLS

theorem expandingProductCommutator_add (a L : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hL : 1 ≤ L)
    (j : Fin N → Fin 12) (q f g : FourierL2) :
    expandingProductCommutator a L N ha ha1 hN hL j q (f + g) =
      expandingProductCommutator a L N ha ha1 hN hL j q f +
        expandingProductCommutator a L N ha ha1 hN hL j q g := by
  apply torusFourierIsometry.injective
  rw [map_add]
  simp only [torusProductCommutator_physical, expandingProduct_add_right, map_add]
  abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingCommutatorCoefficient
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform continuity in the product commutator coefficient -/

open scoped ENNReal

namespace DefocusingNLS

theorem expandingOrderedFourierEnergy_norm_le (a L : ℝ) (N : ℕ) (hL : 1 ≤ L)
    (j : Fin N → Fin 12) (f : FourierL2) :
    ‖expandingOrderedFourierEnergy a L N hL j f‖ ≤ ‖f‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro n
  rw [expandingOrderedFourierEnergy_apply, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (expandingOrderedMultiplier_norm_le a L N hL j n)

theorem expandingProductCommutator_norm_le (a L : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hL : 1 ≤ L)
    (j : Fin N → Fin 12) (q f : FourierL2) :
    ‖expandingProductCommutator a L N ha ha1 hN hL j q f‖ ≤
      ((2 * Real.sqrt (4 ^ (N : ℝ)) + 1) * expandingEmbeddingBound a N) * ‖q‖ * ‖f‖ := by
  have hc := fourierConvolution_norm_le (expandingFourierCoefficient a N L q)
    (summable_norm_expandingFourierCoefficient a N L ha ha1 hN hL q)
    (expandingOrderedFourierEnergy a L N hL j f)
  have hc' : ‖fourierConvolution (expandingFourierCoefficient a N L q)
      (expandingOrderedFourierEnergy a L N hL j f)‖ ≤
        (expandingEmbeddingBound a N * ‖q‖) * ‖f‖ :=
    hc.trans (mul_le_mul (tsum_norm_expandingFourierCoefficient_le a N L ha ha1 hN hL q)
      (expandingOrderedFourierEnergy_norm_le a L N hL j f) (norm_nonneg _)
      (by unfold expandingEmbeddingBound; positivity))
  have hp := (expandingOrderedFourierEnergy_norm_le a L N hL j
    (expandingProduct a N L ha ha1 hN hL q f)).trans
      (expandingProduct_norm_le a N L ha ha1 hN hL q f)
  exact (norm_sub_le _ _).trans ((add_le_add hp hc').trans_eq (by ring))

theorem fourierConvolution_sub_left (v w : frequencyLattice → ℂ)
    (hv : Summable (fun n => ‖v n‖)) (hw : Summable (fun n => ‖w n‖)) (f : FourierL2) :
    fourierConvolution (v - w) f = fourierConvolution v f - fourierConvolution w f := by
  unfold fourierConvolution
  simp only [Pi.sub_apply, sub_smul]
  exact (summable_fourierConvolution_terms v hv f).tsum_sub
    (summable_fourierConvolution_terms w hw f)

theorem expandingProductCommutator_sub_left (a L : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hL : 1 ≤ L)
    (j : Fin N → Fin 12) (q r f : FourierL2) :
    expandingProductCommutator a L N ha ha1 hN hL j (q - r) f =
      expandingProductCommutator a L N ha ha1 hN hL j q f -
        expandingProductCommutator a L N ha ha1 hN hL j r f := by
  have hp : expandingProduct a N L ha ha1 hN hL (q - r) f =
      expandingProduct a N L ha ha1 hN hL q f - expandingProduct a N L ha ha1 hN hL r f := by
    exact congrArg (fun B : FourierL2 →L[ℂ] FourierL2 => B f)
      ((expandingBilinearProduct a N L ha ha1 hN hL).map_sub q r)
  have hv : expandingFourierCoefficient a N L (q - r) =
      expandingFourierCoefficient a N L q - expandingFourierCoefficient a N L r := by
    funext n
    simp only [expandingFourierCoefficient, lp.coeFn_sub, Pi.sub_apply, mul_sub]
  unfold expandingProductCommutator
  rw [hp, map_sub, hv, fourierConvolution_sub_left _ _
    (summable_norm_expandingFourierCoefficient a N L ha ha1 hN hL q)
    (summable_norm_expandingFourierCoefficient a N L ha ha1 hN hL r)]
  abel

theorem expandingProductCommutator_coefficient_difference (a L : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hL : 1 ≤ L)
    (j : Fin N → Fin 12) (q r f : FourierL2) :
    ‖expandingProductCommutator a L N ha ha1 hN hL j q f -
      expandingProductCommutator a L N ha ha1 hN hL j r f‖ ≤
        ((2 * Real.sqrt (4 ^ (N : ℝ)) + 1) * expandingEmbeddingBound a N) * ‖q - r‖ * ‖f‖ := by
  rw [← expandingProductCommutator_sub_left]
  exact expandingProductCommutator_norm_le a L N ha ha1 hN hL j (q - r) f

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousEnergyComponents
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousConjugation_involutive _root_.OAI.DefocusingNLS.homogeneousConjugation_norm _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousFreeOperator_neg_cancel _root_.OAI.DefocusingNLS.homogeneousFreeOperator_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalFunction_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousSchrodingerOperator_norm _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The two exact homogeneous energy components

The low and high Sobolev energies are bounded real-linear observations of
the actual weighted Fourier Hilbert space. Their squared norms add to the
full Y norm, with the manuscript's Plancherel normalization.
-/

open MeasureTheory
open scoped SchwartzMap ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousLowEnergy_ae (a k : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (f : HomogeneousY a k) :
    homogeneousLowEnergy a k ha1 hk f =ᵐ[homogeneousSobolevMeasure (6 - a)] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _

theorem homogeneousLowEnergy_norm_le (a k : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (f : HomogeneousY a k) : ‖homogeneousLowEnergy a k ha1 hk f‖ ≤ ‖f‖ := by
  have h : ‖homogeneousLowEnergy a k ha1 hk‖ ≤ 1 := by
    apply (Lp.norm_LpToLpOfMeasureLeSMul_le (c := (1 : ℝ≥0∞)) (by simp)
      (show homogeneousSobolevMeasure (6 - a) ≤ 1 • homogeneousFourierMeasure a k by
        simpa only [one_smul] using homogeneousLowMeasure_le a k ha1 hk)).trans
    simp
  calc
    _ ≤ ‖homogeneousLowEnergy a k ha1 hk‖ * ‖f‖ :=
      (homogeneousLowEnergy a k ha1 hk).le_opNorm f
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right h (norm_nonneg f)
    _ = ‖f‖ := one_mul _

attribute [local irreducible] homogeneousLowEnergy homogeneousHighEnergy

theorem homogeneousEnergy_norm_sq (a k : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (f : HomogeneousY a k) :
    ‖f‖ ^ 2 = ‖homogeneousLowEnergy a k ha1 hk f‖ ^ 2 +
      ‖homogeneousHighEnergy a k ha1 hk f‖ ^ 2 := by
  let F : E → ℂ := f
  have hl : (fun ξ => ‖homogeneousLowEnergy a k ha1 hk f ξ‖ ^ 2) =ᵐ[
      homogeneousSobolevMeasure (6 - a)] (fun ξ => ‖F ξ‖ ^ 2) := by
    filter_upwards [homogeneousLowEnergy_ae a k ha1 hk f] with ξ hξ
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hξ
  have hh : (fun ξ => ‖homogeneousHighEnergy a k ha1 hk f ξ‖ ^ 2) =ᵐ[
      homogeneousSobolevMeasure k] (fun ξ => ‖F ξ‖ ^ 2) := by
    filter_upwards [homogeneousHighEnergy_ae a k ha1 hk f] with ξ hξ
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hξ
  have hil : Integrable (fun ξ => ‖F ξ‖ ^ 2) (homogeneousSobolevMeasure (6 - a)) :=
    ((Lp.memLp (homogeneousLowEnergy a k ha1 hk f)).integrable_norm_pow
      (p := 2) (by norm_num)).congr hl
  have hih : Integrable (fun ξ => ‖F ξ‖ ^ 2) (homogeneousSobolevMeasure k) :=
    ((Lp.memLp (homogeneousHighEnergy a k ha1 hk f)).integrable_norm_pow
      (p := 2) (by norm_num)).congr hh
  calc
    ‖f‖ ^ 2 = ∫ ξ, ‖F ξ‖ ^ 2 ∂homogeneousFourierMeasure a k :=
      l2_norm_sq_integral _ f
    _ = ∫ ξ, ‖F ξ‖ ^ 2 ∂(homogeneousSobolevMeasure (6 - a) +
        homogeneousSobolevMeasure k) := congrArg (fun μ : Measure E => ∫ ξ, ‖F ξ‖ ^ 2 ∂μ)
          (homogeneousFourierMeasure_eq_components a k ha1 hk)
    _ = (∫ ξ, ‖F ξ‖ ^ 2 ∂homogeneousSobolevMeasure (6 - a)) +
        ∫ ξ, ‖F ξ‖ ^ 2 ∂homogeneousSobolevMeasure k := integral_add_measure hil hih
    _ = _ := by rw [← integral_congr_ae hl, ← integral_congr_ae hh,
      ← l2_norm_sq_integral, ← l2_norm_sq_integral]

theorem homogeneousLowEnergy_Schwartz_norm_sq (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ψ : 𝓢(E, ℂ)) :
    ‖homogeneousLowEnergy a k ha1 hk (homogeneousFrequencyEmbedding a k ha ha1 hk ψ)‖ ^ 2 =
      ((2 * Real.pi) ^ (12 : ℕ))⁻¹ * homogeneousFrequencyEnergy (6 - a) ψ := by
  let := homogeneousFourierMeasure_temperate a k ha ha1 hk
  apply sobolevEnergy_norm_sq_of_ae (6 - a) (by linarith)
  exact (homogeneousLowEnergy_ae a k ha1 hk _).trans
    ((SchwartzMap.coeFn_toLp ψ 2 (homogeneousFourierMeasure a k)).filter_mono
      (Measure.absolutelyContinuous_of_le (homogeneousLowMeasure_le a k ha1 hk)).ae_le)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDuhamelRestart
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact whole-space restart and real linearity of the Duhamel operator -/

open MeasureTheory

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator

/-- Splitting the integral gives restart at every real pair of times. -/
theorem homogeneousDuhamel_restart (a b k s t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (r : ℝ → HomogeneousY a k) (hr : Continuous r) :
    homogeneousDuhamel a b k ha ha1 hk (s + t) r =
      homogeneousFreeOperator a b k t ha ha1 hk (homogeneousDuhamel a b k ha ha1 hk s r) +
        homogeneousDuhamel a b k ha ha1 hk t (fun u => r (s + u)) := by
  let F := fun τ => homogeneousFreeOperator a b k (s + t - τ) ha ha1 hk (r τ)
  have hc : Continuous F := continuous_homogeneousKernel a b k (s + t) ha ha1 hk r hr
  have hfirst : (∫ τ in 0..s, F τ) =
      homogeneousFreeOperator a b k t ha ha1 hk (homogeneousDuhamel a b k ha ha1 hk s r) := by
    rw [homogeneousDuhamel, ← ContinuousLinearMap.intervalIntegral_comp_comm _
      ((continuous_homogeneousKernel a b k s ha ha1 hk r hr).intervalIntegrable 0 s)]
    apply intervalIntegral.integral_congr
    intro τ _
    change homogeneousFreeOperator a b k (s + t - τ) ha ha1 hk (r τ) =
      homogeneousFreeOperator a b k t ha ha1 hk
        (homogeneousFreeOperator a b k (s - τ) ha ha1 hk (r τ))
    rw [← homogeneousFreeOperator_add]
    congr 2
    ring
  have hsecond : (∫ τ in s..s + t, F τ) =
      homogeneousDuhamel a b k ha ha1 hk t (fun u => r (s + u)) := by
    have hshift := intervalIntegral.integral_comp_add_left (a := 0) (b := t) F s
    simp only [add_zero] at hshift
    rw [← hshift, homogeneousDuhamel]
    apply intervalIntegral.integral_congr
    intro τ _
    change homogeneousFreeOperator a b k (s + t - (s + τ)) ha ha1 hk (r (s + τ)) = _
    congr 2
    ring
  rw [homogeneousDuhamel, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 s) (hc.intervalIntegrable s (s + t)), hfirst, hsecond]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLinearizedFlow
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded real-linear propagators for the actual profile potential

The potential is the Fréchet derivative of the actual odd-power map at q.
Its finite-slab trajectory is linear in the data, quantitatively bounded,
and jointly continuous in the elapsed time and the initial vector.
-/

open Set

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator

section

variable (a b k T : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
  (hT : 0 ≤ T) (m : ℕ) (q : HomogeneousY a k)

theorem continuous_homogeneousLinearizedPropagator_apply :
    Continuous (fun p : Icc (0 : ℝ) T × HomogeneousY a k =>
      homogeneousLinearizedPropagator a b k T ha ha1 hk hT m q p.2 p.1) := by
  exact continuous_eval.comp
    (((homogeneousLinearizedPropagator a b k T ha ha1 hk hT m q).continuous.comp
      continuous_snd).prodMk continuous_fst)

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousEvaluationContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Norm-continuity of actual point observation

The Fourier translation isometry makes all evaluation dual norms equal.
Physical continuity gives weak continuity of their Riesz vectors; the
constant norm and the Hilbert norm-square identity give norm-continuity.
-/

open Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem continuous_homogeneousPointEvaluation (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    Continuous (homogeneousPointEvaluation a k ha ha1 hk) := by
  let L : E → StrongDual ℂ (HomogeneousY a k) := homogeneousPointEvaluation a k ha ha1 hk
  let K : E → HomogeneousY a k := fun y => (InnerProductSpace.toDual ℂ _).symm (L y)
  let c := ‖L 0‖
  have hKn (y : E) : ‖K y‖ = c := by
    rw [show ‖K y‖ = ‖L y‖ from (InnerProductSpace.toDual ℂ _).symm.norm_map (L y)]
    exact homogeneousPointEvaluation_norm_const a k ha ha1 hk y
  have hinner (y x : E) : inner ℂ (K y) (K x) = L y (K x) :=
    InnerProductSpace.toDual_symm_apply
  have hK : Continuous K := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have heval : Continuous (fun y : E => (L y (K x)).re) :=
      Complex.continuous_re.comp (homogeneousPhysicalCLM a k ha ha1 hk (K x)).continuous
    have hsq : Continuous (fun y : E => ‖K y - K x‖ ^ 2) := by
      simp_rw [norm_sub_sq (𝕜 := ℂ), hKn, hinner]
      exact (continuous_const.sub (heval.const_mul 2)).add continuous_const
    have hnorm : Continuous (fun y : E => ‖K y - K x‖) := by
      convert Real.continuous_sqrt.comp hsq using 1
      all_goals try with_reducible_and_instances rfl
      funext y
      exact (Real.sqrt_sq (norm_nonneg _)).symm
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_self, norm_zero] using (hnorm.continuousAt (x := x)).tendsto
  have heq : L = fun y => InnerProductSpace.toDual ℂ (HomogeneousY a k) (K y) := by
    funext y
    exact ((InnerProductSpace.toDual ℂ _).apply_symm_apply (L y)).symm
  change Continuous L
  rw [heq]
  exact (InnerProductSpace.toDual ℂ _).continuous.comp hK

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCompactObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact local observation of the faithful homogeneous space

Restricting the actual inverse Fourier function to a compact spatial set is
a compact linear operator. Norm-continuity of the point evaluations provides
the equicontinuity required by Arzelà–Ascoli.
-/

open Set Filter Topology
open scoped ZeroAtInfty BoundedContinuousFunction

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem isCompact_homogeneousLocalObservation_unitBall (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (S : Set E) [CompactSpace S] :
    IsCompact (closure (homogeneousLocalObservation a k ha ha1 hk S ''
      Metric.closedBall 0 1)) := by
  let T := homogeneousLocalObservation a k ha ha1 hk S
  let A : Set (S →ᵇ ℂ) := T '' Metric.closedBall 0 1
  let c := ‖homogeneousPointEvaluation a k ha ha1 hk 0‖
  have hrange : ∀ (f : S →ᵇ ℂ) (x : S), f ∈ A → f x ∈ Metric.closedBall 0 c := by
    intro f x hf
    rcases hf with ⟨v, hv, rfl⟩
    have hvnorm : ‖v‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hv
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖homogeneousPointEvaluation a k ha ha1 hk x v‖ ≤ c
    calc
      _ ≤ ‖homogeneousPointEvaluation a k ha ha1 hk x‖ * ‖v‖ :=
        (homogeneousPointEvaluation a k ha ha1 hk x).le_opNorm v
      _ ≤ ‖homogeneousPointEvaluation a k ha ha1 hk x‖ :=
        mul_le_of_le_one_right (norm_nonneg _) hvnorm
      _ = c := homogeneousPointEvaluation_norm_const a k ha ha1 hk x
  have hequi : Equicontinuous ((↑) : A → S → ℂ) := by
    intro x₀
    apply Metric.equicontinuousAt_iff_right.mpr
    intro ε hε
    have hc := ((continuous_homogeneousPointEvaluation a k ha ha1 hk).comp
      continuous_subtype_val).continuousAt (x := x₀)
    have hevent : ∀ᶠ x : S in 𝓝 x₀,
        dist (homogeneousPointEvaluation a k ha ha1 hk x₀)
          (homogeneousPointEvaluation a k ha ha1 hk x) < ε := by
      simpa only [Metric.mem_ball, dist_comm, Function.comp_def] using
        hc.eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [hevent] with x hx
    intro f
    rcases f.property with ⟨v, hv, hvf⟩
    have hvnorm : ‖v‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hv
    change dist (f.val x₀) (f.val x) < ε
    rw [← hvf, dist_eq_norm]
    change ‖(homogeneousPointEvaluation a k ha ha1 hk x₀ -
      homogeneousPointEvaluation a k ha ha1 hk x) v‖ < ε
    calc
      _ ≤ ‖homogeneousPointEvaluation a k ha ha1 hk x₀ -
          homogeneousPointEvaluation a k ha ha1 hk x‖ * ‖v‖ :=
        (homogeneousPointEvaluation a k ha ha1 hk x₀ -
          homogeneousPointEvaluation a k ha ha1 hk x).le_opNorm v
      _ ≤ ‖homogeneousPointEvaluation a k ha ha1 hk x₀ -
          homogeneousPointEvaluation a k ha ha1 hk x‖ :=
        mul_le_of_le_one_right (norm_nonneg _) hvnorm
      _ < ε := by simpa only [dist_eq_norm] using hx
  exact BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 c)
    (isCompact_closedBall 0 c) A hrange hequi

theorem isCompactOperator_homogeneousLocalObservation (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (S : Set E) [CompactSpace S] :
    IsCompactOperator (homogeneousLocalObservation a k ha ha1 hk S) := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    (homogeneousLocalObservation a k ha ha1 hk S).toLinearMap zero_lt_one).mpr
  exact isCompact_homogeneousLocalObservation_unitBall a k ha ha1 hk S

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLocalL2
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact local L² observation

The measure is ordinary Lebesgue measure on the closed Euclidean ball.
The observation agrees almost everywhere with the actual physical Fourier
realization and is compact by the already proved uniform local observation.
-/

open MeasureTheory Set

namespace DefocusingNLS

theorem homogeneousLocalL2Observation_ae (a k R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) :
    homogeneousLocalL2Observation a k R ha ha1 hk f =ᵐ[homogeneousBallMeasure R]
      (fun x => homogeneousPhysicalCLM a k ha ha1 hk f x) :=
  BoundedContinuousFunction.coeFn_toLp 2 (homogeneousBallMeasure R) ℂ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousWeakObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Weakly null data have vanishing local observation

This is the compact observation step in the time-one semigroup argument.
Weak convergence is stated using bounded real-linear functionals, matching
the real-linear Schrödinger linearization.
-/

open Set Filter Topology MeasureTheory

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem tendsto_homogeneousLocalObservation_of_weakNull (a k M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (S : Set E) [CompactSpace S]
    (u : ℕ → HomogeneousY a k) (hu : ∀ n, ‖u n‖ ≤ M)
    (hweak : ∀ ℓ : HomogeneousY a k →L[ℝ] ℂ,
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => homogeneousLocalObservation a k ha ha1 hk S (u n))
      atTop (𝓝 0) := by
  let T := homogeneousLocalObservation a k ha ha1 hk S
  have hc := (isCompactOperator_homogeneousLocalObservation a k ha ha1 hk S).isCompact_closure_image_closedBall M
  apply hc.tendsto_nhds_of_unique_mapClusterPt
  · exact Filter.Eventually.of_forall (fun n => subset_closure
      ⟨u n, by simpa only [Metric.mem_closedBall, dist_zero_right] using hu n, rfl⟩)
  · intro g _hg hcluster
    apply BoundedContinuousFunction.ext
    intro x
    have heval : MapClusterPt (g x) atTop (fun n => T (u n) x) :=
      hcluster.continuousAt_comp (BoundedContinuousFunction.evalCLM ℂ x).continuous.continuousAt
    have hzero : Tendsto (fun n => T (u n) x) atTop (𝓝 0) :=
      hweak ((homogeneousPointEvaluation a k ha ha1 hk x).restrictScalars ℝ)
    exact eq_of_nhds_neBot (heval.clusterPt.mono hzero)

theorem tendsto_homogeneousLocalL2Observation_of_weakNull (a k R M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (u : ℕ → HomogeneousY a k) (hu : ∀ n, ‖u n‖ ≤ M)
    (hweak : ∀ ℓ : HomogeneousY a k →L[ℝ] ℂ,
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => homogeneousLocalL2Observation a k R ha ha1 hk (u n))
      atTop (𝓝 0) := by
  have ht := tendsto_homogeneousLocalObservation_of_weakNull a k M ha ha1 hk
    (Metric.closedBall 0 R) u hu hweak
  let J : BoundedContinuousFunction (Metric.closedBall (0 : E) R) ℂ →L[ℂ]
      Lp ℂ 2 (homogeneousBallMeasure R) :=
    BoundedContinuousFunction.toLp 2 (homogeneousBallMeasure R) ℂ
  have hc := J.continuous.tendsto 0
  simpa only [Function.comp_def, map_zero, homogeneousLocalL2Observation,
    ContinuousLinearMap.comp_apply, J] using hc.comp ht

/-- At each fixed time the actual linearized evolution preserves weak nullity,
so its local observation converges strongly to zero. -/
theorem tendsto_homogeneousLinearized_localL2_of_weakNull (a b k T R M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (m : ℕ) (q : HomogeneousY a k) (t : Icc (0 : ℝ) T)
    (u : ℕ → HomogeneousY a k) (hu : ∀ n, ‖u n‖ ≤ M)
    (hweak : ∀ ℓ : HomogeneousY a k →L[ℝ] ℂ,
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => homogeneousLocalL2Observation a k R ha ha1 hk
      (homogeneousLinearizedPropagator a b k T ha ha1 hk hT m q (u n) t))
      atTop (𝓝 0) := by
  let V : HomogeneousY a k →L[ℝ] HomogeneousY a k :=
    (ContinuousMap.evalCLM (R := ℝ) t).comp
      (homogeneousLinearizedPropagator a b k T ha ha1 hk hT m q)
  apply tendsto_homogeneousLocalL2Observation_of_weakNull a k R (‖V‖ * M)
    ha ha1 hk (fun n => V (u n))
  · intro n
    exact (V.le_opNorm (u n)).trans (mul_le_mul_of_nonneg_left (hu n) (norm_nonneg V))
  · intro ℓ
    exact hweak (ℓ.comp V)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousWeightedObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical L² observation with an actual square-integrable coefficient

Multiplication by a fixed L² coefficient sends bounded weakly null data in
the faithful homogeneous space to zero in physical L². In particular this
applies to every smooth compactly supported part of a potential coefficient.
-/

open MeasureTheory Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousWeightedObservation_norm_sq (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (V : E → ℂ) (hV : MemLp V 2 volume) (f : HomogeneousY a k) :
    ‖homogeneousWeightedObservation a k ha ha1 hk V hV f‖ ^ 2 =
      ∫ x : E, ‖V x * homogeneousPhysicalCLM a k ha ha1 hk f x‖ ^ 2 := by
  have h := real_inner_self_eq_norm_sq (homogeneousWeightedObservation a k ha ha1 hk V hV f)
  rw [L2.inner_def] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [homogeneousWeightedObservationValue_ae a k ha ha1 hk V hV f] with x hx
  change inner ℝ (homogeneousWeightedObservationValue a k ha ha1 hk V hV f x)
    (homogeneousWeightedObservationValue a k ha ha1 hk V hV f x) = _
  rw [hx, real_inner_self_eq_norm_sq]

theorem tendsto_homogeneousPhysical_weighted_L2_of_weakNull (a k M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (V : E → ℂ) (hV : MemLp V 2 volume)
    (u : ℕ → HomogeneousY a k) (hu : ∀ n, ‖u n‖ ≤ M)
    (hweak : ∀ ℓ : HomogeneousY a k →L[ℝ] ℂ,
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x : E,
      ‖V x * homogeneousPhysicalCLM a k ha ha1 hk (u n) x‖ ^ 2)
      atTop (𝓝 0) := by
  let C := ‖homogeneousPointEvaluation a k ha ha1 hk 0‖ * M
  have hv (n : ℕ) (x : E) :
      ‖homogeneousPhysicalCLM a k ha ha1 hk (u n) x‖ ≤ C :=
    (homogeneousPhysical_point_bound a k ha ha1 hk (u n) x).trans
      (mul_le_mul_of_nonneg_left (hu n) (norm_nonneg _))
  have hbound (n : ℕ) (x : E) :
      ‖‖V x * homogeneousPhysicalCLM a k ha ha1 hk (u n) x‖ ^ 2‖ ≤ ‖V x‖ ^ 2 * C ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hv n x) 2) (sq_nonneg _)
  have hpoint (x : E) : Tendsto
      (fun n => ‖V x * homogeneousPhysicalCLM a k ha ha1 hk (u n) x‖ ^ 2) atTop (𝓝 0) := by
    have hx := hweak ((homogeneousPointEvaluation a k ha ha1 hk x).restrictScalars ℝ)
    change Tendsto (fun n => homogeneousPhysicalCLM a k ha ha1 hk (u n) x) atTop (𝓝 0) at hx
    simpa only [norm_mul, mul_pow, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using
      (hx.norm.pow 2).const_mul (‖V x‖ ^ 2)
  have hi : Integrable (fun x => ‖V x‖ ^ 2 * C ^ 2) :=
    (hV.integrable_norm_pow (p := 2) (by norm_num)).mul_const _
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun x => ‖V x * homogeneousPhysicalCLM a k ha ha1 hk (u n) x‖ ^ 2) volume :=
    (hV.aestronglyMeasurable.mul
      (homogeneousPhysicalCLM a k ha ha1 hk (u n)).continuous.aestronglyMeasurable).norm.pow 2
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (fun x => ‖V x‖ ^ 2 * C ^ 2) hmeas hi
      (fun n => ae_of_all _ (hbound n)) (ae_of_all _ hpoint)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSchwartzObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The compact low-energy part of a Schwartz coefficient

On the dense physical Schwartz domain, multiplication by a fixed Schwartz
coefficient takes bounded weakly null data to zero in the exact low energy.
The proof combines physical L² observation, Plancherel and frequency splitting.
-/

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousYProduct_physicalSchwartz (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (V f : 𝓢(E, ℂ)) :
    homogeneousYProduct a k ha ha1 hk
      (homogeneousSchwartzEmbedding a k ha ha1 hk V)
      (homogeneousSchwartzEmbedding a k ha ha1 hk f) =
    homogeneousSchwartzEmbedding a k ha ha1 hk (SchwartzMap.smulLeftCLM ℂ V f) := by
  apply homogeneousPhysicalCLM_injective a k ha ha1 hk
  apply DFunLike.ext
  intro x
  rw [homogeneousYProduct_physical, homogeneousPhysicalCLM_Schwartz,
    homogeneousPhysicalCLM_Schwartz, homogeneousPhysicalCLM_Schwartz,
    SchwartzMap.smulLeftCLM_apply_apply V.hasTemperateGrowth]
  rfl

private theorem schwartz_frequency_integrable (s : ℝ) (hs : 0 ≤ s) (f : 𝓢(E, ℂ)) :
    Integrable (fun ξ : E => ‖ξ‖ ^ (2 * s) * ‖radianFourierKernel f ξ‖ ^ 2) := by
  have h := homogeneousFourierMagnitude_sq_integrable s hs (radianFourierKernel f)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext ξ
  simp only [homogeneousFourierMagnitude, mul_pow]
  rw [← Real.rpow_natCast (‖ξ‖ ^ s) 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 2
  ring

theorem homogeneousLowEnergy_schwartz_interpolation (a k ε : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hε : 0 < ε) (V : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : 𝓢(E, ℂ),
      ‖homogeneousLowEnergy a k ha1 hk
        (homogeneousYProduct a k ha ha1 hk
          (homogeneousSchwartzEmbedding a k ha ha1 hk V)
          (homogeneousSchwartzEmbedding a k ha ha1 hk f))‖ ^ 2 ≤
      ε * ‖homogeneousYProduct a k ha ha1 hk
          (homogeneousSchwartzEmbedding a k ha ha1 hk V)
          (homogeneousSchwartzEmbedding a k ha ha1 hk f)‖ ^ 2 +
        C * ‖homogeneousWeightedObservation a k ha ha1 hk V (V.memLp 2)
          (homogeneousSchwartzEmbedding a k ha ha1 hk f)‖ ^ 2 := by
  obtain ⟨C, hC, hc⟩ := homogeneousLowEnergy_interpolation a k ε ha ha1 hk hε
  refine ⟨C, hC, fun f => ?_⟩
  let P : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ V f
  let v := homogeneousSchwartzEmbedding a k ha ha1 hk P
  have hp : homogeneousYProduct a k ha ha1 hk
      (homogeneousSchwartzEmbedding a k ha ha1 hk V)
      (homogeneousSchwartzEmbedding a k ha ha1 hk f) = v :=
    homogeneousYProduct_physicalSchwartz a k ha ha1 hk V f
  let c := ((2 * Real.pi) ^ (12 : ℕ))⁻¹
  have hc0 : 0 < c := by dsimp [c] <;> positivity
  have hz : c * homogeneousFrequencyEnergy 0 (radianFourierKernel P) =
      ‖homogeneousWeightedObservation a k ha ha1 hk V (V.memLp 2)
        (homogeneousSchwartzEmbedding a k ha ha1 hk f)‖ ^ 2 := by
    rw [radianFourier_energy_zero, homogeneousWeightedObservation_norm_sq,
      ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    unfold homogeneousFrequencyEnergy
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [mul_zero, Real.rpow_zero, one_mul,
      homogeneousPhysicalCLM_Schwartz, P,
      SchwartzMap.smulLeftCLM_apply_apply V.hasTemperateGrowth, smul_eq_mul]
  have hl : c * homogeneousFrequencyEnergy (6 - a) (radianFourierKernel P) =
      ‖homogeneousLowEnergy a k ha1 hk v‖ ^ 2 :=
    (homogeneousLowEnergy_Schwartz_norm_sq a k ha ha1 hk _).symm
  have hh : c * homogeneousFrequencyEnergy k (radianFourierKernel P) =
      ‖homogeneousHighEnergy a k ha1 hk v‖ ^ 2 :=
    (homogeneousHighEnergy_Schwartz_norm_sq a k ha ha1 hk _).symm
  have hhigh := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg v)).mpr
    (homogeneousHighEnergy_norm_le a k ha1 hk v)
  have hi := mul_le_mul_of_nonneg_left
    (hc (radianFourierKernel P)
      (by simpa only [mul_zero, Real.rpow_zero, one_mul] using schwartz_frequency_integrable 0 le_rfl P)
      (schwartz_frequency_integrable k (by linarith) P)) hc0.le
  rw [mul_add, mul_left_comm c ε, hl, hh, mul_left_comm c C, hz] at hi
  rw [hp]
  nlinarith


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFourierProduct
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact Fourier product formula on the physical Schwartz domain

The previously constructed physical multiplication and frequency convolution
give the radian Fourier product formula, including its normalization.
-/

open MeasureTheory
open scoped SchwartzMap Convolution

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousFrequencyEmbedding_injective (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    Function.Injective (homogeneousFrequencyEmbedding a k ha ha1 hk) := by
  let := homogeneousFourierMeasure_temperate a k ha ha1 hk
  let := homogeneousFourierMeasure_openPos a k ha1 hk
  intro f g h
  exact SchwartzMap.injective_toLp 2 (homogeneousFourierMeasure a k) h

theorem radianFourierKernel_schwartzProduct (V f : 𝓢(E, ℂ)) :
    radianFourierKernel (SchwartzMap.smulLeftCLM ℂ V f) =
      (((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) : ℂ) •
        homogeneousSchwartzConvolution (radianFourierKernel V) (radianFourierKernel f)) := by
  have ha : 0 < (1 / 2 : ℝ) := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hk : (8 : ℝ) < 9 := by norm_num
  apply homogeneousFrequencyEmbedding_injective (1 / 2) 9 ha ha1 hk
  have hp := homogeneousYProduct_physicalSchwartz (1 / 2) 9 ha ha1 hk V f
  change homogeneousYProduct (1 / 2) 9 ha ha1 hk
      (homogeneousFrequencyEmbedding (1 / 2) 9 ha ha1 hk (radianFourierKernel V))
      (homogeneousFrequencyEmbedding (1 / 2) 9 ha ha1 hk (radianFourierKernel f)) =
    homogeneousFrequencyEmbedding (1 / 2) 9 ha ha1 hk
      (radianFourierKernel (SchwartzMap.smulLeftCLM ℂ V f)) at hp
  rw [homogeneousYProduct_on_Schwartz] at hp
  exact hp.symm

theorem radianFourierKernel_schwartzProduct_apply (V f : 𝓢(E, ℂ)) (ξ : E) :
    radianFourierKernel (SchwartzMap.smulLeftCLM ℂ V f) ξ =
      (((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) : ℂ) *
        ∫ η : E, radianFourierKernel V η * radianFourierKernel f (ξ - η)) := by
  rw [radianFourierKernel_schwartzProduct]
  simp only [smul_apply, smul_eq_mul, homogeneousSchwartzConvolution,
    SchwartzMap.convolution_apply, convolution_def, ContinuousLinearMap.mul_apply']

theorem schwartz_mul_sub_integrable (V f : 𝓢(E, ℂ)) (ξ : E) :
    Integrable (fun η : E => V η * f (ξ - η)) := by
  exact (V.memLp 2).integrable_mul
    ((f.memLp 2).comp_measurePreserving (Measure.measurePreserving_sub_left volume ξ))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCommutatorFourier
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual ordered derivative commutator in Fourier variables

The kernel contains the difference of the two ordered symbols. Its derivative
gain is therefore the proved symbol gain, rather than an assumed commutator
estimate.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousOrderedCommutator_fourier (N : ℕ) (j : Fin N → Fin 12)
    (V f : 𝓢(E, ℂ)) (ξ : E) :
    radianFourierKernel (homogeneousOrderedCommutator N j V f) ξ =
      (((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) : ℂ) *
        ∫ η : E, (homogeneousOrderedSymbol N j ξ - homogeneousOrderedSymbol N j (ξ - η)) *
          radianFourierKernel V η * radianFourierKernel f (ξ - η)) := by
  have hi := schwartz_mul_sub_integrable (radianFourierKernel V)
    (radianFourierKernel f) ξ
  have hd := schwartz_mul_sub_integrable (radianFourierKernel V)
    (radianFourierKernel (homogeneousOrderedDerivative N j f)) ξ
  have hd' : Integrable (fun η : E => homogeneousOrderedSymbol N j (ξ - η) *
      (radianFourierKernel V η * radianFourierKernel f (ξ - η))) := by
    convert hd using 1
    all_goals try with_reducible_and_instances rfl
    funext η
    rw [homogeneousOrderedDerivative_fourier]
    change _ = _ * (homogeneousOrderedSymbol N j (ξ - η) * _)
    ring
  have he : (fun η : E =>
      (homogeneousOrderedSymbol N j ξ - homogeneousOrderedSymbol N j (ξ - η)) *
        radianFourierKernel V η * radianFourierKernel f (ξ - η)) =
      (fun η => homogeneousOrderedSymbol N j ξ *
        (radianFourierKernel V η * radianFourierKernel f (ξ - η))) -
      (fun η => homogeneousOrderedSymbol N j (ξ - η) *
        (radianFourierKernel V η * radianFourierKernel f (ξ - η))) := by
    funext η
    simp only [Pi.sub_apply]
    ring
  rw [he]
  change _ = _ * (∫ η : E, homogeneousOrderedSymbol N j ξ *
    (radianFourierKernel V η * radianFourierKernel f (ξ - η)) -
    homogeneousOrderedSymbol N j (ξ - η) *
    (radianFourierKernel V η * radianFourierKernel f (ξ - η)))
  rw [integral_sub (hi.const_mul _) hd', integral_const_mul]
  change radianFourierCLM
    (homogeneousOrderedDerivative N j (SchwartzMap.smulLeftCLM ℂ V f) -
      SchwartzMap.smulLeftCLM ℂ V (homogeneousOrderedDerivative N j f)) ξ = _
  rw [map_sub]
  simp only [sub_apply, radianFourierCLM_apply]
  rw [homogeneousOrderedDerivative_fourier,
    radianFourierKernel_schwartzProduct_apply, radianFourierKernel_schwartzProduct_apply]
  have hdint : (∫ η : E, radianFourierKernel V η *
      radianFourierKernel (homogeneousOrderedDerivative N j f) (ξ - η)) =
      ∫ η : E, homogeneousOrderedSymbol N j (ξ - η) *
        (radianFourierKernel V η * radianFourierKernel f (ξ - η)) := by
    apply integral_congr_ae
    filter_upwards [] with η
    rw [homogeneousOrderedDerivative_fourier]
    change _ * (homogeneousOrderedSymbol N j (ξ - η) * _) = _
    ring
  rw [hdint]
  change homogeneousOrderedSymbol N j ξ * (_ * _) - _ * _ = _
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPhysicalDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded physical ordered derivatives on the faithful Y completion

Each ordered top derivative is a bounded map into physical L², with norm at
most one. On the dense Schwartz domain it is the usual Cartesian derivative.
-/

open MeasureTheory LineDeriv
open scoped SchwartzMap LineDeriv

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousPhysicalDerivative_Schwartz (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ))
    (j : Fin N → Fin 12) (f : 𝓢(E, ℂ)) :
    homogeneousPhysicalDerivative a N ha ha1 hk j
      (homogeneousSchwartzEmbedding a N ha ha1 hk f) = homogeneousOrderedDerivativeL2 N j f := by
  apply LinearMap.extendOfNorm_eq (homogeneousSchwartzEmbedding_dense a N ha ha1 hk)
  refine ⟨1, fun f => ?_⟩
  simpa only [one_mul] using! homogeneousOrderedDerivativeL2_norm_le a N ha ha1 hk j f

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousL2Product
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual multiplication of physical L² data by a Y coefficient

The coefficient is the bounded continuous physical representative. This
bilinear map supplies the principal part of each top-order derivative.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousPhysicalL2Product_Schwartz (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (V f : 𝓢(E, ℂ)) :
    homogeneousPhysicalL2Product a k ha ha1 hk
      (homogeneousSchwartzEmbedding a k ha ha1 hk V) (f.toLp 2 volume) =
        (SchwartzMap.smulLeftCLM ℂ V f).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [homogeneousPhysicalL2ProductValue_ae a k ha ha1 hk
    (homogeneousSchwartzEmbedding a k ha ha1 hk V) (f.toLp 2 volume),
    SchwartzMap.coeFn_toLp f 2 volume,
    SchwartzMap.coeFn_toLp (SchwartzMap.smulLeftCLM ℂ V f) 2 volume] with x hprod hf hout
  change homogeneousPhysicalL2ProductValue a k ha ha1 hk _ _ x = _
  rw [hprod, homogeneousPhysicalCLM_Schwartz, hf, hout,
    SchwartzMap.smulLeftCLM_apply_apply V.hasTemperateGrowth, smul_eq_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousTopCommutator
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual top-order commutator on the faithful homogeneous space

This is the difference between differentiating the physical product and
multiplying the physical derivative. Its coefficient dependence is bounded
in the Y norm, allowing approximation of the actual profile coefficients.
-/

open MeasureTheory LineDeriv
open scoped SchwartzMap LineDeriv

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousTopCommutator_Schwartz (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ)) (j : Fin N → Fin 12)
    (V f : 𝓢(E, ℂ)) :
    homogeneousTopCommutator a N ha ha1 hk j
      (homogeneousSchwartzEmbedding a N ha ha1 hk V)
      (homogeneousSchwartzEmbedding a N ha ha1 hk f) =
      (homogeneousOrderedCommutator N j V f).toLp 2 volume := by
  change homogeneousPhysicalDerivative a N ha ha1 hk j
    (homogeneousYProduct a N ha ha1 hk
      (homogeneousSchwartzEmbedding a N ha ha1 hk V)
      (homogeneousSchwartzEmbedding a N ha ha1 hk f)) -
    homogeneousPhysicalL2Product a N ha ha1 hk
      (homogeneousSchwartzEmbedding a N ha ha1 hk V)
      (homogeneousPhysicalDerivative a N ha ha1 hk j
        (homogeneousSchwartzEmbedding a N ha ha1 hk f)) = _
  rw [homogeneousYProduct_physicalSchwartz, homogeneousPhysicalDerivative_Schwartz,
    homogeneousPhysicalDerivative_Schwartz]
  change (homogeneousOrderedDerivative N j (SchwartzMap.smulLeftCLM ℂ V f)).toLp 2 volume -
    homogeneousPhysicalL2Product a N ha ha1 hk
      (homogeneousSchwartzEmbedding a N ha ha1 hk V)
      ((homogeneousOrderedDerivative N j f).toLp 2 volume) = _
  rw [homogeneousPhysicalL2Product_Schwartz]
  change (SchwartzMap.toLpCLM ℂ ℂ 2 volume) _ - (SchwartzMap.toLpCLM ℂ ℂ 2 volume) _ =
    (SchwartzMap.toLpCLM ℂ ℂ 2 volume) (_ - _)
  rw [map_sub]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDerivativeConjugation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical Cartesian derivatives commute with complex conjugation -/

open MeasureTheory LineDeriv
open scoped SchwartzMap LineDeriv

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousConjugation_Schwartz (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : 𝓢(E, ℂ)) :
    homogeneousConjugation a k ha ha1 hk (homogeneousSchwartzEmbedding a k ha ha1 hk f) =
      homogeneousSchwartzEmbedding a k ha ha1 hk (homogeneousPhysicalSchwartzStar f) := by
  apply homogeneousPhysicalCLM_injective a k ha ha1 hk
  apply DFunLike.ext
  intro x
  rw [homogeneousConjugation_physical, homogeneousPhysicalCLM_Schwartz,
    homogeneousPhysicalCLM_Schwartz]
  rfl

theorem homogeneousOrderedDerivative_star (N : ℕ) (j : Fin N → Fin 12) (f : 𝓢(E, ℂ)) :
    homogeneousOrderedDerivative N j (homogeneousPhysicalSchwartzStar f) =
      homogeneousPhysicalSchwartzStar (homogeneousOrderedDerivative N j f) := by
  apply SchwartzMap.ext
  intro x
  change (∂^{fun i => (EuclideanSpace.basisFun (Fin 12) ℝ) (j i)}
      (homogeneousPhysicalSchwartzStar f)) x =
    star ((∂^{fun i => (EuclideanSpace.basisFun (Fin 12) ℝ) (j i)} f) x)
  rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv,
    SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  have h := Complex.conjCLE.iteratedFDeriv_comp_left (f := (f : E → ℂ)) (x := x) (i := N)
  exact congrArg (fun L => L (fun i => (EuclideanSpace.basisFun (Fin 12) ℝ) (j i))) h

private theorem homogeneousPhysicalSchwartzStar_toLp (f : 𝓢(E, ℂ)) :
    (homogeneousPhysicalSchwartzStar f).toLp 2 volume = star (f.toLp 2 volume) := by
  apply Lp.ext
  filter_upwards [SchwartzMap.coeFn_toLp (homogeneousPhysicalSchwartzStar f) 2 volume,
    SchwartzMap.coeFn_toLp f 2 volume, Lp.coeFn_star (f.toLp 2 volume)] with x hout hf hstar
  rw [hout, hstar, Pi.star_apply, hf, homogeneousPhysicalSchwartzStar_apply]

theorem homogeneousPhysicalDerivative_conjugation (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ)) (j : Fin N → Fin 12)
    (u : HomogeneousY a N) :
    homogeneousPhysicalDerivative a N ha ha1 hk j (homogeneousConjugation a N ha ha1 hk u) =
      star (homogeneousPhysicalDerivative a N ha ha1 hk j u) := by
  have hstar : Continuous (star : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 volume) := by
    let A := (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 (volume : Measure E)
    have he : (star : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 volume) = A := by
      funext f
      apply Lp.ext
      filter_upwards [Lp.coeFn_star f,
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLpL f] with x hs ha
      exact hs.trans ha.symm
    rw [he]
    exact A.continuous
  let D := homogeneousPhysicalDerivative a N ha ha1 hk j
  let C := homogeneousConjugation a N ha ha1 hk
  have h := (homogeneousSchwartzEmbedding_dense a N ha ha1 hk).equalizer
    (D.continuous.comp C.continuous) (hstar.comp D.continuous) (by
      funext f
      change homogeneousPhysicalDerivative a N ha ha1 hk j
        (homogeneousConjugation a N ha ha1 hk (homogeneousSchwartzEmbedding a N ha ha1 hk f)) =
          star (homogeneousPhysicalDerivative a N ha ha1 hk j
            (homogeneousSchwartzEmbedding a N ha ha1 hk f))
      rw [homogeneousConjugation_Schwartz, homogeneousPhysicalDerivative_Schwartz,
        homogeneousPhysicalDerivative_Schwartz]
      change (homogeneousOrderedDerivative N j (homogeneousPhysicalSchwartzStar f)).toLp 2 volume =
        star ((homogeneousOrderedDerivative N j f).toLp 2 volume)
      rw [homogeneousOrderedDerivative_star, homogeneousPhysicalSchwartzStar_toLp])
  exact congrFun h u

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzSeparatedPeriodization
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Disjointness of sufficiently separated compactly supported translates -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem norm_tsum_sq_of_atMostOne {ι : Type*} (v : ι → ℂ)
    (hv : ∀ i j, v i ≠ 0 → v j ≠ 0 → i = j) :
    ‖∑' i, v i‖ ^ 2 = ∑' i, ‖v i‖ ^ 2 := by
  classical
  by_cases h : ∃ i, v i ≠ 0
  · obtain ⟨i, hi⟩ := h
    have hz (j : ι) (hj : j ≠ i) : v j = 0 := by
      by_contra hji
      exact hj (hv j i hji hi)
    rw [tsum_eq_single i hz, tsum_eq_single i (fun j hj => by rw [hz j hj]; simp)]
  · have hz : ∀ i, v i = 0 := by simpa only [not_exists, not_not] using h
    simp only [hz, tsum_zero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]

theorem separatedSchwartz_atMostOne (D R : ℝ) (hD : 0 < D) (hDR : 2 * R < D)
    (K : 𝓢(E, ℂ)) (hK : ∀ x : E, R < ‖x‖ → K x = 0) (x : E)
    (m n : frequencyLattice) (hm : K (x + D • (m : E)) ≠ 0)
    (hn : K (x + D • (n : E)) ≠ 0) : m = n := by
  by_contra hmn
  have hmR : ‖x + D • (m : E)‖ ≤ R := le_of_not_gt (fun h => hm (hK _ h))
  have hnR : ‖x + D • (n : E)‖ ≤ R := le_of_not_gt (fun h => hn (hK _ h))
  have hp : 1 ≤ ‖m - n‖ := one_le_norm_frequencyLattice (sub_ne_zero.mpr hmn)
  have hid : D • ((m - n : frequencyLattice) : E) =
      (x + D • (m : E)) - (x + D • (n : E)) := by
    simp only [Submodule.coe_sub, smul_sub]
    abel
  have hb := norm_sub_le (x + D • (m : E)) (x + D • (n : E))
  rw [← hid, norm_smul, Real.norm_eq_abs, abs_of_pos hD, Submodule.norm_coe] at hb
  nlinarith

theorem separatedSchwartz_norm_tsum_sq (D R : ℝ) (hD : 0 < D) (hDR : 2 * R < D)
    (K : 𝓢(E, ℂ)) (hK : ∀ x : E, R < ‖x‖ → K x = 0) (x : E) :
    ‖∑' n : frequencyLattice, K (x + D • (n : E))‖ ^ 2 =
      ∑' n : frequencyLattice, ‖K (x + D • (n : E))‖ ^ 2 :=
  norm_tsum_sq_of_atMostOne _ (separatedSchwartz_atMostOne D R hD hDR K hK x)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzNormSquare
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Squared moduli as Schwartz functions and separated periodizations -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem separatedSchwartz_periodization_normSquare (L R : ℝ) (hL : 0 < L)
    (hLR : 2 * R < 2 * Real.pi * L) (K : 𝓢(E, ℂ))
    (hK : ∀ x : E, R < ‖x‖ → K x = 0) (x : E) :
    schwartzPeriodization (periodizationRescale L hL (schwartzNormSquare K)) x =
      (‖schwartzPeriodization (periodizationRescale L hL K) x‖ ^ 2 : ℝ) := by
  have he := separatedSchwartz_norm_tsum_sq (2 * Real.pi * L) R (by positivity) hLR K hK
    ((2 * Real.pi * L) • x)
  simp only [schwartzPeriodization_apply, periodizationRescale_apply, schwartzNormSquare_apply,
    smul_add]
  rw [he, Complex.ofReal_tsum]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPeriodizationWeighted
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Integrating periodization against a bounded periodic function -/

open Set MeasureTheory TopologicalSpace
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartzPeriodization_weighted_integral (K : 𝓢(E, ℂ)) (e : C(E, ℂ))
    (C : ℝ) (hC : 0 ≤ C) (he : ∀ x, ‖e x‖ ≤ C)
    (hperiod : ∀ (x : E) (n : frequencyLattice), e (x + n) = e x) :
    (∫ x in frequencyCell, e x * schwartzPeriodization K x) = ∫ x, e x * K x := by
  let S : Compacts E := ⟨closure frequencyCell, frequencyCell_isBounded.isCompact_closure⟩
  have hI (n : frequencyLattice) :
      IntegrableOn (fun x : E => e x * K (x + n)) frequencyCell := by
    have hc : Continuous (fun x : E => e x * K (x + n)) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact S.isCompact).mono_set subset_closure
  have hsum : Summable (fun n : frequencyLattice =>
      ∫ x in frequencyCell, ‖e x * K (x + n)‖) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) _
      (((summable_schwartzLatticeTranslate_restrict K S).mul_left C).mul_right
        (volume.real frequencyCell))
    intro n
    rw [← Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    apply norm_setIntegral_le_of_norm_le_const frequencyCell_volume_lt_top
    intro x hx
    rw [norm_norm, norm_mul]
    have hb := ((schwartzLatticeTranslate K n).restrict S).norm_coe_le_norm ⟨x, subset_closure hx⟩
    change ‖K (x + n)‖ ≤ ‖(schwartzLatticeTranslate K n).restrict S‖ at hb
    exact mul_le_mul (he x) hb (norm_nonneg _) hC
  have hwhole : Integrable (fun x : E => e x * K x) := by
    apply K.integrable.bdd_mul e.continuous.aestronglyMeasurable
    exact ae_of_all _ he
  calc
    _ = ∫ x in frequencyCell, ∑' n : frequencyLattice, e x * K (x + n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [schwartzPeriodization_apply, tsum_mul_left]
    _ = ∑' n : frequencyLattice, ∫ x in frequencyCell, e x * K (x + n) :=
      (integral_tsum_of_summable_integral_norm hI hsum).symm
    _ = ∑' n : frequencyLattice, ∫ x in frequencyCell, e ((n : E) + x) * K ((n : E) + x) := by
      apply tsum_congr
      intro n
      apply integral_congr_ae
      filter_upwards [] with x
      rw [add_comm (n : E) x, hperiod]
    _ = _ := (frequencyCell_isAddFundamentalDomain.integral_eq_tsum'' _ hwhole).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusCompactWeightIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact weighted physical integration for a compactly supported torus coefficient -/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "T" => UnitAddTorus (Fin 12)

attribute [local instance] OAI.DefocusingNLS.torusCompactWeightMeasure
local instance torusCompactWeightProbability_rb0d109_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem separatedSchwartz_torus_weighted_integral (L R : ℝ) (hL : 0 < L)
    (hLR : 2 * R < 2 * Real.pi * L) (K : 𝓢(E, ℂ))
    (hK : ∀ y : E, R < ‖y‖ → K y = 0) (u : C(T, ℂ)) :
    (2 * Real.pi * L) ^ 12 * (∫ x : T,
      ‖schwartzPeriodizedTorus (periodizationRescale L hL K) x * u x‖ ^ 2) =
      ∫ y : E, ‖K y * u (unitTorusProjection ((2 * Real.pi * L)⁻¹ • y))‖ ^ 2 := by
  let D := 2 * Real.pi * L
  have hD : 0 < D := by dsimp only [D] <;> positivity
  let e : C(E, ℂ) :=
    ⟨fun x => (‖u (unitTorusProjection x)‖ ^ 2 : ℝ), by
      exact Complex.continuous_ofReal.comp
        ((u.continuous.comp unitTorusProjection_isOpenQuotientMap.continuous).norm.pow 2)⟩
  have he : ∀ x, ‖e x‖ ≤ ‖u‖ ^ 2 := by
    intro x
    change ‖((‖u (unitTorusProjection x)‖ ^ 2 : ℝ) : ℂ)‖ ≤ ‖u‖ ^ 2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (u.norm_coe_le_norm _) 2
  have hp : ∀ (x : E) (n : frequencyLattice), e (x + n) = e x := by
    intro x n
    change Complex.ofReal (‖u (unitTorusProjection (x + n))‖ ^ 2) =
      Complex.ofReal (‖u (unitTorusProjection x)‖ ^ 2)
    rw [unitTorusProjection_add_lattice]
  have hw := schwartzPeriodization_weighted_integral
    (periodizationRescale L hL (schwartzNormSquare K)) e (‖u‖ ^ 2) (sq_nonneg _) he hp
  have hleft : Complex.ofReal (∫ x : T,
      ‖schwartzPeriodizedTorus (periodizationRescale L hL K) x * u x‖ ^ 2) =
      ∫ x in frequencyCell, e x * schwartzPeriodization (periodizationRescale L hL (schwartzNormSquare K)) x := by
    rw [← integral_complex_ofReal, unitTorus_integral_eq_frequencyCell]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [schwartzPeriodizedTorus_projection, separatedSchwartz_periodization_normSquare L R hL hLR K hK]
    rw [norm_mul, mul_pow, Complex.ofReal_mul]
    dsimp only [e, ContinuousMap.coe_mk]
    ring
  let F : E → ℝ := fun y => ‖K y * u (unitTorusProjection (D⁻¹ • y))‖ ^ 2
  have hfun : (fun x : E => e x * periodizationRescale L hL (schwartzNormSquare K) x) =
      fun x => (F (D • x) : ℂ) := by
    funext x
    change (‖u (unitTorusProjection x)‖ ^ 2 : ℝ) *
      periodizationRescale L hL (schwartzNormSquare K) x = _
    rw [periodizationRescale_apply, schwartzNormSquare_apply]
    dsimp only [F]
    rw [smul_smul, inv_mul_cancel₀ hD.ne', one_smul, norm_mul, mul_pow, Complex.ofReal_mul]
    ring
  rw [hfun, integral_complex_ofReal] at hw
  rw [Measure.integral_comp_smul_of_nonneg volume F D (hR := hD.le)] at hw
  simp only [finrank_euclideanSpace_fin, smul_eq_mul] at hw
  have hr := Complex.ofReal_injective (hleft.trans hw)
  change D ^ 12 * _ = ∫ y : E, F y
  rw [hr]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 12 hD.ne'), one_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzFourierConvolution
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.instIsProbabilityMeasureForallSubtypeEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexFourierGaussianLaw _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Convolution of a periodic Fourier series by a Schwartz function -/

open MeasureTheory
open scoped SchwartzMap RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem spatialFourierCharacter_sub_scale (L : ℝ) (n : frequencyLattice) (y z : E) :
    spatialFourierCharacter n (L⁻¹ • (y - z)) =
      spatialFourierCharacter n (L⁻¹ • y) *
        Complex.exp ((-⟪z, L⁻¹ • (n : E)⟫ : ℝ) * Complex.I) := by
  unfold spatialFourierCharacter
  rw [← Complex.exp_add, smul_sub, inner_sub_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left]
  congr 1
  push_cast
  ring

theorem hasSum_schwartzFourierConvolution (L : ℝ) (K : 𝓢(E, ℂ))
    (v : frequencyLattice → ℂ) (hv : Summable (fun n => ‖v n‖)) (y : E) :
    HasSum (fun n : frequencyLattice => (radianFourierKernel K (L⁻¹ • (n : E)) * v n) *
      spatialFourierCharacter n (L⁻¹ • y))
      (∫ z : E, K z * spatialFourierSeries v (L⁻¹ • (y - z))) := by
  let G : frequencyLattice → E → ℂ := fun n z =>
    K z * (v n * spatialFourierCharacter n (L⁻¹ • (y - z)))
  have hnorm (n : frequencyLattice) (z : E) : ‖G n z‖ = ‖K z‖ * ‖v n‖ := by
    simp only [G, norm_mul, spatialFourierCharacter_norm, mul_one]
  have hG (n : frequencyLattice) : Integrable (G n) := by
    apply (K.integrable.norm.mul_const ‖v n‖).mono'
    · exact (K.continuous.mul (continuous_const.mul
        ((continuous_spatialFourierCharacter n).comp
          ((continuous_const.sub continuous_id).const_smul L⁻¹)))).aestronglyMeasurable
    · exact ae_of_all _ (fun z => (hnorm n z).le)
  have hGI : Summable (fun n => ∫ z : E, ‖G n z‖) := by
    have he (n : frequencyLattice) : (∫ z : E, ‖G n z‖) =
        (∫ z : E, ‖K z‖) * ‖v n‖ := by
      simp_rw [hnorm]
      exact integral_mul_const _ _
    simpa only [he] using hv.mul_left (∫ z : E, ‖K z‖)
  have hs := hasSum_integral_of_summable_integral_norm hG hGI
  have hp (z : E) : (∑' n, G n z) =
      K z * spatialFourierSeries v (L⁻¹ • (y - z)) := by
    simp only [G, spatialFourierSeries, tsum_mul_left]
  have ht (n : frequencyLattice) : (∫ z : E, G n z) =
      (radianFourierKernel K (L⁻¹ • (n : E)) * v n) *
        spatialFourierCharacter n (L⁻¹ • y) := by
    have he (z : E) : G n z = (v n * spatialFourierCharacter n (L⁻¹ • y)) *
        (Complex.exp ((-⟪z, L⁻¹ • (n : E)⟫ : ℝ) * Complex.I) * K z) := by
      dsimp only [G]
      rw [spatialFourierCharacter_sub_scale]
      ring
    simp_rw [he]
    rw [integral_const_mul, ← radianFourierIntegral, ← radianFourierKernel_apply]
    ring
  simpa only [ht, hp] using hs

theorem schwartzFourierConvolution_eq (L : ℝ) (K : 𝓢(E, ℂ))
    (v : frequencyLattice → ℂ) (hv : Summable (fun n => ‖v n‖)) (y : E) :
    spatialFourierSeries (fun n => radianFourierKernel K (L⁻¹ • (n : E)) * v n)
      (L⁻¹ • y) = ∫ z : E, K z * spatialFourierSeries v (L⁻¹ • (y - z)) :=
  (hasSum_schwartzFourierConvolution L K v hv y).tsum_eq

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousWeakSubsequence
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousConjugation_involutive _root_.OAI.DefocusingNLS.homogeneousConjugation_norm _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousFreeOperator_neg_cancel _root_.OAI.DefocusingNLS.homogeneousFreeOperator_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalFunction_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousSchrodingerOperator_norm _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Weak subsequences in the actual homogeneous Hilbert space

Sequential Banach–Alaoglu and the real Riesz representation theorem apply
to the weighted Fourier L² completion. This prepares the quantitative local
observation form of the compact-error estimates.
-/

open Filter Topology Set
open scoped ENNReal

namespace DefocusingNLS

theorem homogeneousY_weak_subsequence (a k M : ℝ)
    (ha1 : a < 1) (hk : 8 < k) (u : ℕ → HomogeneousY a k)
    (hu : ∀ n, ‖u n‖ ≤ M) :
    ∃ v : HomogeneousY a k, ‖v‖ ≤ M ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ℓ : HomogeneousY a k →L[ℝ] ℂ,
        Tendsto (fun n => ℓ (u (φ n))) atTop (𝓝 (ℓ v)) := by
  let := homogeneousFourierMeasure_locallyFinite a k ha1 hk
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : MeasureTheory.IsSeparable (homogeneousFourierMeasure a k) := inferInstance
  let : SecondCountableTopology (HomogeneousY a k) := inferInstance
  let R := InnerProductSpace.toDual ℝ (HomogeneousY a k)
  let w : ℕ → WeakDual ℝ (HomogeneousY a k) := fun n => (R (u n)).toWeakDual
  have hw (n : ℕ) : w n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 M := by
    change R (u n) ∈ Metric.closedBall 0 M
    simpa only [Metric.mem_closedBall, dist_zero_right, R.norm_map] using hu n
  obtain ⟨v', hv', φ, hφ, ht⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ (HomogeneousY a k) 0 M) hw
  let v := R.symm v'.toStrongDual
  have hv : ‖v‖ ≤ M := by
    change ‖R.symm v'.toStrongDual‖ ≤ M
    rw [R.symm.norm_map]
    simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right] using hv'
  refine ⟨v, hv, φ, hφ, fun ℓ => ?_⟩
  have hreal (L : HomogeneousY a k →L[ℝ] ℝ) :
      Tendsto (fun n => L (u (φ n))) atTop (𝓝 (L v)) := by
    let x := R.symm L
    have hn (n : ℕ) : w (φ n) x = L (u (φ n)) := by
      change inner ℝ (u (φ n)) x = L (u (φ n))
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    have hvx : v' x = L v := by
      have he : R v = v'.toStrongDual := R.apply_symm_apply _
      change v'.toStrongDual x = L v
      rw [← he]
      change inner ℝ v x = L v
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    have h := (WeakDual.eval_continuous x).continuousAt.tendsto.comp ht
    simpa only [Function.comp_def, hn, hvx] using h
  have hre := hreal (Complex.reCLM.comp ℓ)
  have him := hreal (Complex.imCLM.comp ℓ)
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul_const Complex.I)
  simpa only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    Function.comp_apply, Complex.re_add_im] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzLocalConvolution
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Smooth spatial filtering preserves local uniform limits

A globally bounded sequence that vanishes locally uniformly also vanishes,
on every fixed ball, after convolution by a Schwartz kernel. The proof
uses the compact-ball Banach space, so the conclusion is uniform in space.
-/

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem continuous_shiftedBallRestriction (R : ℝ) (u : C(E, ℂ)) :
    Continuous (shiftedBallRestriction R u) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact u.continuous.comp ((continuous_subtype_val.comp continuous_snd).sub continuous_fst)

theorem shiftedBallRestriction_norm_le (R M : ℝ) (hM : 0 ≤ M) (u : C(E, ℂ))
    (hu : ∀ y : E, ‖u y‖ ≤ M) (z : E) : ‖shiftedBallRestriction R u z‖ ≤ M := by
  apply (ContinuousMap.norm_le _ hM).mpr
  intro y
  exact hu _

theorem schwartzBallConvolution_integrable (R M : ℝ) (hM : 0 ≤ M)
    (K : 𝓢(E, ℂ)) (u : C(E, ℂ)) (hu : ∀ y : E, ‖u y‖ ≤ M) :
    Integrable (fun z : E => K z • shiftedBallRestriction R u z) := by
  apply (K.integrable.norm.mul_const M).mono'
    ((K.continuous.smul (continuous_shiftedBallRestriction R u)).aestronglyMeasurable)
  filter_upwards [] with z
  change ‖K z • shiftedBallRestriction R u z‖ ≤ ‖K z‖ * M
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (shiftedBallRestriction_norm_le R M hM u hu z) (norm_nonneg _)

theorem schwartzBallConvolution_apply (R M : ℝ) (hM : 0 ≤ M)
    (K : 𝓢(E, ℂ)) (u : C(E, ℂ)) (hu : ∀ y : E, ‖u y‖ ≤ M)
    (y : Metric.closedBall (0 : E) R) :
    schwartzBallConvolution R K u y = ∫ z : E, K z * u (y - z) := by
  have h := (ContinuousMap.evalCLM (R := ℂ) y).integral_comp_comm
    (schwartzBallConvolution_integrable R M hM K u hu)
  exact h.symm

theorem tendsto_schwartzBallConvolution_zero (R M : ℝ) (hM : 0 ≤ M)
    (K : 𝓢(E, ℂ)) (u : ℕ → C(E, ℂ)) (hu : ∀ n y, ‖u n y‖ ≤ M)
    (hlocal : ∀ S ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ S → ‖u n y‖ < ε) :
    Tendsto (fun n => schwartzBallConvolution R K (u n)) atTop (𝓝 0) := by
  have hshift (z : E) : Tendsto (fun n => shiftedBallRestriction R (u n) z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply tendsto_order.2
    constructor
    · intro r hr
      exact Eventually.of_forall (fun n => hr.trans_le (norm_nonneg _))
    · intro ε hε
      filter_upwards [hlocal (R + ‖z‖) (ε / 2) (half_pos hε)] with n hn
      have hb : ‖shiftedBallRestriction R (u n) z‖ ≤ ε / 2 := by
        apply (ContinuousMap.norm_le _ (half_pos hε).le).mpr
        intro y
        apply (hn _ ?_).le
        have hy : ‖(y : E)‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using y.property
        exact (norm_sub_le (y : E) z).trans (add_le_add hy le_rfl)
      exact hb.trans_lt (half_lt_self hε)
  have hpoint (z : E) : Tendsto (fun n => K z • shiftedBallRestriction R (u n) z) atTop (𝓝 0) := by
    have hz : K z • (0 : C(Metric.closedBall (0 : E) R, ℂ)) = 0 := by
      ext y
      change K z * 0 = 0
      exact mul_zero _
    simpa only [hz] using (hshift z).const_smul (K z)
  have hbound (n : ℕ) : ∀ᵐ z : E,
      ‖K z • shiftedBallRestriction R (u n) z‖ ≤ ‖K z‖ * M := by
    filter_upwards [] with z
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (shiftedBallRestriction_norm_le R M hM (u n) (hu n) z) (norm_nonneg _)
  simpa only [schwartzBallConvolution, integral_zero] using
    tendsto_integral_of_dominated_convergence (fun z : E => ‖K z‖ * M)
      (fun n => (schwartzBallConvolution_integrable R M hM K (u n) (hu n)).aestronglyMeasurable)
      (K.integrable.norm.mul_const M) hbound (ae_of_all _ hpoint)

theorem schwartzBallConvolution_sub (R M M₀ : ℝ) (hM : 0 ≤ M) (hM₀ : 0 ≤ M₀)
    (K : 𝓢(E, ℂ)) (u v : C(E, ℂ))
    (hu : ∀ y, ‖u y‖ ≤ M) (hv : ∀ y, ‖v y‖ ≤ M₀) :
    schwartzBallConvolution R K (u - v) =
      schwartzBallConvolution R K u - schwartzBallConvolution R K v := by
  unfold schwartzBallConvolution
  rw [← integral_sub (schwartzBallConvolution_integrable R M hM K u hu)
    (schwartzBallConvolution_integrable R M₀ hM₀ K v hv)]
  apply integral_congr_ae
  filter_upwards [] with z
  ext y
  change K z * (u (y - z) - v (y - z)) = K z * u (y - z) - K z * v (y - z)
  ring

theorem tendsto_schwartzBallConvolution (R M M₀ : ℝ) (hM : 0 ≤ M) (hM₀ : 0 ≤ M₀)
    (K : 𝓢(E, ℂ)) (u : ℕ → C(E, ℂ)) (v : C(E, ℂ))
    (hu : ∀ n y, ‖u n y‖ ≤ M) (hv : ∀ y, ‖v y‖ ≤ M₀)
    (hlocal : ∀ S ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ S → ‖u n y - v y‖ < ε) :
    Tendsto (fun n => schwartzBallConvolution R K (u n)) atTop
      (𝓝 (schwartzBallConvolution R K v)) := by
  have hb (n : ℕ) (y : E) : ‖(u n - v) y‖ ≤ M + M₀ :=
    (norm_sub_le _ _).trans (add_le_add (hu n y) (hv y))
  have hz := tendsto_schwartzBallConvolution_zero R (M + M₀) (add_nonneg hM hM₀)
    K (fun n => u n - v) hb hlocal
  have he (n : ℕ) := schwartzBallConvolution_sub R M M₀ hM hM₀ K (u n) v (hu n) hv
  simp_rw [he] at hz
  simpa only [sub_add_cancel, zero_add] using hz.add_const (schwartzBallConvolution R K v)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingSmoothFilter
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Schwartz convolution is the exact smooth Fourier filter on expanding tori -/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingPhysicalContinuous_apply (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) (y : E) :
    expandingPhysicalContinuous a k L ha ha1 hk hL f y =
      expandingTorusFunction a k L f (euclideanToTorus (L⁻¹ • y)) := by
  rw [expandingTorusFunction_apply a k L ha ha1 hk hL]
  simp only [expandingPhysicalContinuous, ContinuousMap.coe_mk, spatialFourierSeries,
    torusCharacter_euclidean]

theorem expandingPhysicalContinuous_norm_le (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) (y : E) :
    ‖expandingPhysicalContinuous a k L ha ha1 hk hL f y‖ ≤ expandingEmbeddingBound a k * ‖f‖ := by
  rw [expandingPhysicalContinuous_apply]
  exact expandingTorusFunction_point_bound a k L ha ha1 hk hL f _

theorem expandingSchwartzFilter_physical (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (K : 𝓢(E, ℂ)) (f : FourierL2) (y : E) :
    expandingPhysicalContinuous a k L ha ha1 hk hL (expandingSchwartzFilter L K f) y =
      ∫ z : E, K z * expandingPhysicalContinuous a k L ha ha1 hk hL f (y - z) := by
  change spatialFourierSeries (expandingFourierCoefficient a k L (expandingSchwartzFilter L K f))
    (L⁻¹ • y) = _
  have he : expandingFourierCoefficient a k L (expandingSchwartzFilter L K f) =
      fun n : frequencyLattice => radianFourierKernel K (L⁻¹ • (n : E)) *
        expandingFourierCoefficient a k L f n := by
    funext n
    exact expandingFourierCoefficient_multiplier a k L _ _ _ _ f n
  rw [he]
  exact schwartzFourierConvolution_eq L K _
    (summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL f) y

theorem expandingSchwartzFilter_ball (a k L R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (K : 𝓢(E, ℂ)) (f : FourierL2) (y : Metric.closedBall (0 : E) R) :
    expandingPhysicalContinuous a k L ha ha1 hk hL (expandingSchwartzFilter L K f) y =
      schwartzBallConvolution R K (expandingPhysicalContinuous a k L ha ha1 hk hL f) y := by
  rw [expandingSchwartzFilter_physical, schwartzBallConvolution_apply R
    (expandingEmbeddingBound a k * ‖f‖) (by unfold expandingEmbeddingBound; positivity)]
  exact expandingPhysicalContinuous_norm_le a k L ha ha1 hk hL f

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_UnitTorusPhysical
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact physical scaling of continuous functions on the unit torus -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingUnitTorusFunction_physical (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) (y : E) :
    expandingUnitTorusFunction a k L f (unitTorusProjection ((2 * Real.pi * L)⁻¹ • y)) =
      expandingPhysicalContinuous a k L ha ha1 hk hL f y := by
  rw [expandingUnitTorusFunction_projection a k L ha ha1 hk hL,
    expandingPhysicalContinuous_apply]
  congr 2
  rw [smul_smul]
  congr 1
  field_simp

theorem expandingUnitTorusFunction_sample (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (K : 𝓢(E, ℂ)) :
    expandingUnitTorusFunction a k L
      (schwartzTorusSample a k L ha1 hk hL (radianFourierKernel K)) =
        schwartzPeriodizedTorus (periodizationRescale L (by linarith) K) := by
  ext x
  obtain ⟨y, rfl⟩ := unitTorusProjection_isOpenQuotientMap.surjective x
  rw [expandingUnitTorusFunction_projection a k L ha ha1 hk hL,
    schwartzPeriodizedTorus_projection, schwartzPeriodization_apply]
  have hy : (2 * Real.pi) • y = L⁻¹ • ((2 * Real.pi * L) • y) := by
    rw [smul_smul]
    congr 1
    field_simp
  rw [hy, schwartzTorusSample_physical a k L ha ha1 hk hL]
  apply tsum_congr
  intro n
  rw [periodizationRescale_apply, smul_add]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingCompactWeightIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical L² identity for the actual sampled torus coefficient -/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "T" => UnitAddTorus (Fin 12)

attribute [local instance] OAI.DefocusingNLS.expandingCompactWeightMeasure
local instance expandingCompactWeightProbability_rb0d109_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem expandingCompactWeight_integral (a k L R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (hLR : 2 * R < 2 * Real.pi * L) (K : 𝓢(E, ℂ))
    (hK : ∀ y : E, R < ‖y‖ → K y = 0) (f : FourierL2) :
    (2 * Real.pi * L) ^ 12 * (∫ x : T,
      ‖expandingUnitTorusFunction a k L
          (schwartzTorusSample a k L ha1 hk hL (radianFourierKernel K)) x *
        expandingUnitTorusFunction a k L f x‖ ^ 2) =
      ∫ y : E, ‖K y * expandingPhysicalContinuous a k L ha ha1 hk hL f y‖ ^ 2 := by
  rw [expandingUnitTorusFunction_sample a k L ha ha1 hk hL]
  rw [separatedSchwartz_torus_weighted_integral L R (by linarith) hLR K hK]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [expandingUnitTorusFunction_physical a k L ha ha1 hk hL]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingLinearization
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.schwartzOddPower_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Pointwise meaning of the uniform expanding-torus linearization -/

namespace DefocusingNLS

/-- At each torus point, the Sobolev derivative is the scalar real derivative. -/
theorem expandingOddPower_fderiv_pointwise (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ)
    (q v : FourierL2) (x : SchrodingerTorus) :
    expandingTorusFunction a k L (fderiv ℝ (expandingOddPower a k L ha ha1 hk hL m) q v) x =
      oddPowerDerivative m (expandingTorusFunction a k L q x) (expandingTorusFunction a k L v x) := by
  let E := (expandingPointEvaluation a k L ha ha1 hk hL x).restrictScalars ℝ
  have hE (f : FourierL2) : E f = expandingTorusFunction a k L f x :=
    (expandingTorusFunction_eq_evaluation a k L ha ha1 hk hL x f).symm
  have hN := ((contDiff_expandingOddPower a k L ha ha1 hk hL m).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) q).hasFDerivAt
  have hleft := E.hasFDerivAt.comp q hN
  have hright := (hasFDerivAt_oddPowerNonlinearity m (E q)).comp q E.hasFDerivAt
  have heq : (fun f : FourierL2 => E (expandingOddPower a k L ha ha1 hk hL m f)) =
      (fun f : FourierL2 => oddPowerNonlinearity m (E f)) := by
    funext f
    simpa only [hE] using expandingOddPower_apply a k L ha ha1 hk hL m f x
  have hderiv : E.comp (fderiv ℝ (expandingOddPower a k L ha ha1 hk hL m) q) =
      (oddPowerDerivative m (E q)).comp E := by
    apply hleft.unique
    simpa only [Function.comp_def, ← heq] using hright
  have h := congrArg (fun L : FourierL2 →L[ℝ] ℂ => L v) hderiv
  simpa only [ContinuousLinearMap.comp_apply, hE] using h

/-- The two circular components of the exact linearized odd-power operator. -/
theorem expandingOddPower_fderiv_pointwise_explicit (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ)
    (q v : FourierL2) (x : SchrodingerTorus) :
    expandingTorusFunction a k L (fderiv ℝ (expandingOddPower a k L ha ha1 hk hL m) q v) x =
      ((m + 1 : ℕ) : ℂ) * (expandingTorusFunction a k L q x) ^ m *
        star (expandingTorusFunction a k L q x) ^ m * expandingTorusFunction a k L v x +
      (m : ℂ) * (expandingTorusFunction a k L q x) ^ (m + 1) *
        star (expandingTorusFunction a k L q x) ^ (m - 1) * star (expandingTorusFunction a k L v x) := by
  rw [expandingOddPower_fderiv_pointwise]
  simp [oddPowerDerivative, smul_eq_mul]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Polynomial coefficient fields for the exact scalar linearization -/

open scoped ComplexConjugate

namespace DefocusingNLS

theorem expandingConstant_coefficient (a k L : ℝ) (hL : 1 ≤ L) (c : ℂ) (n : frequencyLattice) :
    expandingFourierCoefficient a k L (expandingConstant a k L c) n = if n = 0 then c else 0 := by
  classical
  by_cases hn : n = 0
  · subst n
    simp only [ite_true, if_true]
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (expandingSobolevWeight_pos a k L hL 0).ne')
    rw [weight_mul_expandingFourierCoefficient a k L hL]
    simp [expandingConstant]
  · simp [expandingConstant, expandingFourierCoefficient, lp.single_apply, hn]

theorem expandingConstant_function (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (c : ℂ) (x : SchrodingerTorus) :
    expandingTorusFunction a k L (expandingConstant a k L c) x = c := by
  classical
  have hz : frequencyCoordinates (0 : frequencyLattice) = 0 := frequencyCoordinatesEquiv.map_zero
  rw [expandingTorusFunction_apply a k L ha ha1 hk hL]
  simp only [expandingConstant_coefficient a k L hL]
  rw [tsum_eq_single 0]
  · simp [torusCharacter, hz]
  · intro n hn
    simp [hn]

theorem expandingPower_function (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (q : FourierL2) (n : ℕ) (x : SchrodingerTorus) :
    expandingTorusFunction a k L (expandingPower a k L ha ha1 hk hL q n) x =
      (expandingTorusFunction a k L q x) ^ n := by
  induction n with
  | zero => simp only [expandingPower, expandingConstant_function a k L ha ha1 hk hL, pow_zero]
  | succ n ih =>
    simp only [expandingPower, expandingTorusFunction_product a k L ha ha1 hk hL,
      ContinuousMap.mul_apply, ih, pow_succ]
    ring

theorem expandingTorusFunction_injective (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) :
    Function.Injective (expandingTorusFunction a k L) := by
  intro f g hfg
  ext n
  have he := expandingFourierCoefficient_eq_of_torus_eq a k L ha ha1 hk hL f g
    (fun x => congrArg (fun F : C(SchrodingerTorus, ℂ) => F (euclideanToTorus x)) hfg) n
  rw [← weight_mul_expandingFourierCoefficient a k L hL f n,
    ← weight_mul_expandingFourierCoefficient a k L hL g n, he]

theorem expandingOddPower_derivative_algebra (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ) (q f : FourierL2) :
    fderiv ℝ (expandingOddPower a k L ha ha1 hk hL m) q f =
      expandingProduct a k L ha ha1 hk hL
        (expandingCircularCoefficient a k L ha ha1 hk hL m q) f +
      expandingProduct a k L ha ha1 hk hL
        (expandingAnticircularCoefficient a k L ha ha1 hk hL m q) (fourierConjugate f) := by
  apply expandingTorusFunction_injective a k L ha ha1 hk hL
  ext x
  have hadd (u v : FourierL2) : expandingTorusFunction a k L (u + v) x =
      expandingTorusFunction a k L u x + expandingTorusFunction a k L v x := by
    simp only [expandingTorusFunction_eq_evaluation a k L ha ha1 hk hL, map_add]
  have hsmul (c : ℂ) (u : FourierL2) : expandingTorusFunction a k L (c • u) x =
      c * expandingTorusFunction a k L u x := by
    simp only [expandingTorusFunction_eq_evaluation a k L ha ha1 hk hL, map_smul, smul_eq_mul]
  rw [expandingOddPower_fderiv_pointwise_explicit]
  simp only [expandingCircularCoefficient, expandingAnticircularCoefficient, hadd, hsmul,
    expandingTorusFunction_product a k L ha ha1 hk hL, ContinuousMap.mul_apply,
    expandingPower_function a k L ha ha1 hk hL,
    expandingTorusFunction_conjugate a k L ha ha1 hk hL, starRingEnd_apply]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingEnergyInner
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Polarization of the exact expanding-torus energy identities -/

namespace DefocusingNLS

theorem expandingEnergy_inner (a k L : ℝ) (hL : 1 ≤ L) (f g : FourierL2) :
    inner ℝ f g = inner ℝ (expandingLowEnergy a k L hL f) (expandingLowEnergy a k L hL g) +
      inner ℝ (expandingHighEnergy a k L hL f) (expandingHighEnergy a k L hL g) := by
  have h := expandingEnergy_norm_sq a k L hL (f + g)
  simp only [map_add] at h
  rw [norm_add_sq_real, norm_add_sq_real, norm_add_sq_real,
    expandingEnergy_norm_sq a k L hL f, expandingEnergy_norm_sq a k L hL g] at h
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingOrderedCommutator
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact principal and commutator splitting of the torus linearization

The remainder below is formed from the actual odd-power derivative and
the actual physical Fourier derivative components.  Its definition adds
no spectral or compactness assumption.
-/

open MeasureTheory

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)

attribute [local instance] OAI.DefocusingNLS.expandingOrderedCommutatorMeasureSpace
local instance expandingOrderedCommutatorProbability_rb0d109_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem expandingOrderedCommutator_split (a L : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hL : 1 ≤ L)
    (m : ℕ) (q : FourierL2) (M : ℝ) (hM : 0 ≤ M)
    (hQB : ∀ x : T, ‖expandingUnitTorusFunction a N L q x‖ ^ (2 * m) ≤ M)
    (j : Fin N → Fin 12) (f : FourierL2) :
    expandingOrderedPhysicalEnergy a L N hL j
        (expandingLinearizedPotential a N L ha ha1 hN hL m q f) =
      torusPrincipalPotential m (expandingUnitTorusFunction a N L q)
        (expandingUnitTorusFunction a N L q).continuous M hM hQB
        (expandingOrderedPhysicalEnergy a L N hL j f) +
      expandingOrderedCommutator a L N ha ha1 hN hL m q M hM hQB j f := by
  simp only [expandingOrderedCommutator, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  abel

theorem expandingLinearized_energy_split (a L : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hL : 1 ≤ L)
    (m : ℕ) (q : FourierL2) (M : ℝ) (hM : 0 ≤ M)
    (hQB : ∀ x : T, ‖expandingUnitTorusFunction a N L q x‖ ^ (2 * m) ≤ M)
    (f : FourierL2) :
    let B := expandingLinearizedPotential a N L ha ha1 hN hL m q
    let D := expandingOrderedPhysicalEnergy a L N hL
    let P := torusPrincipalPotential m (expandingUnitTorusFunction a N L q)
      (expandingUnitTorusFunction a N L q).continuous M hM hQB
    inner ℝ f (B f) =
      inner ℝ (expandingLowEnergy a N L hL f) (expandingLowEnergy a N L hL (B f)) +
        (∑ j, inner ℝ (D j f) (P (D j f))) +
        ∑ j, inner ℝ (D j f) (expandingOrderedCommutator a L N ha ha1 hN hL m q M hM hQB j f) := by
  intro B D P
  dsimp only [B, D, P]
  rw [expandingEnergy_inner a N L hL f (B f),
    ← expandingOrderedPhysicalEnergy_inner a L N hL f (B f)]
  simp only [B, expandingOrderedCommutator_split a L N ha ha1 hN hL m q M hM hQB,
    inner_add_right, Finset.sum_add_distrib]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingOrderedConjugate
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Real differentiation commutes with physical complex conjugation -/

open scoped ComplexConjugate

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousOrderedSymbol_conjugate (N : ℕ) (j : Fin N → Fin 12) (ξ : E) :
    conj (homogeneousOrderedSymbol N j (-ξ)) = homogeneousOrderedSymbol N j ξ := by
  simp only [homogeneousOrderedSymbol, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  change conj ((-(ξ (j i)) : ℝ) * Complex.I) = (ξ (j i) : ℂ) * Complex.I
  simp only [map_mul, Complex.conj_ofReal, map_neg, Complex.conj_I, Complex.ofReal_neg]
  ring

theorem expandingOrderedMultiplier_conjugate (a L : ℝ) (N : ℕ)
    (j : Fin N → Fin 12) (n : frequencyLattice) :
    conj (expandingOrderedMultiplier a L N j (-n)) = expandingOrderedMultiplier a L N j n := by
  simp only [expandingOrderedMultiplier, map_mul, Complex.conj_ofReal,
    Submodule.coe_neg, homogeneousOrderedSymbol_conjugate]
  congr 2
  simp only [expandingSobolevWeight, expandingSobolevWeightSq, norm_neg]

theorem expandingOrderedFourierEnergy_conjugate (a L : ℝ) (N : ℕ) (hL : 1 ≤ L)
    (j : Fin N → Fin 12) (f : FourierL2) :
    expandingOrderedFourierEnergy a L N hL j (fourierConjugate f) =
      fourierConjugate (expandingOrderedFourierEnergy a L N hL j f) := by
  ext n
  simp only [expandingOrderedFourierEnergy_apply, fourierConjugate_apply, map_mul,
    expandingOrderedMultiplier_conjugate]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingOddCommutator
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The full scalar odd-power commutator in Fourier coordinates -/

namespace DefocusingNLS

attribute [local irreducible] expandingCircularCoefficient expandingAnticircularCoefficient
  expandingProduct expandingFourierCoefficient expandingOrderedFourierEnergy

theorem expandingOddFourierCommutator_eq (a L : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hL : 1 ≤ L)
    (m : ℕ) (q f : FourierL2) (j : Fin N → Fin 12) :
    expandingOddFourierCommutator a L N ha ha1 hN hL m q f j =
      (-Complex.I) •
        (expandingProductCommutator a L N ha ha1 hN hL j
          (expandingCircularCoefficient a N L ha ha1 hN hL m q) f +
        expandingProductCommutator a L N ha ha1 hN hL j
          (expandingAnticircularCoefficient a N L ha ha1 hN hL m q) (fourierConjugate f)) := by
  unfold expandingOddFourierCommutator
  change expandingOrderedFourierEnergy a L N hL j
    ((-Complex.I) • fderiv ℝ (expandingOddPower a N L ha ha1 hN hL m) q f) - _ = _
  rw [map_smul, expandingOddPower_derivative_algebra a N L ha ha1 hN hL, map_add]
  simp only [expandingProductCommutator, expandingOrderedFourierEnergy_conjugate,
    smul_sub, smul_add]
  abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusConjugation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical complex conjugation under the torus Fourier isometry -/

open MeasureTheory
open scoped ComplexConjugate

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)
local notation "H" => Lp ℂ 2 (volume : Measure T)

attribute [local instance] OAI.DefocusingNLS.torusConjugationMeasure
local instance torusConjugationProbability_rb0d109_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem torusL2Conjugation_ae (f : H) : torusL2Conjugation f =ᵐ[volume] (fun x => conj (f x)) :=
  ContinuousLinearMap.coeFn_compLpL _ f

theorem torusL2Conjugation_coefficient (f : H) (n : Fin 12 → ℤ) :
    UnitAddTorus.mFourierCoeff (torusL2Conjugation f) n =
      conj (UnitAddTorus.mFourierCoeff f (-n)) := by
  unfold UnitAddTorus.mFourierCoeff
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [torusL2Conjugation_ae f] with x hx
  simp only [hx, neg_neg, smul_eq_mul, map_mul, UnitAddTorus.mFourier_neg]

theorem torusFourierIsometry_conjugate (f : FourierL2) :
    torusFourierIsometry (fourierConjugate f) = torusL2Conjugation (torusFourierIsometry f) := by
  apply UnitAddTorus.mFourierBasis.repr.injective
  ext i
  obtain ⟨n, rfl⟩ := frequencyCoordinatesEquiv.surjective i
  rw [UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierBasis_repr]
  change UnitAddTorus.mFourierCoeff (torusFourierIsometry (fourierConjugate f)) (frequencyCoordinates n) =
    UnitAddTorus.mFourierCoeff (torusL2Conjugation (torusFourierIsometry f)) (frequencyCoordinates n)
  rw [torusL2Conjugation_coefficient, torusFourierIsometry_coefficient]
  have hn : -frequencyCoordinates n = frequencyCoordinates (-n) := by
    exact (frequencyCoordinatesEquiv.map_neg n).symm
  rw [hn, torusFourierIsometry_coefficient, fourierConjugate_apply]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_UnitTorusPolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Polynomial identities in the physical unit-torus realization -/

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)

variable (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)

theorem expandingUnitTorusFunction_product (f g : FourierL2) :
    expandingUnitTorusFunction a k L (expandingProduct a k L ha ha1 hk hL f g) =
      expandingUnitTorusFunction a k L f * expandingUnitTorusFunction a k L g := by
  ext t
  obtain ⟨x, rfl⟩ := unitTorusProjection_isOpenQuotientMap.surjective t
  simp only [ContinuousMap.mul_apply, expandingUnitTorusFunction_projection a k L ha ha1 hk hL,
    expandingTorusFunction_product a k L ha ha1 hk hL]

include ha ha1 hk hL in
theorem expandingUnitTorusFunction_smul (c : ℂ) (f : FourierL2) :
    expandingUnitTorusFunction a k L (c • f) = c • expandingUnitTorusFunction a k L f := by
  ext t
  obtain ⟨x, rfl⟩ := unitTorusProjection_isOpenQuotientMap.surjective t
  simp only [ContinuousMap.smul_apply, expandingUnitTorusFunction_projection a k L ha ha1 hk hL,
    expandingTorusFunction_eq_evaluation a k L ha ha1 hk hL, map_smul]

include ha ha1 hk hL in
theorem expandingUnitTorusFunction_conjugate (f : FourierL2) :
    expandingUnitTorusFunction a k L (fourierConjugate f) = star (expandingUnitTorusFunction a k L f) := by
  ext t
  obtain ⟨x, rfl⟩ := unitTorusProjection_isOpenQuotientMap.surjective t
  simp only [ContinuousMap.star_apply, expandingUnitTorusFunction_projection a k L ha ha1 hk hL,
    expandingTorusFunction_conjugate a k L ha ha1 hk hL, starRingEnd_apply]

theorem expandingUnitTorusFunction_power (f : FourierL2) (m : ℕ) :
    expandingUnitTorusFunction a k L (expandingPower a k L ha ha1 hk hL f m) =
      (expandingUnitTorusFunction a k L f) ^ m := by
  ext t
  obtain ⟨x, rfl⟩ := unitTorusProjection_isOpenQuotientMap.surjective t
  simp only [ContinuousMap.pow_apply, expandingUnitTorusFunction_projection a k L ha ha1 hk hL,
    expandingPower_function a k L ha ha1 hk hL]

theorem expandingCircular_unit (m : ℕ) (q : FourierL2) (t : T) :
    expandingUnitTorusFunction a k L (expandingCircularCoefficient a k L ha ha1 hk hL m q) t =
      ((m + 1 : ℕ) : ℂ) * (expandingUnitTorusFunction a k L q t) ^ m *
        star (expandingUnitTorusFunction a k L q t) ^ m := by
  simp only [expandingCircularCoefficient, expandingUnitTorusFunction_smul a k L ha ha1 hk hL,
    expandingUnitTorusFunction_product a k L ha ha1 hk hL,
    expandingUnitTorusFunction_power a k L ha ha1 hk hL,
    expandingUnitTorusFunction_conjugate a k L ha ha1 hk hL,
    ContinuousMap.smul_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
    ContinuousMap.star_apply, smul_eq_mul]
  ring

theorem expandingAnticircular_unit (m : ℕ) (q : FourierL2) (t : T) :
    expandingUnitTorusFunction a k L (expandingAnticircularCoefficient a k L ha ha1 hk hL m q) t =
      (m : ℂ) * (expandingUnitTorusFunction a k L q t) ^ (m + 1) *
        star (expandingUnitTorusFunction a k L q t) ^ (m - 1) := by
  simp only [expandingAnticircularCoefficient, expandingUnitTorusFunction_smul a k L ha ha1 hk hL,
    expandingUnitTorusFunction_product a k L ha ha1 hk hL,
    expandingUnitTorusFunction_power a k L ha ha1 hk hL,
    expandingUnitTorusFunction_conjugate a k L ha ha1 hk hL,
    ContinuousMap.smul_apply, ContinuousMap.mul_apply, ContinuousMap.pow_apply,
    ContinuousMap.star_apply, smul_eq_mul]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusCircularPotential
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The two physical multiplication blocks of the actual principal potential -/

open MeasureTheory

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)
local notation "H" => Lp ℂ 2 (volume : Measure T)

attribute [local irreducible] torusPrincipalPotential torusL2Product torusL2Conjugation
  expandingCircularCoefficient expandingAnticircularCoefficient

attribute [local instance] OAI.DefocusingNLS.torusCircularPotentialMeasure
local instance torusCircularPotentialProbability_rb0d109_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem torusPrincipalPotential_circular (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ) (q : FourierL2)
    (M : ℝ) (hM : 0 ≤ M)
    (hQB : ∀ x : T, ‖expandingUnitTorusFunction a k L q x‖ ^ (2 * m) ≤ M) (v : H) :
    torusPrincipalPotential m (expandingUnitTorusFunction a k L q)
      (expandingUnitTorusFunction a k L q).continuous M hM hQB v =
    (-Complex.I) •
      (torusL2Product (expandingUnitTorusFunction a k L
        (expandingCircularCoefficient a k L ha ha1 hk hL m q)) v +
       torusL2Product (expandingUnitTorusFunction a k L
        (expandingAnticircularCoefficient a k L ha ha1 hk hL m q)) (torusL2Conjugation v)) := by
  let A := expandingUnitTorusFunction a k L (expandingCircularCoefficient a k L ha ha1 hk hL m q)
  let B := expandingUnitTorusFunction a k L (expandingAnticircularCoefficient a k L ha ha1 hk hL m q)
  have hp : torusPrincipalPotential m (expandingUnitTorusFunction a k L q)
      (expandingUnitTorusFunction a k L q).continuous M hM hQB v =ᵐ[volume]
      (fun x => -Complex.I * oddPowerDerivative m (expandingUnitTorusFunction a k L q x) (v x)) := by
    unfold torusPrincipalPotential
    exact torusPrincipalAction_ae m (expandingUnitTorusFunction a k L q)
      (expandingUnitTorusFunction a k L q).continuous M hM hQB v
  apply Lp.ext
  filter_upwards [hp, torusL2Product_ae A v, torusL2Product_ae B (torusL2Conjugation v),
    torusL2Conjugation_ae v, Lp.coeFn_add (torusL2Product A v) (torusL2Product B (torusL2Conjugation v)),
    Lp.coeFn_smul (-Complex.I) (torusL2Product A v + torusL2Product B (torusL2Conjugation v))]
    with x hp hA hB hJ hadd hsmul
  rw [hp, hsmul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hA, hB, hJ]
  dsimp only [A, B]
  rw [expandingCircular_unit a k L ha ha1 hk hL, expandingAnticircular_unit a k L ha ha1 hk hL]
  simp only [oddPowerDerivative, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, starL'_apply, smul_eq_mul, starRingEnd_apply]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusOddCommutator
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The full physical odd-power commutator has uniform high-frequency gain -/

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)

attribute [local irreducible] expandingCircularCoefficient expandingAnticircularCoefficient
  expandingProduct expandingFourierCoefficient expandingOrderedFourierEnergy
  torusPrincipalPotential torusL2Product

theorem torusOddCommutator_identification (a L : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hL : 1 ≤ L)
    (m : ℕ) (q : FourierL2) (M : ℝ) (hM : 0 ≤ M)
    (hQB : ∀ x : T, ‖expandingUnitTorusFunction a N L q x‖ ^ (2 * m) ≤ M)
    (f : FourierL2) (j : Fin N → Fin 12) :
    torusFourierIsometry (expandingOddFourierCommutator a L N ha ha1 hN hL m q f j) =
      expandingOrderedCommutator a L N ha ha1 hN hL m q M hM hQB j f := by
  unfold expandingOddFourierCommutator
  rw [map_sub, map_smul, map_add,
    torusFourierIsometry_expanding_convolution a N L ha ha1 hN hL,
    torusFourierIsometry_expanding_convolution a N L ha ha1 hN hL,
    torusFourierIsometry_conjugate]
  have hP := torusPrincipalPotential_circular a N L ha ha1 hN hL m q M hM hQB
    (expandingOrderedPhysicalEnergy a L N hL j f)
  dsimp only [expandingOrderedPhysicalEnergy, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe] at hP
  change torusFourierIsometry (expandingOrderedFourierEnergy a L N hL j
    (expandingLinearizedPotential a N L ha ha1 hN hL m q f)) - _ = _
  rw [← hP]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDyadicPartition
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.profileCoreSchwartz_apply _root_.OAI.DefocusingNLS.smoothFrequencyCutoff_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A concrete smooth dyadic partition in twelve dimensions -/

open Filter
open scoped SchwartzMap Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousCoreCutoff_one (x : E) (hx : ‖x‖ ≤ 1 / 2) :
    homogeneousCoreCutoff x = 1 := by
  rw [homogeneousCoreCutoff_apply, homogeneousCoreBump.one_of_mem_closedBall]
  · simp
  · simpa [homogeneousCoreBump, Metric.mem_closedBall, dist_zero_right] using hx

theorem homogeneousCoreCutoff_zero (x : E) (hx : 1 ≤ ‖x‖) :
    homogeneousCoreCutoff x = 0 := by
  rw [homogeneousCoreCutoff_apply, homogeneousCoreBump.zero_of_le_dist]
  · simp
  · simpa [homogeneousCoreBump, dist_zero_right] using hx

theorem homogeneousAnnulusCutoff_support :
    ∀ x ∈ tsupport (homogeneousAnnulusCutoff : E → ℂ),
      (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2 := by
  apply closure_minimal ?_ ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))
  intro x hx
  constructor
  · by_contra h
    change ¬ (1 / 2 : ℝ) ≤ ‖x‖ at h
    have hs : ‖x‖ ≤ 1 / 2 := (lt_of_not_ge h).le
    have hs' : ‖(1 / 2 : ℝ) • x‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      norm_num
      linarith [norm_nonneg x]
    exact hx (by
      rw [homogeneousAnnulusCutoff_apply, homogeneousCoreCutoff_one ((1 / 2 : ℝ) • x) hs',
        homogeneousCoreCutoff_one x hs, sub_self])
  · by_contra h
    change ¬ ‖x‖ ≤ (2 : ℝ) at h
    have hs : 1 ≤ ‖x‖ := by linarith [lt_of_not_ge h]
    have hs' : 1 ≤ ‖(1 / 2 : ℝ) • x‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      norm_num
      linarith [lt_of_not_ge h]
    exact hx (by
      rw [homogeneousAnnulusCutoff_apply, homogeneousCoreCutoff_zero ((1 / 2 : ℝ) • x) hs',
        homogeneousCoreCutoff_zero x hs, sub_self])

theorem homogeneousCoreCutoff_dyadic_tendsto_one (y : E) :
    Tendsto (fun n : ℕ => homogeneousCoreCutoff (((2 : ℝ) ^ n)⁻¹ • y)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹ • y) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    simpa only [inv_pow, zero_smul] using hp.smul_const y
  have hc := homogeneousCoreCutoff.continuous.continuousAt.tendsto.comp ht
  simpa only [Function.comp_def, homogeneousCoreCutoff_one 0 (by simp)] using hc

theorem homogeneousAnnulusCutoff_dyadic_eventually_zero (y : E) :
    ∀ᶠ n : ℕ in atTop, homogeneousAnnulusCutoff (((2 : ℝ) ^ n)⁻¹ • y) = 0 := by
  have ht : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹ • y) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    simpa only [inv_pow, zero_smul] using hp.smul_const y
  have he : ∀ᶠ x : E in 𝓝 0, homogeneousAnnulusCutoff x = 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : E) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    have hslt : ‖x‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hs : ‖x‖ ≤ 1 / 2 := hslt.le
    have hs' : ‖(1 / 2 : ℝ) • x‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      norm_num
      linarith [norm_nonneg x]
    rw [homogeneousAnnulusCutoff_apply, homogeneousCoreCutoff_one ((1 / 2 : ℝ) • x) hs',
      homogeneousCoreCutoff_one x hs, sub_self]
  exact ht.eventually he

theorem homogeneousAnnulusCutoff_dyadic_sum (y : E) :
    HasSum (fun n : ℕ => homogeneousAnnulusCutoff (((2 : ℝ) ^ n)⁻¹ • y))
      (1 - homogeneousCoreCutoff y) := by
  have hz := homogeneousAnnulusCutoff_dyadic_eventually_zero y
  have hs : Summable (fun n : ℕ =>
      ‖homogeneousAnnulusCutoff (((2 : ℝ) ^ n)⁻¹ • y)‖) := by
    apply Summable.of_norm_bounded_eventually_nat (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))
    filter_upwards [hz] with n hn
    simp [hn]
  apply (hasSum_iff_tendsto_nat_of_summable_norm hs).mpr
  have hpartial (n : ℕ) :
      ∑ j ∈ Finset.range n, homogeneousAnnulusCutoff (((2 : ℝ) ^ j)⁻¹ • y) =
        homogeneousCoreCutoff (((2 : ℝ) ^ n)⁻¹ • y) - homogeneousCoreCutoff y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, homogeneousAnnulusCutoff_apply]
      have he : (1 / 2 : ℝ) • (((2 : ℝ) ^ n)⁻¹ • y) = ((2 : ℝ) ^ (n + 1))⁻¹ • y := by
        rw [smul_smul, pow_succ, mul_inv_rev]
        norm_num
      rw [he]
      ring
  simp_rw [hpartial]
  exact (homogeneousCoreCutoff_dyadic_tendsto_one y).sub_const _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzFrequencyCutoff
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.profileCoreSchwartz_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A smooth frequency cutoff and its exact radian inverse Fourier kernel -/

open scoped SchwartzMap FourierTransform

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radianFourierKernel_inverseKernel (ψ : 𝓢(E, ℂ)) :
    radianFourierKernel (radianInverseKernel ψ) = ψ := by
  ext ξ
  change (𝓕 (radianInverseKernel ψ)) ((2 * Real.pi)⁻¹ • ξ) = ψ ξ
  rw [radianInverseKernel, FourierTransform.fourier_fourierInv_eq]
  change ψ ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ)) = ψ ξ
  rw [smul_smul, mul_inv_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity), one_smul]

theorem smoothFrequencyCutoff_one (R : ℝ) (hR : 0 < R) (ξ : E) (hξ : ‖ξ‖ ≤ R) :
    smoothFrequencyCutoff R hR ξ = 1 := by
  rw [smoothFrequencyCutoff_apply]
  apply homogeneousCoreCutoff_one
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2 * R)⁻¹)]
  have h := mul_le_mul_of_nonneg_left hξ (show 0 ≤ (2 * R)⁻¹ by positivity)
  have he : (2 * R)⁻¹ * R = 1 / 2 := by field_simp
  exact he ▸ h

theorem one_sub_smoothFrequencyCutoff_norm_le (R : ℝ) (hR : 0 < R) (ξ : E) :
    ‖1 - smoothFrequencyCutoff R hR ξ‖ ≤ 1 := by
  rw [smoothFrequencyCutoff_apply, homogeneousCoreCutoff_apply, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr homogeneousCoreBump.le_one)]
  exact sub_le_self _ homogeneousCoreBump.nonneg

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingSmoothCutoff
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Smooth frequency splitting with the actual commutator remainder bound -/

open scoped SchwartzMap ENNReal

namespace DefocusingNLS

theorem expandingSmoothHigh_norm_le (L R : ℝ) (hR : 0 < R) (f : FourierL2) :
    ‖expandingSmoothHigh L R hR f‖ ≤ ‖f‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro n
  rw [expandingSmoothHigh_apply, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (one_sub_smoothFrequencyCutoff_norm_le R hR _)

theorem expandingSmoothHigh_low_zero (L R : ℝ) (hL : 0 < L) (hR : 0 < R)
    (f : FourierL2) (n : frequencyLattice) (hn : ‖n‖ < R * L) :
    expandingSmoothHigh L R hR f n = 0 := by
  rw [expandingSmoothHigh_apply, smoothFrequencyCutoff_one]
  · ring
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), Submodule.norm_coe]
    have hh : ‖n‖ / L ≤ R := (div_le_iff₀ hL).mpr hn.le
    simpa only [div_eq_mul_inv, mul_comm] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFilteredLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Smoothly filtered expanding-torus data converge on physical compact sets -/

open Filter Topology MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

@[simp] theorem expandingPhysicalBall_apply (a k L R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (f : FourierL2) (y : Metric.closedBall (0 : E) R) :
    expandingPhysicalBall a k L R ha ha1 hk hL f y =
      expandingTorusFunction a k L f (euclideanToTorus (L⁻¹ • (y : E))) := by
  change expandingPhysicalContinuous a k L ha ha1 hk hL f ((y : E) - 0) = _
  rw [sub_zero, expandingPhysicalContinuous_apply]

theorem expandingPhysicalBall_filter (a k L R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (K : 𝓢(E, ℂ)) (f : FourierL2) :
    expandingPhysicalBall a k L R ha ha1 hk hL (expandingSchwartzFilter L K f) =
      schwartzBallConvolution R K (expandingPhysicalContinuous a k L ha ha1 hk hL f) := by
  ext y
  change expandingPhysicalContinuous a k L ha ha1 hk hL (expandingSchwartzFilter L K f)
    ((y : E) - 0) = _
  rw [sub_zero]
  exact expandingSchwartzFilter_ball a k L R ha ha1 hk hL K f y

theorem tendsto_expandingPhysicalBall_filter (a k M M₀ R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hM : 0 ≤ M) (hM₀ : 0 ≤ M₀)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (K : 𝓢(E, ℂ))
    (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M) (v : C(E, ℂ))
    (hv : ∀ y, ‖v y‖ ≤ M₀)
    (hlocal : ∀ S ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ S →
      ‖expandingTorusFunction a k (L n) (f n) (euclideanToTorus ((L n)⁻¹ • y)) - v y‖ < ε) :
    Tendsto (fun n => expandingPhysicalBall a k (L n) R ha ha1 hk (hL n)
      (expandingSchwartzFilter (L n) K (f n))) atTop (𝓝 (schwartzBallConvolution R K v)) := by
  simp_rw [expandingPhysicalBall_filter]
  apply tendsto_schwartzBallConvolution R (expandingEmbeddingBound a k * M) M₀
    (by unfold expandingEmbeddingBound; positivity) hM₀ K
    (fun n => expandingPhysicalContinuous a k (L n) ha ha1 hk (hL n) (f n)) v ?_ hv ?_
  · intro n y
    exact (expandingPhysicalContinuous_norm_le a k (L n) ha ha1 hk (hL n) (f n) y).trans
      (mul_le_mul_of_nonneg_left (hf n) (by unfold expandingEmbeddingBound; positivity))
  · simpa only [expandingPhysicalContinuous_apply] using hlocal

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFilteredDerivatives
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Ordered frequency derivatives of the compactly filtered torus field -/

open Filter Topology MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem smoothDerivativeKernel_fourier (R : ℝ) (hR : 0 < R) (N : ℕ)
    (j : Fin N → Fin 12) (ξ : E) :
    radianFourierKernel (smoothDerivativeKernel R hR N j) ξ =
      homogeneousOrderedSymbol N j ξ * smoothFrequencyCutoff R hR ξ := by
  rw [smoothDerivativeKernel, homogeneousOrderedDerivative_fourier,
    radianFourierKernel_inverseKernel]
  rfl

@[simp] theorem expandingSmoothDerivative_apply (L R : ℝ) (hR : 0 < R) (N : ℕ)
    (j : Fin N → Fin 12) (f : FourierL2) (n : frequencyLattice) :
    expandingSmoothDerivative L R hR N j f n =
      (homogeneousOrderedSymbol N j (L⁻¹ • (n : E)) *
        smoothFrequencyCutoff R hR (L⁻¹ • (n : E))) * f n := by
  rw [expandingSmoothDerivative, expandingSchwartzFilter_apply, smoothDerivativeKernel_fourier]

theorem expandingSmoothDerivative_physical_bound (a k L R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hR : 0 < R)
    (N : ℕ) (j : Fin N → Fin 12) (f : FourierL2) (y : E) :
    ‖expandingPhysicalContinuous a k L ha ha1 hk hL (expandingSmoothDerivative L R hR N j f) y‖ ≤
      expandingEmbeddingBound a k * (∫ z : E, ‖smoothDerivativeKernel R hR N j z‖) * ‖f‖ := by
  refine (expandingPhysicalContinuous_norm_le a k L ha ha1 hk hL _ y).trans ?_
  have h := fourierBoundedMultiplier_norm_le
    (∫ z : E, ‖smoothDerivativeKernel R hR N j z‖)
    (integral_nonneg (fun _ => norm_nonneg _))
    (fun n : frequencyLattice => radianFourierKernel (smoothDerivativeKernel R hR N j)
      (L⁻¹ • (n : E))) (fun _ => radianFourierKernel_norm_le_integral _ _) f
  exact (mul_le_mul_of_nonneg_left h
    (by unfold expandingEmbeddingBound; positivity)).trans_eq (mul_assoc _ _ _).symm

theorem tendsto_expandingSmoothDerivative_local (a k M M₀ R S : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hM : 0 ≤ M) (hM₀ : 0 ≤ M₀) (hS : 0 < S)
    (N : ℕ) (j : Fin N → Fin 12) (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n)
    (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M) (v : C(E, ℂ)) (hv : ∀ y, ‖v y‖ ≤ M₀)
    (hlocal : ∀ T ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ T →
      ‖expandingTorusFunction a k (L n) (f n) (euclideanToTorus ((L n)⁻¹ • y)) - v y‖ < ε) :
    Tendsto (fun n => expandingPhysicalBall a k (L n) R ha ha1 hk (hL n)
      (expandingSmoothDerivative (L n) S hS N j (f n))) atTop
        (𝓝 (schwartzBallConvolution R (smoothDerivativeKernel S hS N j) v)) :=
  tendsto_expandingPhysicalBall_filter a k M M₀ R ha ha1 hk hM hM₀ L hL _ f hf v hv hlocal

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_LocalWeightedCompact
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Weighted physical L² compactness from bounded local convergence -/

open MeasureTheory Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem tendsto_weightedL2_of_pointwise_zero (C : ℝ) (V : E → ℂ) (hV : MemLp V 2 volume)
    (u : ℕ → C(E, ℂ)) (hu : ∀ n x, ‖u n x‖ ≤ C)
    (hpoint : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x : E, ‖V x * u n x‖ ^ 2) atTop (𝓝 0) := by
  have hbound (n : ℕ) (x : E) : ‖‖V x * u n x‖ ^ 2‖ ≤ ‖V x‖ ^ 2 * C ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hu n x) 2) (sq_nonneg _)
  have hp (x : E) : Tendsto (fun n => ‖V x * u n x‖ ^ 2) atTop (𝓝 0) := by
    simpa only [norm_mul, mul_pow, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using
      ((hpoint x).norm.pow 2).const_mul (‖V x‖ ^ 2)
  have hi : Integrable (fun x => ‖V x‖ ^ 2 * C ^ 2) :=
    (hV.integrable_norm_pow (p := 2) (by norm_num)).mul_const _
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => ‖V x * u n x‖ ^ 2) volume :=
    (hV.aestronglyMeasurable.mul (u n).continuous.aestronglyMeasurable).norm.pow 2
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (fun x => ‖V x‖ ^ 2 * C ^ 2) hm hi (fun n => ae_of_all _ (hbound n)) (ae_of_all _ hp)

theorem tendsto_weightedL2_of_locally_uniform_zero (C : ℝ) (V : E → ℂ) (hV : MemLp V 2 volume)
    (u : ℕ → C(E, ℂ)) (hu : ∀ n x, ‖u n x‖ ≤ C)
    (hlocal : ∀ S ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ S → ‖u n y‖ < ε) :
    Tendsto (fun n => ∫ x : E, ‖V x * u n x‖ ^ 2) atTop (𝓝 0) := by
  apply tendsto_weightedL2_of_pointwise_zero C V hV u hu
  intro x
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_order.2
  constructor
  · intro r hr
    exact Eventually.of_forall (fun n => hr.trans_le (norm_nonneg _))
  · intro ε hε
    filter_upwards [hlocal ‖x‖ ε hε] with n hn
    exact hn x le_rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFilteredWeightedLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The weighted physical L² limit of actual filtered derivatives -/

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem tendsto_expandingSmoothDerivative_weightedL2 (a k M S : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hS : 0 < S)
    (N : ℕ) (j : Fin N → Fin 12) (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n)
    (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M)
    (hlocal : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ R →
      ‖expandingTorusFunction a k (L n) (f n) (euclideanToTorus ((L n)⁻¹ • y))‖ < ε)
    (V : E → ℂ) (hV : MemLp V 2 volume) :
    Tendsto (fun n => ∫ y : E, ‖V y *
      expandingPhysicalContinuous a k (L n) ha ha1 hk (hL n)
        (expandingSmoothDerivative (L n) S hS N j (f n)) y‖ ^ 2) atTop (𝓝 0) := by
  let u := fun n => expandingPhysicalContinuous a k (L n) ha ha1 hk (hL n)
    (expandingSmoothDerivative (L n) S hS N j (f n))
  let D := expandingEmbeddingBound a k * (∫ z : E, ‖smoothDerivativeKernel S hS N j z‖)
  have hD : 0 ≤ D := mul_nonneg (by unfold expandingEmbeddingBound; positivity)
    (integral_nonneg (fun _ => norm_nonneg _))
  apply tendsto_weightedL2_of_pointwise_zero (D * M) V hV u
  · intro n y
    exact (expandingSmoothDerivative_physical_bound a k (L n) S ha ha1 hk (hL n) hS N j (f n) y).trans
      (mul_le_mul_of_nonneg_left (hf n) hD)
  · intro y
    let R := ‖y‖
    have hu := tendsto_expandingSmoothDerivative_local a k M 0 R S ha ha1 hk
      ((norm_nonneg (f 0)).trans (hf 0)) le_rfl hS N j L hL f hf (0 : C(E, ℂ))
      (by simp) (by simpa only [ContinuousMap.zero_apply, sub_zero] using hlocal)
    have hy : y ∈ Metric.closedBall (0 : E) R := by
      simp only [Metric.mem_closedBall, dist_zero_right, R, le_refl]
    have he := (ContinuousMap.evalCLM (R := ℂ) ⟨y, hy⟩).continuous.tendsto
      (schwartzBallConvolution R (smoothDerivativeKernel S hS N j) (0 : C(E, ℂ)))
    have hz : schwartzBallConvolution R (smoothDerivativeKernel S hS N j) (0 : C(E, ℂ)) = 0 := by
      ext x
      rw [schwartzBallConvolution_apply R 0 le_rfl _ _ (by simp)]
      simp
    have hh := he.comp hu
    change Tendsto (fun n => expandingPhysicalBall a k (L n) R ha ha1 hk (hL n)
      (expandingSmoothDerivative (L n) S hS N j (f n)) ⟨y, hy⟩) atTop _ at hh
    rw [hz] at hh
    simpa only [expandingPhysicalBall_apply, ContinuousMap.zero_apply, map_zero,
      expandingPhysicalContinuous_apply, u] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingCompactWeightLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compactly supported torus coefficients annihilate localized weak-null filtered data -/

open Filter Topology MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "T" => UnitAddTorus (Fin 12)

attribute [local instance] OAI.DefocusingNLS.expandingCompactLimitMeasure
local instance expandingCompactLimitProbability_rb0d109_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem tendsto_expandingCompactWeight_derivative (a k M R S : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hS : 0 < S)
    (N : ℕ) (j : Fin N → Fin 12) (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n)
    (hLinf : Tendsto L atTop atTop) (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M)
    (hlocal : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ R →
      ‖expandingTorusFunction a k (L n) (f n) (euclideanToTorus ((L n)⁻¹ • y))‖ < ε)
    (K : 𝓢(E, ℂ)) (hK : ∀ y : E, R < ‖y‖ → K y = 0) :
    Tendsto (fun n => (2 * Real.pi * L n) ^ 12 * (∫ x : T,
      ‖expandingUnitTorusFunction a k (L n)
          (schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel K)) x *
        expandingUnitTorusFunction a k (L n)
          (expandingSmoothDerivative (L n) S hS N j (f n)) x‖ ^ 2)) atTop (𝓝 0) := by
  have ht := tendsto_expandingSmoothDerivative_weightedL2 a k M S ha ha1 hk hS N j
    L hL f hf hlocal K (K.memLp 2)
  have he : ∀ᶠ n in atTop, (2 * Real.pi * L n) ^ 12 * (∫ x : T,
      ‖expandingUnitTorusFunction a k (L n)
          (schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel K)) x *
        expandingUnitTorusFunction a k (L n)
          (expandingSmoothDerivative (L n) S hS N j (f n)) x‖ ^ 2) =
      ∫ y : E, ‖K y * expandingPhysicalContinuous a k (L n) ha ha1 hk (hL n)
        (expandingSmoothDerivative (L n) S hS N j (f n)) y‖ ^ 2 := by
    filter_upwards [hLinf.eventually (eventually_ge_atTop R)] with n hn
    apply expandingCompactWeight_integral a k (L n) R ha ha1 hk (hL n) _ K hK
    calc
      2 * R ≤ 2 * L n := mul_le_mul_of_nonneg_left hn (by norm_num)
      _ < 2 * Real.pi * L n := mul_lt_mul_of_pos_right
        (by linarith [Real.pi_gt_three] : (2 : ℝ) < 2 * Real.pi) (by linarith [hL n])
  exact ht.congr' (he.mono fun _ hn => hn.symm)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingCompactPhysicalLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Norm compactness of the sampled coefficient times filtered derivatives -/

open Filter Topology MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable local instance expandingCompactPhysicalMeasure_rb0d109_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance expandingCompactPhysicalProbability_rb0d109_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem tendsto_expandingCompactPhysical_derivative (a k M R S : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hS : 0 < S)
    (N : ℕ) (j : Fin N → Fin 12) (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n)
    (hLinf : Tendsto L atTop atTop) (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M)
    (hlocal : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ R →
      ‖expandingTorusFunction a k (L n) (f n) (euclideanToTorus ((L n)⁻¹ • y))‖ < ε)
    (K : 𝓢(E, ℂ)) (hK : ∀ y : E, R < ‖y‖ → K y = 0) :
    Tendsto (fun n => ‖torusPhysicalL2Value (L n)
      (expandingUnitTorusFunction a k (L n)
          (schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel K)) *
        expandingUnitTorusFunction a k (L n)
          (expandingSmoothDerivative (L n) S hS N j (f n)))‖) atTop (𝓝 0) := by
  have ht := tendsto_expandingCompactWeight_derivative a k M R S ha ha1 hk hS N j
    L hL hLinf f hf hlocal K hK
  have hs : Tendsto (fun n => ‖torusPhysicalL2Value (L n)
      (expandingUnitTorusFunction a k (L n)
          (schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel K)) *
        expandingUnitTorusFunction a k (L n)
          (expandingSmoothDerivative (L n) S hS N j (f n)))‖ ^ 2) atTop (𝓝 0) := by
    simpa only [torusPhysicalL2Value_norm_sq, ContinuousMap.mul_apply] using ht
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingGeneralFilterLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Weighted compactness for an arbitrary fixed Schwartz Fourier filter -/

open Filter Topology MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable local instance expandingGeneralFilterMeasure_rb0d109_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance expandingGeneralFilterProbability_rb0d109_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable (a k M : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
  (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n)
  (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M)
  (hlocal : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ R →
    ‖expandingTorusFunction a k (L n) (f n) (euclideanToTorus ((L n)⁻¹ • y))‖ < ε)

include hf hlocal

theorem tendsto_expandingSchwartzFilter_pointwise_zero (J : 𝓢(E, ℂ)) (y : E) :
    Tendsto (fun n => expandingPhysicalContinuous a k (L n) ha ha1 hk (hL n)
      (expandingSchwartzFilter (L n) J (f n)) y) atTop (𝓝 0) := by
  have hM : 0 ≤ M := (norm_nonneg (f 0)).trans (hf 0)
  let C := expandingEmbeddingBound a k * M
  have hC : 0 ≤ C := mul_nonneg (by unfold expandingEmbeddingBound; positivity) hM
  let u := fun n => expandingPhysicalContinuous a k (L n) ha ha1 hk (hL n) (f n)
  have hb (n : ℕ) (x : E) : ‖u n x‖ ≤ C :=
    (expandingPhysicalContinuous_norm_le a k (L n) ha ha1 hk (hL n) (f n) x).trans
      (mul_le_mul_of_nonneg_left (hf n) (by unfold expandingEmbeddingBound; positivity))
  have hc := tendsto_schwartzBallConvolution_zero ‖y‖ C hC J u hb
    (by simpa only [u, expandingPhysicalContinuous_apply] using hlocal)
  have hy : y ∈ Metric.closedBall (0 : E) ‖y‖ := by simp
  have he := (ContinuousMap.evalCLM (R := ℂ)
    (⟨y, hy⟩ : Metric.closedBall (0 : E) ‖y‖)).continuous.tendsto
      (0 : C(Metric.closedBall (0 : E) ‖y‖, ℂ))
  have hh := he.comp hc
  change Tendsto (fun n => schwartzBallConvolution ‖y‖ J (u n) ⟨y, hy⟩) atTop _ at hh
  have heq (n : ℕ) : schwartzBallConvolution ‖y‖ J (u n) ⟨y, hy⟩ =
      expandingPhysicalContinuous a k (L n) ha ha1 hk (hL n)
        (expandingSchwartzFilter (L n) J (f n)) y :=
    (expandingSchwartzFilter_ball a k (L n) ‖y‖ ha ha1 hk (hL n) J (f n) ⟨y, hy⟩).symm
  simpa only [heq, map_zero] using hh

theorem tendsto_expandingSchwartzFilter_weightedL2 (J : 𝓢(E, ℂ))
    (V : E → ℂ) (hV : MemLp V 2 volume) :
    Tendsto (fun n => ∫ y : E, ‖V y *
      expandingPhysicalContinuous a k (L n) ha ha1 hk (hL n)
        (expandingSchwartzFilter (L n) J (f n)) y‖ ^ 2) atTop (𝓝 0) := by
  let C := expandingEmbeddingBound a k * (∫ z : E, ‖J z‖)
  have hC : 0 ≤ C := mul_nonneg (by unfold expandingEmbeddingBound; positivity)
    (integral_nonneg (fun _ => norm_nonneg _))
  apply tendsto_weightedL2_of_pointwise_zero (C * M) V hV
    (fun n => expandingPhysicalContinuous a k (L n) ha ha1 hk (hL n)
      (expandingSchwartzFilter (L n) J (f n))) ?_
    (tendsto_expandingSchwartzFilter_pointwise_zero a k M ha ha1 hk L hL f hf hlocal J)
  intro n y
  have hb := fourierBoundedMultiplier_norm_le (∫ z : E, ‖J z‖)
    (integral_nonneg (fun _ => norm_nonneg _))
    (fun m : frequencyLattice => radianFourierKernel J ((L n)⁻¹ • (m : E)))
    (fun _ => radianFourierKernel_norm_le_integral J _) (f n)
  calc
    _ ≤ expandingEmbeddingBound a k * ‖expandingSchwartzFilter (L n) J (f n)‖ :=
      expandingPhysicalContinuous_norm_le a k (L n) ha ha1 hk (hL n) _ y
    _ ≤ expandingEmbeddingBound a k * ((∫ z : E, ‖J z‖) * ‖f n‖) :=
      mul_le_mul_of_nonneg_left hb (by unfold expandingEmbeddingBound; positivity)
    _ = C * ‖f n‖ := (mul_assoc _ _ _).symm
    _ ≤ C * M := mul_le_mul_of_nonneg_left (hf n) hC

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingCompactFilterLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact physical multiplication after each fixed Schwartz filter -/

open Filter Topology MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable local instance expandingCompactFilterMeasure_rb0d109_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance expandingCompactFilterProbability_rb0d109_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem tendsto_expandingCompactPhysical_filter (a k M R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLinf : Tendsto L atTop atTop)
    (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M)
    (hlocal : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ R →
      ‖expandingTorusFunction a k (L n) (f n) (euclideanToTorus ((L n)⁻¹ • y))‖ < ε)
    (J K : 𝓢(E, ℂ)) (hK : ∀ y : E, R < ‖y‖ → K y = 0) :
    Tendsto (fun n => ‖torusPhysicalL2Value (L n)
      (expandingUnitTorusFunction a k (L n)
          (schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel K)) *
        expandingUnitTorusFunction a k (L n) (expandingSchwartzFilter (L n) J (f n)))‖)
      atTop (𝓝 0) := by
  have ht := tendsto_expandingSchwartzFilter_weightedL2 a k M ha ha1 hk L hL f hf hlocal J K (K.memLp 2)
  have he : ∀ᶠ n in atTop, ‖torusPhysicalL2Value (L n)
      (expandingUnitTorusFunction a k (L n)
          (schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel K)) *
        expandingUnitTorusFunction a k (L n) (expandingSchwartzFilter (L n) J (f n)))‖ ^ 2 =
      ∫ y : E, ‖K y * expandingPhysicalContinuous a k (L n) ha ha1 hk (hL n)
        (expandingSchwartzFilter (L n) J (f n)) y‖ ^ 2 := by
    filter_upwards [hLinf.eventually (eventually_ge_atTop R)] with n hn
    rw [torusPhysicalL2Value_norm_sq]
    simp only [ContinuousMap.mul_apply]
    apply expandingCompactWeight_integral a k (L n) R ha ha1 hk (hL n) _ K hK
    calc
      2 * R ≤ 2 * L n := mul_le_mul_of_nonneg_left hn (by norm_num)
      _ < 2 * Real.pi * L n := mul_lt_mul_of_pos_right
        (by linarith [Real.pi_gt_three] : (2 : ℝ) < 2 * Real.pi) (by linarith [hL n])
  have hs := ht.congr' (he.mono fun _ hn => hn.symm)
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPartialDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Partial Cartesian symbols and their compactly supported Schwartz derivatives -/

open Set
open scoped SchwartzMap LineDeriv

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousOrderedSymbol_add (N : ℕ) (j : Fin N → Fin 12) (ξ η : E) :
    homogeneousOrderedSymbol N j (ξ + η) =
      ∑ s : Finset (Fin N), homogeneousPartialSymbol N j s ξ *
        homogeneousPartialSymbol N j sᶜ η := by
  simp only [homogeneousOrderedSymbol, homogeneousPartialSymbol, PiLp.add_apply,
    Complex.ofReal_add, add_mul]
  exact Fintype.prod_add _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingProductDerivativeFormula
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact Cartesian product rule for the normalized Fourier energy -/

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingProduct_derivative_formula (a L : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hL : 1 ≤ L)
    (j : Fin N → Fin 12) (q f : FourierL2) (qs fs : Finset (Fin N) → FourierL2)
    (hq : ∀ s n, expandingFourierCoefficient a N L (qs s) n =
      homogeneousPartialSymbol N j s (L⁻¹ • (n : E)) * expandingFourierCoefficient a N L q n)
    (hf : ∀ s n, expandingFourierCoefficient a N L (fs s) n =
      homogeneousPartialSymbol N j sᶜ (L⁻¹ • (n : E)) * expandingFourierCoefficient a N L f n) :
    expandingOrderedFourierEnergy a L N hL j (expandingProduct a N L ha ha1 hN hL q f) =
      ∑ s : Finset (Fin N), expandingPhysicalMassVector a N L ha ha1 hN hL
        (expandingProduct a N L ha ha1 hN hL (qs s) (fs s)) := by
  classical
  ext n
  change _ = (lp.evalCLM ℂ (fun _ : frequencyLattice => ℂ) 2 n) _
  rw [map_sum, expandingOrderedFourierEnergy_physical]
  change _ = ∑ s : Finset (Fin N), (expandingPhysicalMassVector a N L ha ha1 hN hL
    (expandingProduct a N L ha ha1 hN hL (qs s) (fs s))) n
  simp only [expandingPhysicalMassVector_apply, Complex.real_smul,
    expandingProduct_coefficient]
  push_cast
  let D : ℂ := (2 * Real.pi * L) ^ (6 : ℕ)
  have hs (s : Finset (Fin N)) : HasSum (fun m : frequencyLattice =>
      D * (expandingFourierCoefficient a N L (qs s) m *
        expandingFourierCoefficient a N L (fs s) (n - m)))
      (D * expandingProductCoefficient a N L (qs s) (fs s) n) :=
    (summable_expandingProductTerms a N L ha ha1 hN hL (qs s) (fs s) n).hasSum.mul_left D
  have hsum := hasSum_sum (s := Finset.univ) (fun s _ => hs s)
  have he (m : frequencyLattice) :
      (∑ s : Finset (Fin N), D * (expandingFourierCoefficient a N L (qs s) m *
        expandingFourierCoefficient a N L (fs s) (n - m))) =
      (D * homogeneousOrderedSymbol N j (L⁻¹ • (n : E))) *
        (expandingFourierCoefficient a N L q m * expandingFourierCoefficient a N L f (n - m)) := by
    simp_rw [hq, hf]
    have harg : L⁻¹ • (m : E) + L⁻¹ • ((n - m : frequencyLattice) : E) = L⁻¹ • (n : E) := by
      rw [← smul_add]
      congr 1
      change (m : E) + ((n : E) - (m : E)) = (n : E)
      abel
    calc
      _ = (D * ∑ s : Finset (Fin N),
          homogeneousPartialSymbol N j s (L⁻¹ • (m : E)) *
            homogeneousPartialSymbol N j sᶜ (L⁻¹ • ((n - m : frequencyLattice) : E))) *
          (expandingFourierCoefficient a N L q m * expandingFourierCoefficient a N L f (n - m)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by rw [← homogeneousOrderedSymbol_add, harg]
  have hfun : (fun m : frequencyLattice => ∑ s : Finset (Fin N),
      D * (expandingFourierCoefficient a N L (qs s) m *
        expandingFourierCoefficient a N L (fs s) (n - m))) =
      (fun m => (D * homogeneousOrderedSymbol N j (L⁻¹ • (n : E))) *
        (expandingFourierCoefficient a N L q m * expandingFourierCoefficient a N L f (n - m))) :=
    funext he
  rw [hfun] at hsum
  exact ((summable_expandingProductTerms a N L ha ha1 hN hL q f n).hasSum.mul_left
    (D * homogeneousOrderedSymbol N j (L⁻¹ • (n : E)))).unique hsum

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPartialKernel
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Concrete partial-derivative kernels for the finite product formula -/

open Set
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartzPartialDerivative_fourier (N : ℕ) (j : Fin N → Fin 12)
    (s : Finset (Fin N)) (K : 𝓢(E, ℂ)) (ξ : E) :
    radianFourierKernel (schwartzPartialDerivative N j s K) ξ =
      homogeneousPartialSymbol N j s ξ * radianFourierKernel K ξ :=
  (Classical.choose_spec (exists_schwartzPartialDerivative N j s K)).1 ξ

theorem schwartzPartialDerivative_support (N : ℕ) (j : Fin N → Fin 12)
    (s : Finset (Fin N)) (K : 𝓢(E, ℂ)) :
    tsupport (schwartzPartialDerivative N j s K : E → ℂ) ⊆ tsupport (K : E → ℂ) :=
  (Classical.choose_spec (exists_schwartzPartialDerivative N j s K)).2

theorem schwartzPartialDerivative_zero (N : ℕ) (j : Fin N → Fin 12)
    (s : Finset (Fin N)) (K : 𝓢(E, ℂ)) (R : ℝ)
    (hK : ∀ x : E, R < ‖x‖ → K x = 0) (x : E) (hx : R < ‖x‖) :
    schwartzPartialDerivative N j s K x = 0 := by
  have hball : tsupport (K : E → ℂ) ⊆ Metric.closedBall (0 : E) R := by
    apply closure_minimal ?_ Metric.isClosed_closedBall
    intro y hy
    have hh : ‖y‖ ≤ R := le_of_not_gt (fun h => hy (hK y h))
    simpa only [Metric.mem_closedBall, dist_zero_right] using hh
  by_contra hn
  have hb := hball (schwartzPartialDerivative_support N j s K (subset_closure hn))
  exact (not_le_of_gt hx) (by simpa only [Metric.mem_closedBall, dist_zero_right] using hb)

theorem partialFilterKernel_fourier (R : ℝ) (hR : 0 < R) (N : ℕ)
    (j : Fin N → Fin 12) (s : Finset (Fin N)) (ξ : E) :
    radianFourierKernel (partialFilterKernel R hR N j s) ξ =
      homogeneousPartialSymbol N j s ξ * smoothFrequencyCutoff R hR ξ := by
  rw [partialFilterKernel, schwartzPartialDerivative_fourier, radianFourierKernel_inverseKernel]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingSampleDerivativeFormula
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The product rule for the actual sampled coefficient and smooth cutoff -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingSample_low_derivative_formula (a L R : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hL : 1 ≤ L) (hR : 0 < R)
    (j : Fin N → Fin 12) (K : 𝓢(E, ℂ)) (f : FourierL2) :
    expandingOrderedFourierEnergy a L N hL j
      (expandingProduct a N L ha ha1 hN hL
        (schwartzTorusSample a N L ha1 hN hL (radianFourierKernel K)) (expandingSmoothLow L R hR f)) =
      ∑ s : Finset (Fin N), expandingPhysicalMassVector a N L ha ha1 hN hL
        (expandingProduct a N L ha ha1 hN hL
          (schwartzTorusSample a N L ha1 hN hL
            (radianFourierKernel (schwartzPartialDerivative N j s K)))
          (expandingSchwartzFilter L (partialFilterKernel R hR N j sᶜ) f)) := by
  apply expandingProduct_derivative_formula a L N ha ha1 hN hL j
  · intro s n
    rw [schwartzTorusSample_coefficient, schwartzTorusSample_coefficient]
    simp only [schwartzLatticeCoefficient, schwartzPartialDerivative_fourier]
    ring
  · intro s n
    simp only [expandingFourierCoefficient, expandingSchwartzFilter_apply,
      expandingSmoothLow_apply, partialFilterKernel_fourier]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingCompactDerivativeLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Low-frequency derivative compactness for the actual sampled product -/

open Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem tendsto_expandingSample_low_derivative (a M R S : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hS : 0 < S)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLinf : Tendsto L atTop atTop)
    (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M)
    (hlocal : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ R →
      ‖expandingTorusFunction a N (L n) (f n) (euclideanToTorus ((L n)⁻¹ • y))‖ < ε)
    (K : 𝓢(E, ℂ)) (hK : ∀ y : E, R < ‖y‖ → K y = 0) (j : Fin N → Fin 12) :
    Tendsto (fun n => expandingOrderedFourierEnergy a (L n) N (hL n) j
      (expandingProduct a N (L n) ha ha1 hN (hL n)
        (schwartzTorusSample a N (L n) ha1 hN (hL n) (radianFourierKernel K))
        (expandingSmoothLow (L n) S hS (f n)))) atTop (𝓝 0) := by
  let G := fun s : Finset (Fin N) => schwartzPartialDerivative N j s K
  let Q := fun n (s : Finset (Fin N)) =>
    schwartzTorusSample a N (L n) ha1 hN (hL n) (radianFourierKernel (G s))
  let F := fun n (s : Finset (Fin N)) =>
    expandingSchwartzFilter (L n) (partialFilterKernel S hS N j sᶜ) (f n)
  let V := fun n (s : Finset (Fin N)) => expandingPhysicalMassVector a N (L n) ha ha1 hN (hL n)
    (expandingProduct a N (L n) ha ha1 hN (hL n) (Q n s) (F n s))
  have hv (s : Finset (Fin N)) : Tendsto (fun n => V n s) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have ht := tendsto_expandingCompactPhysical_filter a N M R ha ha1 hN L hL hLinf f hf hlocal
      (partialFilterKernel S hS N j sᶜ) (G s) (schwartzPartialDerivative_zero N j s K R hK)
    have he (n : ℕ) : ‖V n s‖ = ‖torusPhysicalL2Value (L n)
        (expandingUnitTorusFunction a N (L n) (Q n s) *
          expandingUnitTorusFunction a N (L n) (F n s))‖ := by
      rw [← LinearIsometryEquiv.norm_map torusFourierIsometry (V n s)]
      dsimp only [V]
      rw [expandingPhysicalMassVector_isometry, expandingUnitTorusFunction_product]
    change Tendsto (fun n => ‖torusPhysicalL2Value (L n)
      (expandingUnitTorusFunction a N (L n) (Q n s) *
        expandingUnitTorusFunction a N (L n) (F n s))‖) atTop (𝓝 0) at ht
    simpa only [he] using ht
  have hs := tendsto_finsetSum Finset.univ (fun s _ => hv s)
  have he (n : ℕ) : expandingOrderedFourierEnergy a (L n) N (hL n) j
      (expandingProduct a N (L n) ha ha1 hN (hL n)
        (schwartzTorusSample a N (L n) ha1 hN (hL n) (radianFourierKernel K))
        (expandingSmoothLow (L n) S hS (f n))) = ∑ s : Finset (Fin N), V n s :=
    expandingSample_low_derivative_formula a (L n) S N ha ha1 hN (hL n) hS j K (f n)
  simp_rw [← he] at hs
  simpa only [Finset.sum_const_zero] using hs

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFilteredPhysicalEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical realization of a filtered ordered derivative -/

open MeasureTheory

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)
attribute [local instance] OAI.DefocusingNLS.filteredPhysicalEnergyMeasure
local instance filteredPhysicalEnergyProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem expandingOrderedFourierEnergy_smoothLow (a L R : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hL : 1 ≤ L) (hR : 0 < R)
    (j : Fin N → Fin 12) (f : FourierL2) :
    expandingOrderedFourierEnergy a L N hL j (expandingSmoothLow L R hR f) =
      expandingPhysicalMassVector a N L ha ha1 hN hL
        (expandingSmoothDerivative L R hR N j f) := by
  ext n
  rw [expandingOrderedFourierEnergy_physical, expandingPhysicalMassVector_apply]
  simp only [expandingFourierCoefficient, expandingSmoothLow_apply,
    expandingSmoothDerivative_apply, Complex.real_smul]
  push_cast
  ring

theorem expandingOrderedPhysicalEnergy_smoothLow (a L R : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hL : 1 ≤ L) (hR : 0 < R)
    (j : Fin N → Fin 12) (f : FourierL2) :
    expandingOrderedPhysicalEnergy a L N hL j (expandingSmoothLow L R hR f) =
      torusPhysicalL2Value L (expandingUnitTorusFunction a N L
        (expandingSmoothDerivative L R hR N j f)) := by
  change torusFourierIsometry (expandingOrderedFourierEnergy a L N hL j
    (expandingSmoothLow L R hR f)) = _
  rw [expandingOrderedFourierEnergy_smoothLow a L R N ha ha1 hN hL hR,
    expandingPhysicalMassVector_isometry]

theorem torusL2Product_physical (L : ℝ) (V f : C(T, ℂ)) :
    torusL2Product V (torusPhysicalL2Value L f) = torusPhysicalL2Value L (V * f) := by
  have hs := ((torusL2Product V).restrictScalars ℝ).map_smul
    ((2 * Real.pi * L) ^ 6) (f.toLp 2 volume ℂ)
  change torusL2Product V ((2 * Real.pi * L) ^ 6 • f.toLp 2 volume ℂ) =
    (2 * Real.pi * L) ^ 6 • torusL2Product V (f.toLp 2 volume ℂ) at hs
  rw [torusPhysicalL2Value, hs, torusL2Product_continuous]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingCompactLowCommutator
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compactness of the actual low-frequency product commutator -/

open Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem tendsto_expandingSample_low_commutator (a M R S : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hS : 0 < S)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLinf : Tendsto L atTop atTop)
    (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M)
    (hlocal : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ R →
      ‖expandingTorusFunction a N (L n) (f n) (euclideanToTorus ((L n)⁻¹ • y))‖ < ε)
    (K : 𝓢(E, ℂ)) (hK : ∀ y : E, R < ‖y‖ → K y = 0) (j : Fin N → Fin 12) :
    Tendsto (fun n => expandingProductCommutator a (L n) N ha ha1 hN (hL n) j
      (schwartzTorusSample a N (L n) ha1 hN (hL n) (radianFourierKernel K))
      (expandingSmoothLow (L n) S hS (f n))) atTop (𝓝 0) := by
  let q := fun n => schwartzTorusSample a N (L n) ha1 hN (hL n) (radianFourierKernel K)
  let u := fun n => expandingSmoothLow (L n) S hS (f n)
  have hfirst := tendsto_expandingSample_low_derivative a M R S N ha ha1 hN hS
    L hL hLinf f hf hlocal K hK j
  have hfirst' := (torusFourierIsometry.continuous.tendsto 0).comp hfirst
  have hsecond := tendsto_expandingCompactPhysical_derivative a N M R S ha ha1 hN hS
    N j L hL hLinf f hf hlocal K hK
  rw [← tendsto_zero_iff_norm_tendsto_zero] at hsecond
  have he (n : ℕ) : torusFourierIsometry
      (expandingProductCommutator a (L n) N ha ha1 hN (hL n) j (q n) (u n)) =
      torusFourierIsometry (expandingOrderedFourierEnergy a (L n) N (hL n) j
        (expandingProduct a N (L n) ha ha1 hN (hL n) (q n) (u n))) -
      torusPhysicalL2Value (L n) (expandingUnitTorusFunction a N (L n) (q n) *
        expandingUnitTorusFunction a N (L n) (expandingSmoothDerivative (L n) S hS N j (f n))) := by
    rw [torusProductCommutator_physical]
    dsimp only [u]
    rw [expandingOrderedPhysicalEnergy_smoothLow a (L n) S N ha ha1 hN (hL n) hS,
      torusL2Product_physical]
    rfl
  have ht := hfirst'.sub hsecond
  simp only [map_zero, sub_zero] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  change Tendsto (fun n => torusFourierIsometry
    (expandingOrderedFourierEnergy a (L n) N (hL n) j
      (expandingProduct a N (L n) ha ha1 hN (hL n) (q n) (u n))) -
      torusPhysicalL2Value (L n) (expandingUnitTorusFunction a N (L n) (q n) *
        expandingUnitTorusFunction a N (L n) (expandingSmoothDerivative (L n) S hS N j (f n))))
    atTop (𝓝 0) at ht
  simp_rw [← he] at ht
  simpa only [LinearIsometryEquiv.norm_map, norm_zero] using ht.norm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingProductSmoothRemainder
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The product commutator remainder after smooth frequency cutoff -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem exists_expandingProductCommutator_smooth_remainder (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < ((N + 1 : ℕ) : ℝ)) (K : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L R : ℝ) (hL : 1 ≤ L) (hR : 1 ≤ R),
      let q := schwartzTorusSample a (N + 1 : ℕ) L ha1 hN hL K
      ∀ (f : FourierL2) (j : Fin (N + 1) → Fin 12),
      ‖expandingProductCommutator a L (N + 1) ha ha1 hN hL j q f -
        expandingProductCommutator a L (N + 1) ha ha1 hN hL j q
          (expandingSmoothLow L R (by linarith) f)‖ ≤ (C / R) * ‖f‖ := by
  obtain ⟨C, hC, hc⟩ := exists_schwartzProductCommutator_high_bound a N ha ha1 hN K
  refine ⟨C, hC, ?_⟩
  intro L R hL hR q f j
  have hp : 0 < R := by linarith
  have hh := hc L R hL hR j (expandingSmoothHigh L R hp f)
    (expandingSmoothHigh_low_zero L R (by linarith) hp f)
  dsimp only at hh
  rw [← torusProductCommutator_physical, LinearIsometryEquiv.norm_map] at hh
  have he : f = expandingSmoothLow L R hp f + expandingSmoothHigh L R hp f := by
    change f = expandingSmoothLow L R hp f + (f - expandingSmoothLow L R hp f)
    abel
  have hmap := congrArg (expandingProductCommutator a L (N + 1) ha ha1 hN hL j q) he
  rw [expandingProductCommutator_add] at hmap
  rw [hmap, add_sub_cancel_left]
  exact hh.trans (mul_le_mul_of_nonneg_left (expandingSmoothHigh_norm_le L R hp f)
    (div_nonneg hC (by linarith)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingCompactCommutator
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Strong compactness of sampled compact-coefficient commutators -/

open Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem tendsto_expandingSample_commutator (a M R : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < ((N + 1 : ℕ) : ℝ))
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLinf : Tendsto L atTop atTop)
    (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M)
    (hlocal : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ R →
      ‖expandingTorusFunction a (N + 1 : ℕ) (L n) (f n)
        (euclideanToTorus ((L n)⁻¹ • y))‖ < ε)
    (K : 𝓢(E, ℂ)) (hK : ∀ y : E, R < ‖y‖ → K y = 0)
    (j : Fin (N + 1) → Fin 12) :
    Tendsto (fun n => expandingProductCommutator a (L n) (N + 1) ha ha1 hN (hL n) j
      (schwartzTorusSample a (N + 1 : ℕ) (L n) ha1 hN (hL n) (radianFourierKernel K)) (f n))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hc⟩ := exists_expandingProductCommutator_smooth_remainder a N ha ha1 hN
    (radianFourierKernel K)
  have hM : 0 ≤ M := (norm_nonneg (f 0)).trans (hf 0)
  let q := fun n => schwartzTorusSample a (N + 1 : ℕ) (L n) ha1 hN (hL n) (radianFourierKernel K)
  apply tendsto_zero_of_uniform_cutoff
    (fun n => expandingProductCommutator a (L n) (N + 1) ha ha1 hN (hL n) j (q n) (f n))
    (fun S hS n => expandingProductCommutator a (L n) (N + 1) ha ha1 hN (hL n) j (q n)
      (expandingSmoothLow (L n) S (by linarith) (f n))) (C * M) (mul_nonneg hC hM)
  · intro S hS
    exact tendsto_expandingSample_low_commutator a M R S (N + 1) ha ha1 hN (by linarith)
      L hL hLinf f hf hlocal K hK j
  · intro S hS n
    calc
      _ ≤ (C / S) * ‖f n‖ := hc (L n) S (hL n) hS (f n) j
      _ ≤ (C / S) * M := mul_le_mul_of_nonneg_left (hf n) (div_nonneg hC (by linarith))
      _ = (C * M) / S := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingCompactMassLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact physical mass of an unfiltered locally vanishing sequence -/

open Filter Topology MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable local instance compactMassLimitMeasure_rb0d109_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance compactMassLimitProbability_rb0d109_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem tendsto_expandingSample_product_mass (a k M R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLinf : Tendsto L atTop atTop)
    (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M)
    (hlocal : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ R →
      ‖expandingTorusFunction a k (L n) (f n) (euclideanToTorus ((L n)⁻¹ • y))‖ < ε)
    (K : 𝓢(E, ℂ)) (hK : ∀ y : E, R < ‖y‖ → K y = 0) :
    Tendsto (fun n => ‖expandingPhysicalMassVector a k (L n) ha ha1 hk (hL n)
      (expandingProduct a k (L n) ha ha1 hk (hL n)
        (schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel K)) (f n))‖)
      atTop (𝓝 0) := by
  have hb (n : ℕ) (y : E) :
      ‖expandingPhysicalContinuous a k (L n) ha ha1 hk (hL n) (f n) y‖ ≤
        expandingEmbeddingBound a k * M :=
    (expandingPhysicalContinuous_norm_le a k (L n) ha ha1 hk (hL n) (f n) y).trans
      (mul_le_mul_of_nonneg_left (hf n) (by unfold expandingEmbeddingBound; positivity))
  have ht := tendsto_weightedL2_of_locally_uniform_zero (expandingEmbeddingBound a k * M)
    K (K.memLp 2) (fun n => expandingPhysicalContinuous a k (L n) ha ha1 hk (hL n) (f n)) hb (by simpa only [expandingPhysicalContinuous_apply] using hlocal)
  have he : ∀ᶠ n in atTop, ‖expandingPhysicalMassVector a k (L n) ha ha1 hk (hL n)
      (expandingProduct a k (L n) ha ha1 hk (hL n)
        (schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel K)) (f n))‖ ^ 2 =
      ∫ y : E, ‖K y * expandingPhysicalContinuous a k (L n) ha ha1 hk (hL n) (f n) y‖ ^ 2 := by
    filter_upwards [hLinf.eventually (eventually_ge_atTop R)] with n hn
    rw [← LinearIsometryEquiv.norm_map torusFourierIsometry,
      expandingPhysicalMassVector_isometry, expandingUnitTorusFunction_product,
      torusPhysicalL2Value_norm_sq]
    simp only [ContinuousMap.mul_apply]
    apply expandingCompactWeight_integral a k (L n) R ha ha1 hk (hL n) _ K hK
    calc
      2 * R ≤ 2 * L n := mul_le_mul_of_nonneg_left hn (by norm_num)
      _ < 2 * Real.pi * L n := mul_lt_mul_of_pos_right
        (by linarith [Real.pi_gt_three] : (2 : ℝ) < 2 * Real.pi) (by linarith [hL n])
  have hs := ht.congr' (he.mono fun _ hn => hn.symm)
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingMassDerivativeEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact expanding norm is controlled by physical mass and top derivatives -/

open scoped ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingPhysicalMassVector_coordinate_sq (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) (n : frequencyLattice) :
    ‖expandingPhysicalMassVector a k L ha ha1 hk hL f n‖ ^ 2 =
      (2 * Real.pi * L) ^ 12 * ‖expandingFourierCoefficient a k L f n‖ ^ 2 := by
  rw [expandingPhysicalMassVector_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← pow_mul]

theorem expandingOrderedFourierEnergy_coordinate_sq_sum (a L : ℝ) (N : ℕ)
    (hL : 1 ≤ L) (f : FourierL2) (n : frequencyLattice) :
    (∑ j : Fin N → Fin 12, ‖expandingOrderedFourierEnergy a L N hL j f n‖ ^ 2) =
      (2 * Real.pi * L) ^ 12 * (‖n‖ / L) ^ (2 * N) *
        ‖expandingFourierCoefficient a N L f n‖ ^ 2 := by
  have hn : ‖L⁻¹ • (n : E)‖ = ‖n‖ / L := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < L⁻¹), Submodule.norm_coe]
    ring
  have he (j : Fin N → Fin 12) : ‖expandingOrderedFourierEnergy a L N hL j f n‖ ^ 2 =
      (2 * Real.pi * L) ^ 12 * ‖homogeneousOrderedSymbol N j (L⁻¹ • (n : E))‖ ^ 2 *
        ‖expandingFourierCoefficient a N L f n‖ ^ 2 := by
    rw [expandingOrderedFourierEnergy_physical]
    simp only [norm_mul, mul_pow, Complex.norm_ofNat, Complex.norm_real, Complex.norm_pow,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos (show 0 < L by linarith)]
    ring
  simp_rw [he]
  rw [← Finset.sum_mul, ← Finset.mul_sum, homogeneousOrderedSymbol_sq_sum, hn]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingLowPhysicalEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact physical Fourier weight of the lower energy component -/

namespace DefocusingNLS

theorem expandingNorm_coordinate_physical (a L : ℝ) (N : ℕ) (hL : 1 ≤ L)
    (f : FourierL2) (n : frequencyLattice) :
    ‖f n‖ ^ 2 = (2 * Real.pi * L) ^ 12 *
      ((L ^ (-2 : ℝ) + (‖n‖ / L) ^ 2) ^ (6 - a) + (‖n‖ / L) ^ (2 * N)) *
        ‖expandingFourierCoefficient a N L f n‖ ^ 2 := by
  have hw : expandingSobolevWeight a N L n ^ 2 = (2 * Real.pi * L) ^ 12 *
      ((L ^ (-2 : ℝ) + (‖n‖ / L) ^ 2) ^ (6 - a) + (‖n‖ / L) ^ (2 * N)) := by
    rw [expandingSobolevWeight_sq a N L hL, ← expandingSobolevWeightSq_original a N L hL]
    congr 2
    rw [show (2 : ℝ) * (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  have hf := congrArg (fun z : ℂ => ‖z‖ ^ 2) (weight_mul_expandingFourierCoefficient a N L hL f n)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow] at hf
  rw [← hf, hw]

theorem expandingEnergy_coordinate_split (a L : ℝ) (N : ℕ) (hL : 1 ≤ L)
    (f : FourierL2) (n : frequencyLattice) :
    ‖expandingLowEnergy a N L hL f n‖ ^ 2 +
      (∑ j : Fin N → Fin 12, ‖expandingOrderedFourierEnergy a L N hL j f n‖ ^ 2) = ‖f n‖ ^ 2 := by
  have hlo : ‖expandingLowEnergy a N L hL f n‖ ^ 2 =
      expandingLowFraction a N L n * ‖f n‖ ^ 2 := by
    rw [expandingLowEnergy, fourierEnergyComponent_apply, norm_mul, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (expandingLowFraction_bounds a N L hL n).1]
  have hhi : (∑ j : Fin N → Fin 12, ‖expandingOrderedFourierEnergy a L N hL j f n‖ ^ 2) =
      (1 - expandingLowFraction a N L n) * ‖f n‖ ^ 2 := by
    simp only [expandingOrderedFourierEnergy_apply, norm_mul, mul_pow]
    rw [← Finset.sum_mul, expandingOrderedMultiplier_sq_sum a L N hL n]
  rw [hlo, hhi]
  ring

theorem expandingLowEnergy_coordinate_physical (a L : ℝ) (N : ℕ) (hL : 1 ≤ L)
    (f : FourierL2) (n : frequencyLattice) :
    ‖expandingLowEnergy a N L hL f n‖ ^ 2 = (2 * Real.pi * L) ^ 12 *
      (L ^ (-2 : ℝ) + (‖n‖ / L) ^ 2) ^ (6 - a) *
        ‖expandingFourierCoefficient a N L f n‖ ^ 2 := by
  have he := expandingEnergy_coordinate_split a L N hL f n
  rw [expandingOrderedFourierEnergy_coordinate_sq_sum a L N hL f n,
    expandingNorm_coordinate_physical a L N hL f n] at he
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingLowInterpolation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothDerivative_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform lower-energy interpolation on every expanding torus -/

open scoped ENNReal

namespace DefocusingNLS

theorem expandingLowEnergy_interpolation (a ε : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (f : FourierL2),
      ‖expandingLowEnergy a N L hL f‖ ^ 2 ≤ ε * ‖f‖ ^ 2 +
        C * ‖expandingPhysicalMassVector a N L ha ha1 hN hL f‖ ^ 2 := by
  obtain ⟨C, hC, hc⟩ := lowBesselWeight_interpolation a N ε ha ha1 hN hε
  refine ⟨C, hC, ?_⟩
  intro L hL f
  have hcoord (n : frequencyLattice) : ‖expandingLowEnergy a N L hL f n‖ ^ 2 ≤
      ε * ‖f n‖ ^ 2 + C * ‖expandingPhysicalMassVector a N L ha ha1 hN hL f n‖ ^ 2 := by
    have hw := hc (L ^ (-2 : ℝ)) (‖n‖ / L) (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num))
      (div_nonneg (norm_nonneg _) (by linarith))
    rw [show (2 : ℝ) * (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast] at hw
    rw [expandingLowEnergy_coordinate_physical a L N hL f n,
      expandingNorm_coordinate_physical a L N hL f n,
      expandingPhysicalMassVector_coordinate_sq a N L ha ha1 hN hL f n]
    have hA : 0 ≤ (L ^ (-2 : ℝ) + (‖n‖ / L) ^ 2) ^ (6 - a) := by positivity
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
      (show 0 ≤ (2 * Real.pi * L) ^ 12 by positivity))
      (sq_nonneg ‖expandingFourierCoefficient a N L f n‖)
    nlinarith [mul_nonneg hε.le (mul_nonneg
      (mul_nonneg (show 0 ≤ (2 * Real.pi * L) ^ 12 by positivity) hA)
      (sq_nonneg ‖expandingFourierCoefficient a N L f n‖))]
  have hs (g : FourierL2) : HasSum (fun n : frequencyLattice => ‖g n‖ ^ 2) (‖g‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.hasSum_norm (p := 2) (by norm_num) g
  exact hasSum_le hcoord (hs _) (((hs f).mul_left ε).add
    ((hs (expandingPhysicalMassVector a N L ha ha1 hN hL f)).mul_left C))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingLowMassLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothDerivative_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Vanishing lower energy from bounded Sobolev norm and vanishing mass -/

open Filter Topology

namespace DefocusingNLS

theorem expandingLowEnergy_norm_le (a k L : ℝ) (hL : 1 ≤ L) (f : FourierL2) :
    ‖expandingLowEnergy a k L hL f‖ ≤ ‖f‖ := by
  have he := expandingEnergy_norm_sq a k L hL f
  nlinarith [sq_nonneg ‖expandingHighEnergy a k L hL f‖, norm_nonneg f,
    norm_nonneg (expandingLowEnergy a k L hL f)]

theorem tendsto_expandingLowEnergy_of_mass (a M : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ))
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M)
    (hmass : Tendsto (fun n => ‖expandingPhysicalMassVector a N (L n) ha ha1 hN (hL n) (f n)‖)
      atTop (𝓝 0)) :
    Tendsto (fun n => expandingLowEnergy a N (L n) (hL n) (f n)) atTop (𝓝 0) := by
  have hM : 0 ≤ M := (norm_nonneg (f 0)).trans (hf 0)
  have hs : Tendsto (fun n => ‖expandingLowEnergy a N (L n) (hL n) (f n)‖ ^ 2)
      atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro r hr
      exact Eventually.of_forall (fun n => hr.trans_le (sq_nonneg _))
    · intro ε hε
      let δ := ε / (2 * (M ^ 2 + 1))
      have hδ : 0 < δ := by dsimp [δ] <;> positivity
      obtain ⟨C, _, hc⟩ := expandingLowEnergy_interpolation a δ N ha ha1 hN hδ
      have hz : Tendsto (fun n => C *
          ‖expandingPhysicalMassVector a N (L n) ha ha1 hN (hL n) (f n)‖ ^ 2) atTop (𝓝 0) := by
        simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using (hmass.pow 2).const_mul C
      have he := hz.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))
      have hδM : δ * M ^ 2 ≤ ε / 2 := by
        have hi : δ * (2 * (M ^ 2 + 1)) = ε := div_mul_cancel₀ _ (by positivity)
        nlinarith [hδ.le]
      filter_upwards [he] with n hn
      have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hf n) 2) hδ.le
      have hi := hc (L n) (hL n) (f n)
      linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingCompactLowProduct
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact lower-order product for the actual unfiltered field -/

open Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem tendsto_expandingSample_lowEnergy_product (a M R : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ))
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLinf : Tendsto L atTop atTop)
    (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M)
    (hlocal : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ R →
      ‖expandingTorusFunction a N (L n) (f n) (euclideanToTorus ((L n)⁻¹ • y))‖ < ε)
    (K : 𝓢(E, ℂ)) (hK : ∀ y : E, R < ‖y‖ → K y = 0) :
    Tendsto (fun n => expandingLowEnergy a N (L n) (hL n)
      (expandingProduct a N (L n) ha ha1 hN (hL n)
        (schwartzTorusSample a N (L n) ha1 hN (hL n) (radianFourierKernel K)) (f n)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hc⟩ := exists_schwartzTorusSample_norm_bound a N ha1 hN (radianFourierKernel K)
  let A : ℝ := 2 * Real.sqrt (4 ^ (N : ℝ)) * expandingEmbeddingBound a N
  have hA : 0 ≤ A := by dsimp [A]; unfold expandingEmbeddingBound; positivity
  let g := fun n => expandingProduct a N (L n) ha ha1 hN (hL n)
    (schwartzTorusSample a N (L n) ha1 hN (hL n) (radianFourierKernel K)) (f n)
  have hg (n : ℕ) : ‖g n‖ ≤ A * C * M :=
    (expandingProduct_norm_le a N (L n) ha ha1 hN (hL n) _ _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hc (L n) (hL n)) hA)
        (hf n) (norm_nonneg _) (mul_nonneg hA hC))
  exact tendsto_expandingLowEnergy_of_mass a (A * C * M) N ha ha1 hN L hL g hg
    (tendsto_expandingSample_product_mass a N M R ha ha1 hN L hL hLinf f hf hlocal K hK)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingCoefficientCompactness
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact action for coefficients approximated by fixed compact profiles -/

open Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem tendsto_expandingApproximate_commutator (a M : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < ((N + 1 : ℕ) : ℝ))
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLinf : Tendsto L atTop atTop)
    (q : ℕ → FourierL2) (hq : ExpandingCompactApproximation a (N + 1 : ℕ) ha1 hN L hL q)
    (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M)
    (hlocal : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ R →
      ‖expandingTorusFunction a (N + 1 : ℕ) (L n) (f n)
        (euclideanToTorus ((L n)⁻¹ • y))‖ < ε)
    (j : Fin (N + 1) → Fin 12) :
    Tendsto (fun n => expandingProductCommutator a (L n) (N + 1) ha ha1 hN (hL n) j (q n) (f n))
      atTop (𝓝 0) := by
  let C : ℝ := (2 * Real.sqrt (4 ^ ((N + 1 : ℕ) : ℝ)) + 1) * expandingEmbeddingBound a (N + 1 : ℕ)
  have hC : 0 ≤ C := by dsimp [C]; unfold expandingEmbeddingBound; positivity
  have hM : 0 ≤ M := (norm_nonneg (f 0)).trans (hf 0)
  apply tendsto_zero_of_null_approximations
  intro ε hε
  let δ := ε / (C * M + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨R, K, hK, herr⟩ := hq δ hδ
  refine ⟨fun n => expandingProductCommutator a (L n) (N + 1) ha ha1 hN (hL n) j
    (schwartzTorusSample a (N + 1 : ℕ) (L n) ha1 hN (hL n) (radianFourierKernel K)) (f n),
    tendsto_expandingSample_commutator a M R N ha ha1 hN L hL hLinf f hf hlocal K hK j, ?_⟩
  have hδbound : C * δ * M ≤ ε := by
    have he : δ * (C * M + 1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [hδ.le]
  filter_upwards [herr] with n hn
  exact (expandingProductCommutator_coefficient_difference a (L n) (N + 1) ha ha1 hN (hL n)
    j (q n) _ (f n)).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left hn.le hC) (hf n) (norm_nonneg _)
      (mul_nonneg hC hδ.le)).trans hδbound)

theorem tendsto_expandingApproximate_lowEnergy_product (a M : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ))
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLinf : Tendsto L atTop atTop)
    (q : ℕ → FourierL2) (hq : ExpandingCompactApproximation a N ha1 hN L hL q)
    (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M)
    (hlocal : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ R →
      ‖expandingTorusFunction a N (L n) (f n) (euclideanToTorus ((L n)⁻¹ • y))‖ < ε) :
    Tendsto (fun n => expandingLowEnergy a N (L n) (hL n)
      (expandingProduct a N (L n) ha ha1 hN (hL n) (q n) (f n))) atTop (𝓝 0) := by
  let C : ℝ := 2 * Real.sqrt (4 ^ (N : ℝ)) * expandingEmbeddingBound a N
  have hC : 0 ≤ C := by dsimp [C]; unfold expandingEmbeddingBound; positivity
  have hM : 0 ≤ M := (norm_nonneg (f 0)).trans (hf 0)
  apply tendsto_zero_of_null_approximations
  intro ε hε
  let δ := ε / (C * M + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨R, K, hK, herr⟩ := hq δ hδ
  let r := fun n => schwartzTorusSample a N (L n) ha1 hN (hL n) (radianFourierKernel K)
  refine ⟨fun n => expandingLowEnergy a N (L n) (hL n)
    (expandingProduct a N (L n) ha ha1 hN (hL n) (r n) (f n)),
    tendsto_expandingSample_lowEnergy_product a M R N ha ha1 hN L hL hLinf f hf hlocal K hK, ?_⟩
  have hδbound : C * δ * M ≤ ε := by
    have he : δ * (C * M + 1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [hδ.le]
  filter_upwards [herr] with n hn
  have he : expandingProduct a N (L n) ha ha1 hN (hL n) (q n) (f n) -
      expandingProduct a N (L n) ha ha1 hN (hL n) (r n) (f n) =
      expandingProduct a N (L n) ha ha1 hN (hL n) (q n - r n) (f n) := by
    exact (congrArg (fun B : FourierL2 →L[ℂ] FourierL2 => B (f n))
      ((expandingBilinearProduct a N (L n) ha ha1 hN (hL n)).map_sub (q n) (r n))).symm
  rw [← map_sub, he]
  exact (expandingLowEnergy_norm_le a N (L n) (hL n) _).trans
    ((expandingProduct_norm_le a N (L n) ha ha1 hN (hL n) _ _).trans
      ((mul_le_mul (mul_le_mul_of_nonneg_left hn.le hC) (hf n) (norm_nonneg _)
        (mul_nonneg hC hδ.le)).trans hδbound))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzNonlinearPeriodization
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Odd-power nonlinearity commutes with the cutoff periodization

The support radius is at most twice the scale, whereas distinct lattice
translates are separated by at least `2π` times the scale.
-/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem cutoff_periodization_disjoint (L : ℝ) (hL : 0 < L) (ψ : E → ℂ)
    (hψ : ∀ x : E, 2 * L < ‖x‖ → ψ x = 0) (y : E)
    (n m : frequencyLattice) (hnm : n ≠ m) :
    ψ (y + (2 * Real.pi * L) • (n : E)) = 0 ∨
      ψ (y + (2 * Real.pi * L) • (m : E)) = 0 := by
  by_contra! hne
  have hn : ‖y + (2 * Real.pi * L) • (n : E)‖ ≤ 2 * L := by
    by_contra h
    exact hne.1 (hψ _ (lt_of_not_ge h))
  have hm : ‖y + (2 * Real.pi * L) • (m : E)‖ ≤ 2 * L := by
    by_contra h
    exact hne.2 (hψ _ (lt_of_not_ge h))
  have hd : 1 ≤ ‖n - m‖ := one_le_norm_frequencyLattice (sub_ne_zero.mpr hnm)
  have hp : 0 < 2 * Real.pi * L := by positivity
  have hlarge : 2 * Real.pi * L ≤ ‖(2 * Real.pi * L) • ((n - m : frequencyLattice) : E)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, Submodule.norm_coe]
    exact le_mul_of_one_le_right hp.le hd
  have he : (2 * Real.pi * L) • ((n - m : frequencyLattice) : E) =
      (y + (2 * Real.pi * L) • (n : E)) -
        (y + (2 * Real.pi * L) • (m : E)) := by
    simp only [Submodule.coe_sub, smul_sub]
    abel
  rw [he] at hlarge
  have hsmall := norm_sub_le (y + (2 * Real.pi * L) • (n : E))
    (y + (2 * Real.pi * L) • (m : E))
  nlinarith [Real.pi_gt_three]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzProductSampling
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact sampling of products with separated compact physical supports -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem mul_tsum_of_separated_support {ι : Type*} (u v : ι → ℂ)
    (hu : ∀ i j, u i ≠ 0 → u j ≠ 0 → i = j)
    (huv : ∀ i j, u i ≠ 0 → v j ≠ 0 → i = j) :
    (∑' i, u i) * (∑' i, v i) = ∑' i, u i * v i := by
  classical
  by_cases hh : ∃ i, u i ≠ 0
  · obtain ⟨i, hi⟩ := hh
    have hzu (j : ι) (hj : j ≠ i) : u j = 0 := by
      by_contra h
      exact hj (hu j i h hi)
    have hzv (j : ι) (hj : j ≠ i) : v j = 0 := by
      by_contra h
      exact hj (huv i j hi h).symm
    rw [tsum_eq_single i hzu, tsum_eq_single i hzv,
      tsum_eq_single i (fun j hj => by rw [hzu j hj, zero_mul])]
  · have hz : ∀ i, u i = 0 := by simpa only [not_exists, not_not] using hh
    simp only [hz, tsum_zero, zero_mul]

theorem separatedSchwartz_cross (D R : ℝ) (hD : 0 < D) (hDR : 2 * R < D)
    (K J : 𝓢(E, ℂ)) (hK : ∀ x : E, R < ‖x‖ → K x = 0)
    (hJ : ∀ x : E, R < ‖x‖ → J x = 0) (x : E)
    (m n : frequencyLattice) (hm : K (x + D • (m : E)) ≠ 0)
    (hn : J (x + D • (n : E)) ≠ 0) : m = n := by
  by_contra hmn
  have hmR : ‖x + D • (m : E)‖ ≤ R := le_of_not_gt (fun h => hm (hK _ h))
  have hnR : ‖x + D • (n : E)‖ ≤ R := le_of_not_gt (fun h => hn (hJ _ h))
  have hp : 1 ≤ ‖m - n‖ := one_le_norm_frequencyLattice (sub_ne_zero.mpr hmn)
  have hid : D • ((m - n : frequencyLattice) : E) =
      (x + D • (m : E)) - (x + D • (n : E)) := by
    simp only [Submodule.coe_sub, smul_sub]
    abel
  have hb := norm_sub_le (x + D • (m : E)) (x + D • (n : E))
  rw [← hid, norm_smul, Real.norm_eq_abs, abs_of_pos hD, Submodule.norm_coe] at hb
  nlinarith

theorem schwartzTorusSample_product (a k L R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hLR : 2 * R < 2 * Real.pi * L)
    (K J : 𝓢(E, ℂ)) (hK : ∀ x : E, R < ‖x‖ → K x = 0)
    (hJ : ∀ x : E, R < ‖x‖ → J x = 0) :
    expandingProduct a k L ha ha1 hk hL
      (schwartzTorusSample a k L ha1 hk hL (radianFourierKernel K))
      (schwartzTorusSample a k L ha1 hk hL (radianFourierKernel J)) =
      schwartzTorusSample a k L ha1 hk hL
        (radianFourierKernel (SchwartzMap.smulLeftCLM ℂ K J)) := by
  ext n
  rw [← weight_mul_expandingFourierCoefficient a k L hL _ n,
    ← weight_mul_expandingFourierCoefficient a k L hL _ n]
  congr 1
  apply expandingFourierCoefficient_eq_of_torus_eq a k L ha ha1 hk hL
  intro x
  have hp : 0 < L := by linarith
  have hx : L⁻¹ • (L • x) = x := by rw [smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  rw [← hx, expandingTorusFunction_product, ContinuousMap.mul_apply,
    schwartzTorusSample_physical a k L ha ha1 hk hL,
    schwartzTorusSample_physical a k L ha ha1 hk hL,
    schwartzTorusSample_physical a k L ha ha1 hk hL]
  simp only [SchwartzMap.smulLeftCLM_apply_apply K.hasTemperateGrowth, smul_eq_mul]
  exact mul_tsum_of_separated_support _ _
    (separatedSchwartz_atMostOne _ R (by positivity) hLR K hK _)
    (separatedSchwartz_cross _ R (by positivity) hLR K J hK hJ _)

theorem schwartzTorusSample_conjugate (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (K : 𝓢(E, ℂ)) :
    fourierConjugate (schwartzTorusSample a k L ha1 hk hL (radianFourierKernel K)) =
      schwartzTorusSample a k L ha1 hk hL (radianFourierKernel (schwartzPointConjugate K)) := by
  ext n
  rw [← weight_mul_expandingFourierCoefficient a k L hL _ n,
    ← weight_mul_expandingFourierCoefficient a k L hL _ n]
  congr 1
  apply expandingFourierCoefficient_eq_of_torus_eq a k L ha ha1 hk hL
  intro x
  have hp : 0 < L := by linarith
  have hx : L⁻¹ • (L • x) = x := by rw [smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  rw [← hx, expandingTorusFunction_conjugate a k L ha ha1 hk hL,
    schwartzTorusSample_physical a k L ha ha1 hk hL,
    schwartzTorusSample_physical a k L ha ha1 hk hL, Complex.conj_tsum]
  simp only [schwartzPointConjugate_apply]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingApproximationLinear
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Scalar multiplication and conjugation preserve compact coefficient approximation -/

open Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

variable (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
  (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (q : ℕ → FourierL2)

theorem ExpandingCompactApproximation.smul
    (hq : ExpandingCompactApproximation a k ha1 hk L hL q) (c : ℂ) :
    ExpandingCompactApproximation a k ha1 hk L hL (fun n => c • q n) := by
  intro ε hε
  let δ := ε / (‖c‖ + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨R, K, hK, herr⟩ := hq δ hδ
  refine ⟨R, c • K, ?_, ?_⟩
  · intro y hy
    simp only [smul_apply, hK y hy, smul_zero]
  · have hbound : ‖c‖ * δ < ε := by
      have hi : δ * (‖c‖ + 1) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith
    filter_upwards [herr] with n hn
    have he : schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel (c • K)) =
        c • schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel K) :=
      (physicalSchwartzTorusSamplingLinear a k (L n) ha1 hk (hL n)).map_smul c K
    rw [he, ← smul_sub, norm_smul]
    exact (mul_le_mul_of_nonneg_left hn.le (norm_nonneg c)).trans_lt hbound

include ha in
theorem ExpandingCompactApproximation.conjugate
    (hq : ExpandingCompactApproximation a k ha1 hk L hL q) :
    ExpandingCompactApproximation a k ha1 hk L hL (fun n => fourierConjugate (q n)) := by
  intro ε hε
  obtain ⟨R, K, hK, herr⟩ := hq ε hε
  refine ⟨R, schwartzPointConjugate K, ?_, ?_⟩
  · intro y hy
    simp only [schwartzPointConjugate_apply, hK y hy, map_zero]
  · filter_upwards [herr] with n hn
    rw [← schwartzTorusSample_conjugate a k (L n) ha ha1 hk (hL n)]
    change ‖sobolevConjugation (q n) - sobolevConjugation _‖ < ε
    rw [← map_sub, sobolevConjugation_apply, fourierConjugate_norm]
    exact hn

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingProductDifference
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The uniform bilinear difference estimate in the expanding norm -/

namespace DefocusingNLS

theorem expandingProduct_difference_norm (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (q r q' r' : FourierL2) :
    ‖expandingProduct a k L ha ha1 hk hL q r - expandingProduct a k L ha ha1 hk hL q' r'‖ ≤
      expandingAlgebraBound a k * (‖q - q'‖ * ‖r‖ + ‖q'‖ * ‖r - r'‖) := by
  let B := expandingBilinearProduct a k L ha ha1 hk hL
  have he : B q r - B q' r' = B (q - q') r + B q' (r - r') := by
    simp only [map_sub, sub_apply]
    abel
  change ‖B q r - B q' r'‖ ≤ _
  rw [he]
  exact (norm_add_le _ _).trans
    ((add_le_add (expandingProduct_norm_le a k L ha ha1 hk hL _ _)
      (expandingProduct_norm_le a k L ha ha1 hk hL _ _)).trans_eq (by
        unfold expandingAlgebraBound
        ring))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingApproximationProduct
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact coefficient approximation is preserved by the actual torus product -/

open Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem ExpandingCompactApproximation.mul (a k M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLinf : Tendsto L atTop atTop)
    (q r : ℕ → FourierL2) (hq : ExpandingCompactApproximation a k ha1 hk L hL q)
    (hr : ExpandingCompactApproximation a k ha1 hk L hL r)
    (hqb : ∀ n, ‖q n‖ ≤ M) (hrb : ∀ n, ‖r n‖ ≤ M) :
    ExpandingCompactApproximation a k ha1 hk L hL
      (fun n => expandingProduct a k (L n) ha ha1 hk (hL n) (q n) (r n)) := by
  have hM : 0 ≤ M := (norm_nonneg (q 0)).trans (hqb 0)
  let A := expandingAlgebraBound a k
  have hA : 0 ≤ A := expandingAlgebraBound_nonneg a k
  let C := A * (2 * M + 1)
  have hC : 0 ≤ C := by dsimp [C] <;> positivity
  intro ε hε
  let δ := min 1 (ε / (C + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ * (C + 1) ≤ ε := (le_div_iff₀ (by positivity : 0 < C + 1)).mp (min_le_right _ _)
  obtain ⟨R, K, hK, heq⟩ := hq δ hδ
  obtain ⟨S, J, hJ, her⟩ := hr δ hδ
  let T := max R S
  have hKT : ∀ y : E, T < ‖y‖ → K y = 0 := fun y hy => hK y ((le_max_left R S).trans_lt hy)
  have hJT : ∀ y : E, T < ‖y‖ → J y = 0 := fun y hy => hJ y ((le_max_right R S).trans_lt hy)
  refine ⟨T, SchwartzMap.smulLeftCLM ℂ K J, ?_, ?_⟩
  · intro y hy
    rw [SchwartzMap.smulLeftCLM_apply_apply K.hasTemperateGrowth, hKT y hy, zero_smul]
  · filter_upwards [heq, her, hLinf.eventually (eventually_ge_atTop T)] with n hnq hnr hnL
    have hsep : 2 * T < 2 * Real.pi * L n := calc
      2 * T ≤ 2 * L n := mul_le_mul_of_nonneg_left hnL (by norm_num)
      _ < 2 * Real.pi * L n := mul_lt_mul_of_pos_right
        (by linarith [Real.pi_gt_three] : (2 : ℝ) < 2 * Real.pi) (by linarith [hL n])
    rw [← schwartzTorusSample_product a k (L n) T ha ha1 hk (hL n) hsep K J hKT hJT]
    have hKB : ‖schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel K)‖ ≤ M + 1 := by
      calc
        _ ≤ ‖schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel K) - q n‖ + ‖q n‖ :=
          norm_le_norm_sub_add _ _
        _ ≤ δ + M := add_le_add (by rw [norm_sub_rev]; exact hnq.le) (hqb n)
        _ ≤ M + 1 := by linarith
    have hb := expandingProduct_difference_norm a k (L n) ha ha1 hk (hL n) (q n) (r n)
      (schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel K))
      (schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel J))
    calc
      _ ≤ A * (‖q n - schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel K)‖ * ‖r n‖ +
        ‖schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel K)‖ *
          ‖r n - schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel J)‖) := hb
      _ ≤ A * (δ * M + (M + 1) * δ) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul hnq.le (hrb n) (norm_nonneg _) hδ.le)
          (mul_le_mul hKB hnr.le (norm_nonneg _) (by linarith))) hA
      _ = C * δ := by dsimp [C] <;> ring
      _ < ε := by nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPositivePower
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothDerivative_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform bounds for positive powers in the expanding Sobolev algebra -/

namespace DefocusingNLS

theorem expandingProduct_one_right (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (q : FourierL2) :
    expandingProduct a k L ha ha1 hk hL q (expandingConstant a k L 1) = q := by
  apply expandingTorusFunction_injective a k L ha ha1 hk hL
  ext x
  rw [expandingTorusFunction_product, ContinuousMap.mul_apply,
    expandingConstant_function a k L ha ha1 hk hL, mul_one]

theorem expandingPower_one (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (q : FourierL2) :
    expandingPower a k L ha ha1 hk hL q 1 = q := by
  apply expandingTorusFunction_injective a k L ha ha1 hk hL
  ext x
  rw [expandingPower_function, pow_one]

theorem expandingPower_positive_norm_le (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (q : FourierL2) (n : ℕ) :
    ‖expandingPower a k L ha ha1 hk hL q (n + 1)‖ ≤
      expandingAlgebraBound a k ^ n * ‖q‖ ^ (n + 1) := by
  induction n with
  | zero => rw [expandingPower_one]; simp
  | succ n ih =>
    change ‖expandingProduct a k L ha ha1 hk hL q
      (expandingPower a k L ha ha1 hk hL q (n + 1))‖ ≤ _
    calc
      _ ≤ expandingAlgebraBound a k * ‖q‖ *
          ‖expandingPower a k L ha ha1 hk hL q (n + 1)‖ :=
        expandingProduct_norm_le a k L ha ha1 hk hL _ _
      _ ≤ expandingAlgebraBound a k * ‖q‖ *
          (expandingAlgebraBound a k ^ n * ‖q‖ ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left ih (mul_nonneg (expandingAlgebraBound_nonneg a k) (norm_nonneg _))
      _ = _ := by rw [pow_succ, pow_succ ‖q‖]; ring

theorem expandingAnticircularCoefficient_one (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (q : FourierL2) :
    expandingAnticircularCoefficient a k L ha ha1 hk hL 1 q =
      expandingPower a k L ha ha1 hk hL q 2 := by
  simp only [expandingAnticircularCoefficient, Nat.cast_one, Nat.reduceSub,
    expandingPower, one_smul, expandingProduct_one_right]


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingApproximationPower
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Positive powers preserve compact coefficient approximation -/

open Filter Topology

namespace DefocusingNLS

theorem ExpandingCompactApproximation.positivePower (a k M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLinf : Tendsto L atTop atTop)
    (q : ℕ → FourierL2) (hq : ExpandingCompactApproximation a k ha1 hk L hL q)
    (hqb : ∀ n, ‖q n‖ ≤ M) (p : ℕ) :
    ExpandingCompactApproximation a k ha1 hk L hL
      (fun n => expandingPower a k (L n) ha ha1 hk (hL n) (q n) (p + 1)) := by
  induction p with
  | zero => simpa only [zero_add, expandingPower_one] using hq
  | succ p ih =>
    let B := expandingAlgebraBound a k ^ p * M ^ (p + 1)
    have hpb (n : ℕ) : ‖expandingPower a k (L n) ha ha1 hk (hL n) (q n) (p + 1)‖ ≤ B :=
      (expandingPower_positive_norm_le a k (L n) ha ha1 hk (hL n) (q n) p).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hqb n) (p + 1))
          (pow_nonneg (expandingAlgebraBound_nonneg a k) p))
    exact ExpandingCompactApproximation.mul a k (max M B) ha ha1 hk L hL hLinf q _ hq ih
      (fun n => (hqb n).trans (le_max_left _ _)) (fun n => (hpb n).trans (le_max_right _ _))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingApproximationCircular
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact approximation of the actual two scalar linearization coefficients -/

open Filter Topology

namespace DefocusingNLS

variable (a k M : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
  (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLinf : Tendsto L atTop atTop)
  (q : ℕ → FourierL2) (hq : ExpandingCompactApproximation a k ha1 hk L hL q)
  (hqb : ∀ n, ‖q n‖ ≤ M)

include hLinf hq hqb

theorem ExpandingCompactApproximation.circular (m : ℕ) :
    ExpandingCompactApproximation a k ha1 hk L hL
      (fun n => expandingCircularCoefficient a k (L n) ha ha1 hk (hL n) (m + 1) (q n)) := by
  have hqp := ExpandingCompactApproximation.positivePower a k M ha ha1 hk L hL hLinf q hq hqb m
  have hqc := ExpandingCompactApproximation.conjugate a k ha ha1 hk L hL q hq
  have hqcb (n : ℕ) : ‖fourierConjugate (q n)‖ ≤ M := by simpa only [fourierConjugate_norm] using hqb n
  have hqcp := ExpandingCompactApproximation.positivePower a k M ha ha1 hk L hL hLinf
    (fun n => fourierConjugate (q n)) hqc hqcb m
  let B := expandingAlgebraBound a k ^ m * M ^ (m + 1)
  have hb (n : ℕ) (u : FourierL2) (hu : ‖u‖ ≤ M) :
      ‖expandingPower a k (L n) ha ha1 hk (hL n) u (m + 1)‖ ≤ B :=
    (expandingPower_positive_norm_le a k (L n) ha ha1 hk (hL n) u m).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu _)
        (pow_nonneg (expandingAlgebraBound_nonneg a k) _))
  have hp := ExpandingCompactApproximation.mul a k B ha ha1 hk L hL hLinf _ _ hqp hqcp
    (fun n => hb n (q n) (hqb n)) (fun n => hb n (fourierConjugate (q n)) (hqcb n))
  exact ExpandingCompactApproximation.smul a k ha1 hk L hL _ hp (((m + 1 + 1 : ℕ) : ℂ))

theorem ExpandingCompactApproximation.anticircular_one :
    ExpandingCompactApproximation a k ha1 hk L hL
      (fun n => expandingAnticircularCoefficient a k (L n) ha ha1 hk (hL n) 1 (q n)) := by
  simpa only [expandingAnticircularCoefficient_one] using
    ExpandingCompactApproximation.positivePower a k M ha ha1 hk L hL hLinf q hq hqb 1

theorem ExpandingCompactApproximation.anticircular_succ (m : ℕ) :
    ExpandingCompactApproximation a k ha1 hk L hL
      (fun n => expandingAnticircularCoefficient a k (L n) ha ha1 hk (hL n) (m + 2) (q n)) := by
  have hqp := ExpandingCompactApproximation.positivePower a k M ha ha1 hk L hL hLinf q hq hqb (m + 2)
  have hqc := ExpandingCompactApproximation.conjugate a k ha ha1 hk L hL q hq
  have hqcb (n : ℕ) : ‖fourierConjugate (q n)‖ ≤ M := by simpa only [fourierConjugate_norm] using hqb n
  have hqcp := ExpandingCompactApproximation.positivePower a k M ha ha1 hk L hL hLinf
    (fun n => fourierConjugate (q n)) hqc hqcb m
  let B₁ := expandingAlgebraBound a k ^ (m + 2) * M ^ (m + 2 + 1)
  let B₂ := expandingAlgebraBound a k ^ m * M ^ (m + 1)
  have hb₁ (n : ℕ) : ‖expandingPower a k (L n) ha ha1 hk (hL n) (q n) (m + 2 + 1)‖ ≤ B₁ :=
    (expandingPower_positive_norm_le a k (L n) ha ha1 hk (hL n) (q n) (m + 2)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hqb n) _)
        (pow_nonneg (expandingAlgebraBound_nonneg a k) _))
  have hb₂ (n : ℕ) : ‖expandingPower a k (L n) ha ha1 hk (hL n) (fourierConjugate (q n)) (m + 1)‖ ≤ B₂ :=
    (expandingPower_positive_norm_le a k (L n) ha ha1 hk (hL n) (fourierConjugate (q n)) m).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hqcb n) _)
        (pow_nonneg (expandingAlgebraBound_nonneg a k) _))
  have hp := ExpandingCompactApproximation.mul a k (max B₁ B₂) ha ha1 hk L hL hLinf _ _ hqp hqcp
    (fun n => (hb₁ n).trans (le_max_left _ _)) (fun n => (hb₂ n).trans (le_max_right _ _))
  have hs := ExpandingCompactApproximation.smul a k ha1 hk L hL _ hp ((m + 2 : ℕ) : ℂ)
  have he : m + 2 - 1 = m + 1 := by omega
  simpa only [expandingAnticircularCoefficient, he] using hs

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingApproximationCoefficients
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Both actual odd-power coefficients have compact approximations -/

open Filter Topology

namespace DefocusingNLS

theorem expandingOdd_coefficients_compact (a k Q : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLinf : Tendsto L atTop atTop)
    (q : ℕ → FourierL2) (hq : ExpandingCompactApproximation a k ha1 hk L hL q)
    (hqb : ∀ n, ‖q n‖ ≤ Q) (m : ℕ) (hm : 0 < m) :
    ExpandingCompactApproximation a k ha1 hk L hL
      (fun n => expandingCircularCoefficient a k (L n) ha ha1 hk (hL n) m (q n)) ∧
    ExpandingCompactApproximation a k ha1 hk L hL
      (fun n => expandingAnticircularCoefficient a k (L n) ha ha1 hk (hL n) m (q n)) := by
  cases m with
  | zero => omega
  | succ m =>
    constructor
    · exact ExpandingCompactApproximation.circular a k Q ha ha1 hk L hL hLinf q hq hqb m
    · cases m with
      | zero => exact ExpandingCompactApproximation.anticircular_one a k Q ha ha1 hk L hL hLinf q hq hqb
      | succ m => exact ExpandingCompactApproximation.anticircular_succ a k Q ha ha1 hk L hL hLinf q hq hqb m

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingBallScalar
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSmoothDerivative_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Scalar multiplication and pointwise bounds for physical ball observations -/

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem expandingPhysicalBall_smul (a k L R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (c : ℝ) (f : FourierL2) :
    expandingPhysicalBall a k L R ha ha1 hk hL (c • f) =
      c • expandingPhysicalBall a k L R ha ha1 hk hL f := by
  ext y
  simp only [expandingPhysicalBall_apply, ContinuousMap.smul_apply]
  rw [expandingTorusFunction_eq_evaluation a k L ha ha1 hk hL,
    expandingTorusFunction_eq_evaluation a k L ha ha1 hk hL]
  exact ((expandingPointEvaluation a k L ha ha1 hk hL _).restrictScalars ℝ).map_smul c f

theorem expandingPhysicalBall_point_le (a k L R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (f : FourierL2) (y : E) (hy : ‖y‖ ≤ R) :
    ‖expandingTorusFunction a k L f (euclideanToTorus (L⁻¹ • y))‖ ≤
      ‖expandingPhysicalBall a k L R ha ha1 hk hL f‖ := by
  let x : Metric.closedBall (0 : E) R := ⟨y, by simpa using hy⟩
  simpa only [expandingPhysicalBall_apply] using
    ContinuousMap.norm_coe_le_norm (expandingPhysicalBall a k L R ha ha1 hk hL f) x

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingOddCompactness
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compactness of the actual odd-power commutator and lower energy -/

open Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

variable (a Q M : ℝ) (N : ℕ) (ha : 0 < a) (ha1 : a < 1)
  (hN : 8 < ((N + 1 : ℕ) : ℝ)) (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n)
  (hLinf : Tendsto L atTop atTop) (q : ℕ → FourierL2)
  (hq : ExpandingCompactApproximation a (N + 1 : ℕ) ha1 hN L hL q) (hqb : ∀ n, ‖q n‖ ≤ Q)
  (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M)
  (hlocal : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ R →
    ‖expandingTorusFunction a (N + 1 : ℕ) (L n) (f n) (euclideanToTorus ((L n)⁻¹ • y))‖ < ε)
  (m : ℕ) (hm : 0 < m)

include ha ha1 hN hL hlocal in
private theorem local_conjugate :
    ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ R →
      ‖expandingTorusFunction a (N + 1 : ℕ) (L n) (fourierConjugate (f n))
        (euclideanToTorus ((L n)⁻¹ • y))‖ < ε := by
  intro R ε hε
  filter_upwards [hlocal R ε hε] with n hn
  intro y hy
  simpa only [expandingTorusFunction_conjugate a (N + 1 : ℕ) (L n) ha ha1 hN (hL n),
    Complex.norm_conj] using hn y hy

include hLinf hq hqb hf hlocal hm

theorem tendsto_expandingOddFourierCommutator (j : Fin (N + 1) → Fin 12) :
    Tendsto (fun n => expandingOddFourierCommutator a (L n) (N + 1) ha ha1 hN (hL n)
      m (q n) (f n) j) atTop (𝓝 0) := by
  obtain ⟨hc, hd⟩ := expandingOdd_coefficients_compact a (N + 1 : ℕ) Q ha ha1 hN
    L hL hLinf q hq hqb m hm
  have hfirst := tendsto_expandingApproximate_commutator a M N ha ha1 hN L hL hLinf _ hc f hf hlocal j
  have hconj := local_conjugate a N ha ha1 hN L hL f hlocal
  have hsecond := tendsto_expandingApproximate_commutator a M N ha ha1 hN L hL hLinf _ hd
    (fun n => fourierConjugate (f n)) (fun n => by simpa only [fourierConjugate_norm] using hf n) hconj j
  simpa only [expandingOddFourierCommutator_eq, add_zero, smul_zero] using
    (hfirst.add hsecond).const_smul (-Complex.I)

theorem tendsto_expandingLinearized_lowEnergy :
    Tendsto (fun n => expandingLowEnergy a (N + 1 : ℕ) (L n) (hL n)
      (expandingLinearizedPotential a (N + 1 : ℕ) (L n) ha ha1 hN (hL n) m (q n) (f n)))
      atTop (𝓝 0) := by
  obtain ⟨hc, hd⟩ := expandingOdd_coefficients_compact a (N + 1 : ℕ) Q ha ha1 hN
    L hL hLinf q hq hqb m hm
  have hfirst := tendsto_expandingApproximate_lowEnergy_product a M (N + 1) ha ha1 hN
    L hL hLinf _ hc f hf hlocal
  have hconj := local_conjugate a N ha ha1 hN L hL f hlocal
  have hsecond := tendsto_expandingApproximate_lowEnergy_product a M (N + 1) ha ha1 hN
    L hL hLinf _ hd (fun n => fourierConjugate (f n))
    (fun n => by simpa only [fourierConjugate_norm] using hf n) hconj
  have he (n : ℕ) : expandingLowEnergy a (N + 1 : ℕ) (L n) (hL n)
      (expandingLinearizedPotential a (N + 1 : ℕ) (L n) ha ha1 hN (hL n) m (q n) (f n)) =
      (-Complex.I) • (expandingLowEnergy a (N + 1 : ℕ) (L n) (hL n)
        (expandingProduct a (N + 1 : ℕ) (L n) ha ha1 hN (hL n)
          (expandingCircularCoefficient a (N + 1 : ℕ) (L n) ha ha1 hN (hL n) m (q n)) (f n)) +
      expandingLowEnergy a (N + 1 : ℕ) (L n) (hL n)
        (expandingProduct a (N + 1 : ℕ) (L n) ha ha1 hN (hL n)
          (expandingAnticircularCoefficient a (N + 1 : ℕ) (L n) ha ha1 hN (hL n) m (q n))
          (fourierConjugate (f n)))) := by
    change expandingLowEnergy _ _ _ _ ((-Complex.I) • fderiv ℝ
      (expandingOddPower a (N + 1 : ℕ) (L n) ha ha1 hN (hL n) m) (q n) (f n)) = _
    rw [expandingOddPower_derivative_algebra, map_smul, map_add]
  simpa only [he, add_zero, smul_zero] using (hfirst.add hsecond).const_smul (-Complex.I)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_BoundedInnerNull
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Pairing a bounded sequence with a strongly vanishing sequence -/

open Filter Topology

namespace DefocusingNLS

theorem tendsto_inner_of_bounded_null {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : ℕ → H) (M : ℝ) (hu : ∀ n, ‖u n‖ ≤ M) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun n => inner ℝ (u n) (v n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun n => M * ‖v n‖) atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using hv.norm.const_mul M
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => (norm_inner_le_norm (𝕜 := ℝ) (u n) (v n)).trans
      (mul_le_mul_of_nonneg_right (hu n) (norm_nonneg _))) ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingCompactEnergyError
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact nonprincipal energy error vanishes on locally null sequences -/

open Filter Topology MeasureTheory

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "T" => UnitAddTorus (Fin 12)

noncomputable local instance compactEnergyErrorMeasure_rb0d109_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance compactEnergyErrorProbability_rb0d109_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable (a Q M : ℝ) (N : ℕ) (ha : 0 < a) (ha1 : a < 1)
  (hN : 8 < ((N + 1 : ℕ) : ℝ)) (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n)
  (hLinf : Tendsto L atTop atTop) (q : ℕ → FourierL2)
  (hq : ExpandingCompactApproximation a (N + 1 : ℕ) ha1 hN L hL q) (hqb : ∀ n, ‖q n‖ ≤ Q)
  (f : ℕ → FourierL2) (hf : ∀ n, ‖f n‖ ≤ M)
  (hlocal : ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ R →
    ‖expandingTorusFunction a (N + 1 : ℕ) (L n) (f n) (euclideanToTorus ((L n)⁻¹ • y))‖ < ε)
  (m : ℕ) (hm : 0 < m) (P : ℝ) (hP : 0 ≤ P)
  (hQB : ∀ n (x : T), ‖expandingUnitTorusFunction a (N + 1 : ℕ) (L n) (q n) x‖ ^ (2 * m) ≤ P)

include hLinf hq hqb hf hlocal hm in
theorem tendsto_expandingOrderedCommutator (j : Fin (N + 1) → Fin 12) :
    Tendsto (fun n => expandingOrderedCommutator a (L n) (N + 1) ha ha1 hN (hL n)
      m (q n) P hP (hQB n) j (f n)) atTop (𝓝 0) := by
  have ht := tendsto_expandingOddFourierCommutator a Q M N ha ha1 hN L hL hLinf q hq hqb f hf hlocal m hm j
  have hi := (torusFourierIsometry.continuous.tendsto 0).comp ht
  simp only [Function.comp_def, map_zero] at hi
  have he (n : ℕ) : torusFourierIsometry (expandingOddFourierCommutator a (L n) (N + 1)
      ha ha1 hN (hL n) m (q n) (f n) j) =
      expandingOrderedCommutator a (L n) (N + 1) ha ha1 hN (hL n) m (q n) P hP (hQB n) j (f n) :=
    torusOddCommutator_identification a (L n) (N + 1) ha ha1 hN (hL n) m (q n) P hP (hQB n) (f n) j
  simpa only [he] using hi

include hLinf hq hqb hf hlocal hm in
theorem tendsto_expandingCompactEnergy_error :
    Tendsto (fun n =>
      inner ℝ (f n) (expandingLinearizedPotential a (N + 1 : ℕ) (L n) ha ha1 hN (hL n) m (q n) (f n)) -
        ∑ j : Fin (N + 1) → Fin 12,
          inner ℝ (expandingOrderedPhysicalEnergy a (L n) (N + 1) (hL n) j (f n))
            (torusPrincipalPotential m (expandingUnitTorusFunction a (N + 1 : ℕ) (L n) (q n))
              (expandingUnitTorusFunction a (N + 1 : ℕ) (L n) (q n)).continuous P hP (hQB n)
              (expandingOrderedPhysicalEnergy a (L n) (N + 1) (hL n) j (f n)))) atTop (𝓝 0) := by
  have hlo := tendsto_expandingLinearized_lowEnergy a Q M N ha ha1 hN L hL hLinf q hq hqb f hf hlocal m hm
  have hlow := tendsto_inner_of_bounded_null
    (fun n => expandingLowEnergy a (N + 1 : ℕ) (L n) (hL n) (f n)) _ M
    (fun n => (expandingLowEnergy_norm_le a _ _ _ _).trans (hf n)) hlo
  have htop (j : Fin (N + 1) → Fin 12) := tendsto_inner_of_bounded_null
    (fun n => expandingOrderedPhysicalEnergy a (L n) (N + 1) (hL n) j (f n)) _ M
    (fun n => (expandingOrderedPhysicalEnergy_norm a _ _ _ _ _).le.trans
      ((expandingOrderedFourierEnergy_norm_le a _ _ _ _ _).trans (hf n)))
    (tendsto_expandingOrderedCommutator a Q M N ha ha1 hN L hL hLinf q hq hqb f hf hlocal m hm P hP hQB j)
  have ht := hlow.add (tendsto_finsetSum Finset.univ (fun j _ => htop j))
  simp only [Finset.sum_const_zero, add_zero] at ht
  have he (n : ℕ) := expandingLinearized_energy_split a (L n) (N + 1) ha ha1 hN (hL n)
    m (q n) P hP (hQB n) (f n)
  dsimp only at he
  convert ht using 1
  all_goals try with_reducible_and_instances rfl
  funext n
  linarith [he n]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingNonprincipalEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual nonprincipal quadratic form and its uniform bounds -/

open MeasureTheory

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)

noncomputable local instance nonprincipalEnergyMeasure_rb0d109_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance nonprincipalEnergyProbability_rb0d109_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem expandingNonprincipalEnergy_smul (a L : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hL : 1 ≤ L)
    (m : ℕ) (q : FourierL2) (P : ℝ) (hP : 0 ≤ P)
    (hQB : ∀ x : T, ‖expandingUnitTorusFunction a N L q x‖ ^ (2 * m) ≤ P)
    (c : ℝ) (f : FourierL2) :
    expandingNonprincipalEnergy a L N ha ha1 hN hL m q P hP hQB (c • f) =
      c ^ 2 * expandingNonprincipalEnergy a L N ha ha1 hN hL m q P hP hQB f := by
  unfold expandingNonprincipalEnergy
  simp only [ContinuousLinearMap.map_smul_of_tower, real_inner_smul_left, real_inner_smul_right]
  simp only [← mul_assoc, ← Finset.mul_sum]
  ring

theorem expandingNonprincipalEnergy_le (a L : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < (N : ℝ)) (hL : 1 ≤ L)
    (m : ℕ) (q : FourierL2) (P : ℝ) (hP : 0 ≤ P)
    (hQB : ∀ x : T, ‖expandingUnitTorusFunction a N L q x‖ ^ (2 * m) ≤ P)
    (D : ℝ) (hD : ‖expandingLinearizedPotential a N L ha ha1 hN hL m q‖ ≤ D)
    (f : FourierL2) :
    expandingNonprincipalEnergy a L N ha ha1 hN hL m q P hP hQB f ≤
      (D + (2 * (m : ℝ) + 1) * P) * ‖f‖ ^ 2 := by
  let B := (2 * (m : ℝ) + 1) * P
  let V := torusPrincipalPotential m (expandingUnitTorusFunction a N L q)
    (expandingUnitTorusFunction a N L q).continuous P hP hQB
  let U := expandingOrderedPhysicalEnergy a L N hL
  have hpair : inner ℝ f (expandingLinearizedPotential a N L ha ha1 hN hL m q f) ≤ D * ‖f‖ ^ 2 := by
    calc
      _ ≤ ‖f‖ * ‖expandingLinearizedPotential a N L ha ha1 hN hL m q f‖ := real_inner_le_norm _ _
      _ ≤ ‖f‖ * (D * ‖f‖) := by
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ f).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg f))
      _ = _ := by ring
  have hneg (j : Fin N → Fin 12) : -inner ℝ (U j f) (V (U j f)) ≤ B * ‖U j f‖ ^ 2 := by
    calc
      _ ≤ |inner ℝ (U j f) (V (U j f))| := neg_le_abs _
      _ ≤ ‖U j f‖ * ‖V (U j f)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖U j f‖ * (B * ‖U j f‖) :=
        mul_le_mul_of_nonneg_left
          (torusPrincipalAction_norm_le m (expandingUnitTorusFunction a N L q)
            (expandingUnitTorusFunction a N L q).continuous P hP hQB (U j f)) (norm_nonneg _)
      _ = _ := by ring
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hneg j)
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum, expandingOrderedPhysicalEnergy_norm_sq] at hsum
  have hhigh : ‖expandingHighEnergy a N L hL f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    have he := expandingEnergy_norm_sq a N L hL f
    nlinarith [sq_nonneg ‖expandingLowEnergy a N L hL f‖]
  have htotal := hsum.trans (mul_le_mul_of_nonneg_left hhigh (show 0 ≤ B by dsimp [B] <;> positivity))
  change inner ℝ f _ - ∑ j, inner ℝ (U j f) (V (U j f)) ≤ _
  dsimp only [B] at htotal
  linarith

theorem exists_expandingLinearized_norm_bound (a k Q : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hQ : 0 ≤ Q) (m : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (q : FourierL2), ‖q‖ ≤ Q →
      ‖expandingLinearizedPotential a k L ha ha1 hk hL m q‖ ≤ D := by
  obtain ⟨D, hD, hb⟩ := exists_expandingOddPower_two_jet_bound a k ha ha1 hk m Q hQ
  refine ⟨D, hD, fun L hL q hq => ?_⟩
  have he := hb L hL q hq 1 (by norm_num)
  simpa only [norm_iteratedFDeriv_one, expandingLinearizedPotential, norm_smul,
    norm_neg, Complex.norm_I, one_mul] using he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingSequentialObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A local observation threshold from the expanding-domain sequence criterion -/

open Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

/-- A functional vanishing on all bounded, locally null sequences has a uniform
smallness threshold on a sufficiently large physical ball. -/
theorem exists_expanding_observation_threshold (a k : ℝ)
    (F : Radius → FourierL2 → ℝ)
    (hseq : ∀ (L : ℕ → Radius), Tendsto (fun n => (L n).1) atTop atTop →
      ∀ (f : ℕ → FourierL2), (∀ n, ‖f n‖ ≤ 1) →
      (∀ R ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ R →
        ‖expandingTorusFunction a k (L n).1 (f n)
          (euclideanToTorus ((L n).1⁻¹ • y))‖ < ε) →
      Tendsto (fun n => F (L n) (f n)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ (L : Radius), (n : ℝ) ≤ L.1 → ∀ f : FourierL2,
      ‖f‖ ≤ 1 →
      (∀ y : E, ‖y‖ ≤ (n : ℝ) →
        ‖expandingTorusFunction a k L.1 f (euclideanToTorus (L.1⁻¹ • y))‖ ≤
          1 / ((n : ℝ) + 1)) → F L f ≤ ε := by
  classical
  by_contra hn
  push Not at hn
  choose L hL f hf hlocal hbad using hn
  have hLinf : Tendsto (fun n => (L n).1) atTop atTop :=
    tendsto_atTop_mono hL tendsto_natCast_atTop_atTop
  have hnull : ∀ R δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ y : E, ‖y‖ ≤ R →
      ‖expandingTorusFunction a k (L n).1 (f n)
        (euclideanToTorus ((L n).1⁻¹ • y))‖ < δ := by
    intro R δ hδ
    have hr : ∀ᶠ n : ℕ in atTop, R ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)
    have hd : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)
    filter_upwards [hr, hd] with n hRn hdn
    intro y hy
    exact (hlocal n y (hy.trans hRn)).trans_lt hdn
  have ht := hseq L hLinf f hf hnull
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact (hbad n).not_gt hn

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingQuadraticObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSmoothDerivative_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Quadratic compact errors are small modulo a physical ball observation -/

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

theorem expanding_quadratic_observation_estimate (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (F : Radius → FourierL2 → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ L f, F L f ≤ B * ‖f‖ ^ 2)
    (hscale : ∀ L (c : ℝ) f, F L (c • f) = c ^ 2 * F L f)
    (ε : ℝ) (hε : 0 < ε) (n : ℕ)
    (hsmall : ∀ (L : Radius), (n : ℝ) ≤ L.1 → ∀ f : FourierL2,
      ‖f‖ ≤ 1 →
      (∀ y : E, ‖y‖ ≤ (n : ℝ) →
        ‖expandingTorusFunction a k L.1 f (euclideanToTorus (L.1⁻¹ • y))‖ ≤
          1 / ((n : ℝ) + 1)) → F L f ≤ ε) :
    ∀ (L : Radius), (n : ℝ) ≤ L.1 → ∀ f : FourierL2,
      F L f ≤ ε * ‖f‖ ^ 2 + B * ((n : ℝ) + 1) ^ 2 *
        ‖expandingPhysicalBall a k L.1 n ha ha1 hk L.2 f‖ ^ 2 := by
  intro L hL f
  by_cases hf : f = 0
  · subst f
    have hz : F L 0 ≤ 0 := by simpa using hbound L 0
    simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] using
      hz.trans (show 0 ≤ B * ((n : ℝ) + 1) ^ 2 *
        ‖expandingPhysicalBall a k L.1 n ha ha1 hk L.2 0‖ ^ 2 by positivity)
  have hfp : 0 < ‖f‖ := norm_pos_iff.mpr hf
  let s := ‖expandingPhysicalBall a k L.1 n ha ha1 hk L.2 f‖
  have hs : 0 ≤ s := norm_nonneg _
  have hnp : 0 < (n : ℝ) + 1 := by positivity
  by_cases hlocal : s ≤ ‖f‖ / ((n : ℝ) + 1)
  · let w : FourierL2 := ‖f‖⁻¹ • f
    have hwn : ‖w‖ = 1 := by
      dsimp only [w]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hfp), inv_mul_cancel₀ hfp.ne']
    have hwlocal : ∀ y : E, ‖y‖ ≤ (n : ℝ) →
        ‖expandingTorusFunction a k L.1 w (euclideanToTorus (L.1⁻¹ • y))‖ ≤
          1 / ((n : ℝ) + 1) := by
      intro y hy
      have hb := expandingPhysicalBall_point_le a k L.1 n ha ha1 hk L.2 w y hy
      have he : ‖expandingPhysicalBall a k L.1 n ha ha1 hk L.2 w‖ = ‖f‖⁻¹ * s := by
        dsimp only [w]
        rw [expandingPhysicalBall_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hfp)]
      rw [he] at hb
      apply hb.trans
      calc
        ‖f‖⁻¹ * s ≤ ‖f‖⁻¹ * (‖f‖ / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hlocal (inv_nonneg.mpr hfp.le)
        _ = 1 / ((n : ℝ) + 1) := by field_simp
    have hw := hsmall L hL w hwn.le hwlocal
    have hfw : ‖f‖ • w = f := by
      dsimp only [w]
      rw [smul_smul, mul_inv_cancel₀ hfp.ne', one_smul]
    have he := hscale L ‖f‖ w
    rw [hfw] at he
    calc
      F L f = ‖f‖ ^ 2 * F L w := he
      _ ≤ ‖f‖ ^ 2 * ε := mul_le_mul_of_nonneg_left hw (sq_nonneg _)
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hB (sq_nonneg ((n : ℝ) + 1))) (sq_nonneg s)]
  · have hfs : ‖f‖ ≤ ((n : ℝ) + 1) * s := by
      have ht := (div_lt_iff₀ hnp).mp (lt_of_not_ge hlocal)
      nlinarith
    have hsq : ‖f‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * s ^ 2 := by
      nlinarith [sq_nonneg (((n : ℝ) + 1) * s - ‖f‖)]
    have hm := mul_le_mul_of_nonneg_left hsq hB
    calc
      F L f ≤ B * ‖f‖ ^ 2 := hbound L f
      _ ≤ B * ((n : ℝ) + 1) ^ 2 * s ^ 2 := by nlinarith
      _ ≤ _ := by nlinarith [mul_nonneg hε.le (sq_nonneg ‖f‖)]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingNonprincipalObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform compact observation for the actual odd-power energy error -/

open Filter Topology MeasureTheory

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

noncomputable local instance nonprincipalObservationMeasure_rb0d109_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance nonprincipalObservationProbability_rb0d109_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem exists_expandingNonprincipal_observation (a Q : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < ((N + 1 : ℕ) : ℝ)) (hQ : 0 ≤ Q)
    (q : Radius → FourierL2) (hqb : ∀ L, ‖q L‖ ≤ Q)
    (hq : ∀ (L : ℕ → Radius), Tendsto (fun n => (L n).1) atTop atTop →
      ExpandingCompactApproximation a (N + 1 : ℕ) ha1 hN
        (fun n => (L n).1) (fun n => (L n).2) (fun n => q (L n)))
    (m : ℕ) (hm : 0 < m) (P : ℝ) (hP : 0 ≤ P)
    (hQB : ∀ (L : Radius) (x : T), ‖expandingUnitTorusFunction a (N + 1 : ℕ) L.1 (q L) x‖ ^ (2 * m) ≤ P)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Radius), (n : ℝ) ≤ L.1 → ∀ f : FourierL2,
      expandingNonprincipalEnergy a L.1 (N + 1) ha ha1 hN L.2 m (q L) P hP (hQB L) f ≤
        ε * ‖f‖ ^ 2 + C *
          ‖expandingPhysicalBall a (N + 1 : ℕ) L.1 n ha ha1 hN L.2 f‖ ^ 2 := by
  let F : Radius → FourierL2 → ℝ := fun L f =>
    expandingNonprincipalEnergy a L.1 (N + 1) ha ha1 hN L.2 m (q L) P hP (hQB L) f
  obtain ⟨D, hD, hDb⟩ := exists_expandingLinearized_norm_bound a (N + 1 : ℕ) Q ha ha1 hN hQ m
  let B := D + (2 * (m : ℝ) + 1) * P
  have hB : 0 ≤ B := by dsimp [B] <;> positivity
  obtain ⟨n, hn⟩ := exists_expanding_observation_threshold a (N + 1 : ℕ) F (by
    intro L hLinf f hf hlocal
    exact tendsto_expandingCompactEnergy_error a Q 1 N ha ha1 hN
      (fun j => (L j).1) (fun j => (L j).2) hLinf (fun j => q (L j)) (hq L hLinf)
      (fun j => hqb (L j)) f hf hlocal m hm P hP (fun j => hQB (L j))) ε hε
  refine ⟨n, B * ((n : ℝ) + 1) ^ 2, by positivity, ?_⟩
  exact expanding_quadratic_observation_estimate a (N + 1 : ℕ) ha ha1 hN F B hB
    (fun L f => expandingNonprincipalEnergy_le a L.1 (N + 1) ha ha1 hN L.2 m (q L)
      P hP (hQB L) D (hDb L.1 L.2 (q L) (hqb L)) f)
    (fun L c f => expandingNonprincipalEnergy_smul a L.1 (N + 1) ha ha1 hN L.2 m (q L)
      P hP (hQB L) c f) ε hε n hn

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingEnergyObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Dissipative energy with a compact physical observation on large tori -/

open Filter Topology MeasureTheory

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

noncomputable local instance energyObservationMeasure_rb0d109_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance energyObservationProbability_rb0d109_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
theorem exists_expandingEnergy_observation (a Q : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hN : 8 < ((N + 1 : ℕ) : ℝ)) (hQ : 0 ≤ Q)
    (q : Radius → FourierL2) (hqb : ∀ L, ‖q L‖ ≤ Q)
    (hq : ∀ (L : ℕ → Radius), Tendsto (fun n => (L n).1) atTop atTop →
      ExpandingCompactApproximation a (N + 1 : ℕ) ha1 hN
        (fun n => (L n).1) (fun n => (L n).2) (fun n => q (L n)))
    (m : ℕ) (hm : 0 < m) (P : ℝ) (hP : 0 ≤ P)
    (hQB : ∀ (L : Radius) (x : T), ‖expandingUnitTorusFunction a (N + 1 : ℕ) L.1 (q L) x‖ ^ (2 * m) ≤ P)
    (hgap : 0 < (N + 1 : ℕ) + 2 * a - 6 - 2 * ((2 * (m : ℝ) + 1) * P)) :
    ∃ c : ℝ, 0 < c ∧ ∃ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (L : Radius), (n : ℝ) ≤ L.1 → ∀ f : FourierL2,
      -a * ‖expandingLowEnergy a (N + 1 : ℕ) L.1 L.2 f‖ ^ 2 +
        (6 - 2 * a - (N + 1 : ℕ)) * ‖expandingHighEnergy a (N + 1 : ℕ) L.1 L.2 f‖ ^ 2 +
        2 * inner ℝ f (expandingLinearizedPotential a (N + 1 : ℕ) L.1 ha ha1 hN L.2 m (q L) f) ≤
      -c * ‖f‖ ^ 2 + C * ‖expandingPhysicalBall a (N + 1 : ℕ) L.1 n ha ha1 hN L.2 f‖ ^ 2 := by
  let B := (2 * (m : ℝ) + 1) * P
  let g := (N + 1 : ℕ) + 2 * a - 6 - 2 * B
  let γ := min a g
  have hγ : 0 < γ := lt_min ha hgap
  obtain ⟨n, C, hC, herror⟩ := exists_expandingNonprincipal_observation a Q N ha ha1 hN hQ q hqb hq
    m hm P hP hQB (γ / 4) (by positivity)
  refine ⟨γ / 2, half_pos hγ, n, 2 * C, by positivity, ?_⟩
  intro L hL f
  have he := herror L hL f
  have hp := expandingOrderedPrincipal_energy_le a L.1 (N + 1) m L.2
    (expandingUnitTorusFunction a (N + 1 : ℕ) L.1 (q L))
    (expandingUnitTorusFunction a (N + 1 : ℕ) L.1 (q L)).continuous P hP (hQB L) f
  have hnorm := expandingEnergy_norm_sq a (N + 1 : ℕ) L.1 L.2 f
  have hl := mul_nonneg (sub_nonneg.mpr (min_le_left a g))
    (sq_nonneg ‖expandingLowEnergy a (N + 1 : ℕ) L.1 L.2 f‖)
  have hh := mul_nonneg (sub_nonneg.mpr (min_le_right a g))
    (sq_nonneg ‖expandingHighEnergy a (N + 1 : ℕ) L.1 L.2 f‖)
  change 0 ≤ (a - γ) * _ at hl
  change 0 ≤ (g - γ) * _ at hh
  unfold expandingNonprincipalEnergy at he
  dsimp only [B, g] at hh
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousResolventCircle
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.circleResolventMoment_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The resolvent contour operator

This is the contour operator on the circle used to split the actual linearized
time step.  Its action on eigenvectors is proved directly.  Idempotence and
finite rank are separate obligations; no spectral splitting is assumed here.
-/

open Complex Set MeasureTheory

namespace DefocusingNLS

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem commute_resolvent_of_commute (U T : E →L[ℂ] E) (hUT : Commute U T) {z : ℂ}
    (hz : z ∈ resolventSet ℂ T) : Commute U (resolvent T z) := by
  rw [spectrum.resolvent_eq hz]
  apply Commute.units_inv_right
  rw [hz.unit_spec]
  exact (Algebra.commute_algebraMap_right z U).sub_right hUT

omit [CompleteSpace E] in
theorem resolvent_first_identity (T : E →L[ℂ] E) {z w : ℂ}
    (hz : z ∈ resolventSet ℂ T) (hw : w ∈ resolventSet ℂ T) (hwz : w ≠ z) :
    resolvent T z * resolvent T w = (w - z)⁻¹ • (resolvent T z - resolvent T w) := by
  let Az := algebraMap ℂ (E →L[ℂ] E) z - T
  let Aw := algebraMap ℂ (E →L[ℂ] E) w - T
  have hzl : resolvent T z * Az = 1 := Ring.inverse_mul_cancel Az hz
  have hwr : Aw * resolvent T w = 1 := Ring.mul_inverse_cancel Aw hw
  have hdiff : Aw - Az = (w - z) • (1 : E →L[ℂ] E) := by
    calc
      Aw - Az = algebraMap ℂ (E →L[ℂ] E) w - algebraMap ℂ (E →L[ℂ] E) z := by
        dsimp only [Aw, Az]
        abel
      _ = _ := by rw [← map_sub, Algebra.algebraMap_eq_smul_one]
  have h : resolvent T z - resolvent T w =
      (w - z) • (resolvent T z * resolvent T w) := by
    calc
      resolvent T z - resolvent T w =
          resolvent T z * (Aw - Az) * resolvent T w := by
        rw [mul_sub, sub_mul, mul_assoc, hwr, mul_one, hzl, one_mul]
      _ = (w - z) • (resolvent T z * resolvent T w) := by
        rw [hdiff, mul_smul_comm, mul_one, smul_mul_assoc]
  rw [h, inv_smul_smul₀ (sub_ne_zero.mpr hwz)]

omit [CompleteSpace E] in
theorem resolvent_apply_eigenvector (T : E →L[ℂ] E) {lam z : ℂ} {x : E}
    (hx : T x = lam • x) (hz : z ∈ resolventSet ℂ T) (hlamz : z ≠ lam) :
    resolvent T z x = (z - lam)⁻¹ • x := by
  let A := algebraMap ℂ (E →L[ℂ] E) z - T
  have hA : IsUnit A := hz
  have hRA : (resolvent T z).comp A = ContinuousLinearMap.id ℂ E :=
    Ring.inverse_mul_cancel A hA
  have hAx : A x = (z - lam) • x := by
    change z • x - T x = (z - lam) • x
    rw [hx, sub_smul]
  have h := congrArg (fun L : E →L[ℂ] E => L x) hRA
  change resolvent T z (A x) = x at h
  rw [hAx, map_smul] at h
  calc
    resolvent T z x = (z - lam)⁻¹ • ((z - lam) • resolvent T z x) := by
      rw [inv_smul_smul₀ (sub_ne_zero.mpr hlamz)]
    _ = (z - lam)⁻¹ • x := by rw [h]

theorem circleIntegrable_resolvent (T : E →L[ℂ] E) {r : ℝ} (hr : 0 ≤ r)
    (hres : ∀ z : ℂ, ‖z‖ = r → z ∈ resolventSet ℂ T) :
    CircleIntegrable (resolvent T) 0 r := by
  apply ContinuousOn.circleIntegrable hr
  intro z hz
  apply ((spectrum.hasDerivAt_resolvent_const_left
    (hres z (by simpa only [Metric.mem_sphere, dist_zero_right] using hz))).continuousAt).continuousWithinAt

theorem circleResolventOperator_apply (T : E →L[ℂ] E) {r : ℝ} (hr : 0 ≤ r)
    (hres : ∀ z : ℂ, ‖z‖ = r → z ∈ resolventSet ℂ T) (x : E) :
    circleResolventOperator T r x =
      (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(0, r), resolvent T z x := by
  have hint := (circleIntegrable_resolvent T hr hres).out
  unfold circleResolventOperator
  rw [smul_apply, circleIntegral,
    ContinuousLinearMap.intervalIntegral_apply hint]
  rfl

theorem circleIntegral_map_clm {A F : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] [CompleteSpace A] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (L : A →L[ℂ] F)
    {f : ℂ → A} {c : ℂ} {r : ℝ} (hf : CircleIntegrable f c r) :
    (∮ z in C(c, r), L (f z)) = L (∮ z in C(c, r), f z) := by
  unfold circleIntegral
  simpa only [map_smul] using L.intervalIntegral_comp_comm hf.out

theorem circleResolventOperator_commute_of_commute (U T : E →L[ℂ] E)
    (hUT : Commute U T) {r : ℝ} (hr : 0 ≤ r)
    (hres : ∀ z : ℂ, ‖z‖ = r → z ∈ resolventSet ℂ T) :
    Commute U (circleResolventOperator T r) := by
  let A := E →L[ℂ] E
  have hint := circleIntegrable_resolvent T hr hres
  have hl := circleIntegral_map_clm (ContinuousLinearMap.mul ℂ A U) hint
  have hh := circleIntegral_map_clm ((ContinuousLinearMap.mul ℂ A).flip U) hint
  change (∮ z in C(0, r), U * resolvent T z) = U * (∮ z in C(0, r), resolvent T z) at hl
  change (∮ z in C(0, r), resolvent T z * U) = (∮ z in C(0, r), resolvent T z) * U at hh
  have he : (∮ z in C(0, r), U * resolvent T z) =
      ∮ z in C(0, r), resolvent T z * U := by
    apply circleIntegral.integral_congr hr
    intro z hz
    exact (commute_resolvent_of_commute U T hUT
      (hres z (by simpa only [Metric.mem_sphere, dist_zero_right] using hz))).eq
  rw [hl, hh] at he
  change U * ((2 * Real.pi * I : ℂ)⁻¹ • (∮ z in C(0, r), resolvent T z)) =
    ((2 * Real.pi * I : ℂ)⁻¹ • (∮ z in C(0, r), resolvent T z)) * U
  rw [mul_smul_comm, smul_mul_assoc, he]

theorem circleResolventOperator_eq_of_annulus (T : E →L[ℂ] E)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hres : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ R → z ∈ resolventSet ℂ T) :
    circleResolventOperator T R = circleResolventOperator T r := by
  have hc : ContinuousOn (resolvent T)
      (Metric.closedBall (0 : ℂ) R \ Metric.ball 0 r) := by
    intro z hz
    apply ((spectrum.hasDerivAt_resolvent_const_left (hres z ?_ ?_)).continuousAt).continuousWithinAt
    · simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hz.2
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1
  have hd : ∀ z ∈ (Metric.ball (0 : ℂ) R \ Metric.closedBall 0 r) \ (∅ : Set ℂ),
      DifferentiableAt ℂ (resolvent T) z := by
    intro z hz
    apply (spectrum.hasDerivAt_resolvent_const_left (hres z ?_ ?_)).differentiableAt
    · exact le_of_lt (by
        simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hz.1.2)
    · exact le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hz.1.1)
  unfold circleResolventOperator
  rw [Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    hr hrR Set.countable_empty hc hd]

theorem circleResolventOperator_eigenvector_inside (T : E →L[ℂ] E)
    {r : ℝ} (hr : 0 < r)
    (hres : ∀ z : ℂ, ‖z‖ = r → z ∈ resolventSet ℂ T)
    {lam : ℂ} {x : E} (hx : T x = lam • x) (hlam : ‖lam‖ < r) :
    circleResolventOperator T r x = x := by
  rw [circleResolventOperator_apply T hr.le hres]
  have heq : (∮ z in C(0, r), resolvent T z x) =
      ∮ z in C(0, r), (z - lam)⁻¹ • x := by
    apply circleIntegral.integral_congr hr.le
    intro z hz
    have hz' : ‖z‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
    apply resolvent_apply_eigenvector T hx (hres z hz')
    intro he
    have := congrArg norm he
    linarith
  rw [heq, circleIntegral.integral_smul_const,
    circleIntegral.integral_sub_inv_of_mem_ball
      (by simpa only [Metric.mem_ball, dist_zero_right] using hlam),
    inv_smul_smul₀ (by simp [Real.pi_ne_zero, I_ne_zero])]

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousResolventMoments
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Power decay on the range of the resolvent contour operator

Resolvent moments satisfy the exact recurrence obtained by multiplying by the
time-step operator.  A circle of radius less than one therefore gives a
geometric estimate on these moments and on powers applied to the contour range.
-/

open Complex Set

namespace DefocusingNLS

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem operator_mul_resolvent (T : E →L[ℂ] E) {z : ℂ}
    (hz : z ∈ resolventSet ℂ T) :
    T * resolvent T z = z • resolvent T z - 1 := by
  have h := Ring.mul_inverse_cancel (algebraMap ℂ (E →L[ℂ] E) z - T) hz
  change (algebraMap ℂ (E →L[ℂ] E) z - T) * resolvent T z = 1 at h
  rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
  apply eq_sub_iff_add_eq.mpr
  simpa only [add_comm] using (sub_eq_iff_eq_add.mp h).symm

theorem circleResolventMoment_succ (T : E →L[ℂ] E) {r : ℝ} (hr : 0 ≤ r)
    (hres : ∀ z : ℂ, ‖z‖ = r → z ∈ resolventSet ℂ T) (n : ℕ) :
    T * circleResolventMoment T r n = circleResolventMoment T r (n + 1) := by
  have hi (j : ℕ) : CircleIntegrable (fun z : ℂ => z ^ j • resolvent T z) 0 r := by
    apply ContinuousOn.circleIntegrable hr
    intro z hz
    have hzr : ‖z‖ = r := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hz
    exact ((continuousAt_id.pow j).smul
      (spectrum.hasDerivAt_resolvent_const_left (hres z hzr)).continuousAt).continuousWithinAt
  have hp : CircleIntegrable (fun z : ℂ => z ^ n • (1 : E →L[ℂ] E)) 0 r := by
    exact ((continuous_id.pow n).smul continuous_const).continuousOn.circleIntegrable hr
  have hz : (∮ z in C(0, r), z ^ n • (1 : E →L[ℂ] E)) = 0 := by
    rw [circleIntegral.integral_smul_const,
      (differentiable_id.pow n).diffContOnCl.circleIntegral_eq_zero hr, zero_smul]
  have hmap := circleIntegral_map_clm
    (ContinuousLinearMap.mul ℂ (E →L[ℂ] E) T) (hi n)
  change (∮ z in C(0, r), T * (z ^ n • resolvent T z)) =
    T * (∮ z in C(0, r), z ^ n • resolvent T z) at hmap
  unfold circleResolventMoment
  rw [mul_smul_comm, ← hmap]
  congr 1
  calc
    (∮ z in C(0, r), T * (z ^ n • resolvent T z)) =
        ∮ z in C(0, r), z ^ (n + 1) • resolvent T z - z ^ n • (1 : E →L[ℂ] E) := by
      apply circleIntegral.integral_congr hr
      intro z hz'
      have hzr : ‖z‖ = r := by
        simpa only [Metric.mem_sphere, dist_zero_right] using hz'
      dsimp only
      rw [mul_smul_comm, operator_mul_resolvent T (hres z hzr), smul_sub,
        smul_smul, pow_succ]
    _ = ∮ z in C(0, r), z ^ (n + 1) • resolvent T z := by
      rw [circleIntegral.integral_sub (hi (n + 1)) hp, hz, sub_zero]

theorem pow_mul_circleResolventOperator (T : E →L[ℂ] E) {r : ℝ} (hr : 0 ≤ r)
    (hres : ∀ z : ℂ, ‖z‖ = r → z ∈ resolventSet ℂ T) (n : ℕ) :
    T ^ n * circleResolventOperator T r = circleResolventMoment T r n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', mul_assoc, ih, circleResolventMoment_succ T hr hres]

theorem circleResolventMoment_norm_bound (T : E →L[ℂ] E) {r : ℝ} (hr : 0 ≤ r)
    (hres : ∀ z : ℂ, ‖z‖ = r → z ∈ resolventSet ℂ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖circleResolventMoment T r n‖ ≤ C * r ^ n := by
  have hc : ContinuousOn (resolvent T) (Metric.sphere (0 : ℂ) r) := by
    intro z hz
    exact ((spectrum.hasDerivAt_resolvent_const_left
      (hres z (by simpa only [Metric.mem_sphere, dist_zero_right] using hz))).continuousAt).continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hc
  let D := max B 0
  have hD : 0 ≤ D := le_max_right _ _
  refine ⟨‖(2 * Real.pi * I : ℂ)⁻¹‖ * (2 * Real.pi * r * D), by positivity, ?_⟩
  intro n
  have hint : ‖∮ z in C(0, r), z ^ n • resolvent T z‖ ≤
      2 * Real.pi * r * (r ^ n * D) := by
    apply circleIntegral.norm_integral_le_of_norm_le_const hr
    intro z hz
    have hzr : ‖z‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
    rw [norm_smul, norm_pow, hzr]
    exact mul_le_mul_of_nonneg_left ((hB z hz).trans (le_max_left _ _)) (pow_nonneg hr n)
  calc
    ‖circleResolventMoment T r n‖ = ‖(2 * Real.pi * I : ℂ)⁻¹‖ *
        ‖∮ z in C(0, r), z ^ n • resolvent T z‖ := norm_smul _ _
    _ ≤ ‖(2 * Real.pi * I : ℂ)⁻¹‖ * (2 * Real.pi * r * (r ^ n * D)) :=
      mul_le_mul_of_nonneg_left hint (norm_nonneg _)
    _ = (‖(2 * Real.pi * I : ℂ)⁻¹‖ * (2 * Real.pi * r * D)) * r ^ n := by ring

theorem pow_mul_circleResolventOperator_norm_bound (T : E →L[ℂ] E)
    {r : ℝ} (hr : 0 ≤ r)
    (hres : ∀ z : ℂ, ‖z‖ = r → z ∈ resolventSet ℂ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖T ^ n * circleResolventOperator T r‖ ≤ C * r ^ n := by
  simpa only [pow_mul_circleResolventOperator T hr hres] using
    circleResolventMoment_norm_bound T hr hres

theorem powers_on_circleResolvent_fixedSpace (T : E →L[ℂ] E)
    {r : ℝ} (hr : 0 ≤ r)
    (hres : ∀ z : ℂ, ‖z‖ = r → z ∈ resolventSet ℂ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ x : E,
      circleResolventOperator T r x = x → ‖(T ^ n) x‖ ≤ C * r ^ n * ‖x‖ := by
  obtain ⟨C, hC, hb⟩ := pow_mul_circleResolventOperator_norm_bound T hr hres
  refine ⟨C, hC, fun n x hx => ?_⟩
  calc
    ‖(T ^ n) x‖ = ‖(T ^ n * circleResolventOperator T r) x‖ := by
      change ‖(T ^ n) x‖ = ‖(T ^ n) (circleResolventOperator T r x)‖
      rw [hx]
    _ ≤ ‖T ^ n * circleResolventOperator T r‖ * ‖x‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * r ^ n * ‖x‖ := mul_le_mul_of_nonneg_right (hb n) (norm_nonneg x)

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCircleIdentity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The full resolvent contour of the contracting remainder

Outside the norm disk the resolvent contour equals the identity. The proof
uses its large-circle limit and the annulus theorem, without assuming a
spectral decomposition.
-/

open Complex Set Filter Topology Bornology

namespace DefocusingNLS

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem norm_lt_mem_resolvent (B : E →L[ℂ] E) {z : ℂ} (hz : ‖B‖ < ‖z‖) :
    z ∈ resolventSet ℂ B := by
  apply spectrum.mem_resolventSet_of_norm_lt_mul
  exact (mul_le_of_le_one_right (norm_nonneg B)
    (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := E))).trans_lt hz

theorem circleResolventOperator_eq_one (B : E →L[ℂ] E)
    {r : ℝ} (hr : ‖B‖ < r) : circleResolventOperator B r = 1 := by
  have hr0 : 0 < r := (norm_nonneg B).trans_lt hr
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  have hlim : Tendsto (fun z : ℂ => B * resolvent B z) (cobounded ℂ) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := B)).mul (spectrum.resolvent_tendsto_cobounded B)
  have hlimNorm : Tendsto (fun z : ℂ => ‖B * resolvent B z‖)
      (cobounded ℂ) (𝓝 0) := by simpa only [norm_zero] using hlim.norm
  have hsmall : ∀ᶠ z : ℂ in cobounded ℂ, ‖B * resolvent B z‖ < ε :=
    hlimNorm.eventually (gt_mem_nhds hε)
  obtain ⟨M, -, hM⟩ := atTop_basis_Ioi.cobounded_of_norm.eventually_iff.mp hsmall
  let R : ℝ := max (r + 1) (M + 1)
  have hrR : r < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hMR : M < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hR0 : 0 < R := hr0.trans hrR
  have hres (z : ℂ) (hz : ‖z‖ = R) : z ∈ resolventSet ℂ B :=
    norm_lt_mem_resolvent B (hr.trans (hrR.trans_le hz.ge))
  have hEq := circleResolventOperator_eq_of_annulus B hr0 hrR.le
    (fun z hz _ => norm_lt_mem_resolvent B (hr.trans_le hz))
  have hsimple : (2 * Real.pi * I : ℂ)⁻¹ •
      (∮ z in C(0, R), z⁻¹ • (1 : E →L[ℂ] E)) = 1 := by
    rw [circleIntegral.integral_smul_const]
    have hscalar : (∮ z in C(0, R), z⁻¹) = 2 * Real.pi * I := by
      simpa only [sub_zero] using
        (circleIntegral.integral_sub_inv_of_mem_ball
          (c := (0 : ℂ)) (w := 0) (Metric.mem_ball_self hR0))
    rw [hscalar, inv_smul_smul₀ (by simp [Real.pi_ne_zero, I_ne_zero])]
  have hi : CircleIntegrable (fun z : ℂ => z⁻¹ • (1 : E →L[ℂ] E)) 0 R := by
    apply ContinuousOn.circleIntegrable hR0.le
    intro z hz
    have hzr : ‖z‖ = R := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp (by rwa [hzr])
    exact ((continuousAt_id.inv₀ hz0).smul continuousAt_const).continuousWithinAt
  have hdiff : circleResolventOperator B R - 1 =
      (2 * Real.pi * I : ℂ)⁻¹ •
        (∮ z in C(0, R), resolvent B z - z⁻¹ • (1 : E →L[ℂ] E)) := by
    rw [circleIntegral.integral_sub (circleIntegrable_resolvent B hR0.le hres) hi,
      smul_sub, hsimple]
    rfl
  have hnorm : ‖circleResolventOperator B R - 1‖ ≤ ε := by
    rw [hdiff]
    have hb : ‖(2 * Real.pi * I : ℂ)⁻¹ •
        (∮ z in C(0, R), resolvent B z - z⁻¹ • (1 : E →L[ℂ] E))‖ ≤ R * (ε / R) := by
      apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR0.le
      intro z hz
      have hzr : ‖z‖ = R := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
      have hz0 : z ≠ 0 := norm_pos_iff.mp (by rwa [hzr])
      have he : resolvent B z - z⁻¹ • (1 : E →L[ℂ] E) =
          z⁻¹ • (B * resolvent B z) := by
        rw [operator_mul_resolvent B (hres z hzr), smul_sub, inv_smul_smul₀ hz0]
      rw [he, norm_smul, norm_inv, hzr, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hM (x := z) (by change M < ‖z‖; simpa only [hzr] using hMR)).le (inv_nonneg.mpr hR0.le)
    simpa only [mul_div_cancel₀ _ hR0.ne'] using hb
  simpa only [zero_add, hEq] using hnorm

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDoubleCircle
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exchanging the two compact contour integrals

Only centered circles are needed for the time-step spectral projection.
-/

open Complex Set MeasureTheory

namespace DefocusingNLS

theorem circleIntegral_swap {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] [CompleteSpace A] {f : ℂ × ℂ → A} {r R : ℝ}
    (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hf : ContinuousOn f (Metric.sphere 0 r ×ˢ Metric.sphere 0 R)) :
    (∮ z in C(0, r), ∮ w in C(0, R), f (z, w)) =
      ∮ w in C(0, R), ∮ z in C(0, r), f (z, w) := by
  let g : ℝ × ℝ → A := fun p =>
    (deriv (circleMap 0 r) p.1 * deriv (circleMap 0 R) p.2) •
      f (circleMap 0 r p.1, circleMap 0 R p.2)
  have hmap : Continuous (fun p : ℝ × ℝ => (circleMap 0 r p.1, circleMap 0 R p.2)) := by
    fun_prop
  have hg : ContinuousOn g (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) := by
    apply ContinuousOn.smul
    · simp only [deriv_circleMap]
      fun_prop
    · apply hf.comp hmap.continuousOn
      intro p _
      exact ⟨circleMap_mem_sphere 0 hr p.1, circleMap_mem_sphere 0 hR p.2⟩
  have hi : IntegrableOn g (Set.uIoc 0 (2 * Real.pi) ×ˢ Set.uIoc 0 (2 * Real.pi)) := by
    apply (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    simpa only [Set.uIoc_of_le Real.two_pi_pos.le] using
      Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hswap := MeasureTheory.intervalIntegral_intervalIntegral_swap
    (F := fun θ φ => g (θ, φ)) hi
  simpa only [circleIntegral, ← intervalIntegral.integral_smul, smul_smul, g,
    mul_comm (deriv (circleMap 0 R) _) (deriv (circleMap 0 r) _)] using hswap

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCircleProjection
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
attribute [-simp] _root_.OAI.DefocusingNLS.circleResolventMoment_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Nested resolvent circles

The product identity is obtained from the resolvent identity and two scalar
Cauchy integrals. It supplies idempotence once nearby resolvent circles are
identified by the annulus theorem.
-/

open Complex Set

namespace DefocusingNLS

private theorem circleIntegral_inverse_left_outside {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    {r : ℝ} (hr : 0 ≤ r) {w : ℂ} (hw : r < ‖w‖) (x : A) :
    (∮ z in C(0, r), (w - z)⁻¹ • x) = 0 := by
  have hn (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) r) : w - z ≠ 0 := by
    have hz' : ‖z‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    intro he
    rw [← sub_eq_zero.mp he] at hz'
    exact (not_le_of_gt hw) hz'
  have hd : DifferentiableOn ℂ (fun z : ℂ => (w - z)⁻¹ • x)
      (Metric.closedBall (0 : ℂ) r) := by
    intro z hz
    exact ((((differentiableAt_const w).sub differentiableAt_id).inv (hn z hz)).smul
      (differentiableAt_const x)).differentiableWithinAt
  exact (hd.diffContOnCl_ball (Subset.refl _)).circleIntegral_eq_zero hr

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem finiteDimensional_range_of_compact_projection (P : E →L[ℂ] E)
    (hP : IsIdempotentElem P) (hc : IsCompactOperator P) :
    FiniteDimensional ℂ P.range := by
  have hclosed := ContinuousLinearMap.IsIdempotentElem.isClosed_range hP
  have hkeep : ∀ x ∈ P.range, P.toLinearMap x ∈ P.range :=
    fun x _ => ⟨x, rfl⟩
  have hr := IsCompactOperator.restrict (f := P.toLinearMap) hc hkeep hclosed
  apply FiniteDimensional.of_isCompactOperator_id (𝕜 := ℂ)
  convert hr using 1
  all_goals try with_reducible_and_instances rfl
  funext x
  apply Subtype.ext
  obtain ⟨y, hy⟩ := x.property
  change (x : E) = P (x : E)
  rw [← hy]
  exact (congrArg (fun L : E →L[ℂ] E => L y) hP).symm

private theorem resolvent_continuousOn_circle (T : E →L[ℂ] E) {r : ℝ}
    (hres : ∀ z : ℂ, ‖z‖ = r → z ∈ resolventSet ℂ T) :
    ContinuousOn (resolvent T) (Metric.sphere (0 : ℂ) r) := by
  intro z hz
  exact ((spectrum.hasDerivAt_resolvent_const_left (hres z
    (by simpa only [Metric.mem_sphere, dist_zero_right] using hz))).continuousAt).continuousWithinAt

theorem circleResolventOperator_mul_nested (T : E →L[ℂ] E)
    {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hresr : ∀ z : ℂ, ‖z‖ = r → z ∈ resolventSet ℂ T)
    (hresR : ∀ z : ℂ, ‖z‖ = R → z ∈ resolventSet ℂ T) :
    circleResolventOperator T r * circleResolventOperator T R =
      circleResolventOperator T r := by
  let A := E →L[ℂ] E
  let c : ℂ := 2 * Real.pi * I
  let Qr : A := ∮ z in C(0, r), resolvent T z
  let QR : A := ∮ w in C(0, R), resolvent T w
  let H : ℂ → A := fun z => ∮ w in C(0, R), (w - z)⁻¹ • resolvent T w
  have hR : 0 ≤ R := hr.trans hrR.le
  have hcr := resolvent_continuousOn_circle T hresr
  have hcR := resolvent_continuousOn_circle T hresR
  have hir := circleIntegrable_resolvent T hr hresr
  have hiR := circleIntegrable_resolvent T hR hresR
  have hn {z w : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) r)
      (hw : w ∈ Metric.sphere (0 : ℂ) R) : w ≠ z := by
    have hzr : ‖z‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
    have hwR : ‖w‖ = R := by simpa only [Metric.mem_sphere, dist_zero_right] using hw
    intro he
    rw [he, hzr] at hwR
    exact hrR.ne hwR
  have hinner (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) r) :
      H z = c • resolvent T z - resolvent T z * QR := by
    have hzr : ‖z‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
    have hinv : ContinuousOn (fun w : ℂ => (w - z)⁻¹) (Metric.sphere 0 R) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun w hw => sub_ne_zero.mpr (hn hz hw)
    have hif : CircleIntegrable (fun w : ℂ => (w - z)⁻¹ • resolvent T z) 0 R :=
      (hinv.smul continuousOn_const).circleIntegrable hR
    have hig : CircleIntegrable (fun w : ℂ => (w - z)⁻¹ • resolvent T w) 0 R :=
      (hinv.smul hcR).circleIntegrable hR
    have he : resolvent T z * QR = c • resolvent T z - H z := by
      calc
        resolvent T z * QR = ∮ w in C(0, R), resolvent T z * resolvent T w := by
          have hmap := circleIntegral_map_clm
            (ContinuousLinearMap.mul ℂ A (resolvent T z)) hiR
          change (∮ w in C(0, R), resolvent T z * resolvent T w) =
            resolvent T z * QR at hmap
          exact hmap.symm
        _ = ∮ w in C(0, R), (w - z)⁻¹ • resolvent T z -
            (w - z)⁻¹ • resolvent T w := by
          apply circleIntegral.integral_congr hR
          intro w hw
          have hwR : ‖w‖ = R := by simpa only [Metric.mem_sphere, dist_zero_right] using hw
          dsimp only
          rw [resolvent_first_identity T (hresr z hzr) (hresR w hwR) (hn hz hw), smul_sub]
        _ = c • resolvent T z - H z := by
          rw [circleIntegral.integral_sub hif hig, circleIntegral.integral_smul_const,
            circleIntegral.integral_sub_inv_of_mem_ball
              (by simpa only [Metric.mem_ball, dist_zero_right, hzr] using hrR)]
    exact (eq_sub_iff_add_eq.mpr (by
      have hh := eq_sub_iff_add_eq.mp he
      simpa only [add_comm] using hh))
  have hgc : ContinuousOn (fun p : ℂ × ℂ => (p.2 - p.1)⁻¹ • resolvent T p.2)
      (Metric.sphere (0 : ℂ) r ×ˢ Metric.sphere (0 : ℂ) R) := by
    intro p hp
    have hs : ContinuousAt (fun p : ℂ × ℂ => (p.2 - p.1)⁻¹) p :=
      (continuous_snd.sub continuous_fst).continuousAt.inv₀
        (sub_ne_zero.mpr (hn hp.1 hp.2))
    have hres : ContinuousAt (fun p : ℂ × ℂ => resolvent T p.2) p :=
      (spectrum.hasDerivAt_resolvent_const_left (hresR p.2
        (by simpa only [Metric.mem_sphere, dist_zero_right] using hp.2))).continuousAt.comp
          continuous_snd.continuousAt
    exact (hs.smul hres).continuousWithinAt
  have hHzero : (∮ z in C(0, r), H z) = 0 := by
    change (∮ z in C(0, r), ∮ w in C(0, R), (w - z)⁻¹ • resolvent T w) = 0
    rw [circleIntegral_swap hr hR hgc]
    calc
      (∮ w in C(0, R), ∮ z in C(0, r), (w - z)⁻¹ • resolvent T w) =
          ∮ w in C(0, R), (0 : A) := by
        apply circleIntegral.integral_congr hR
        intro w hw
        apply circleIntegral_inverse_left_outside hr
        have hwR : ‖w‖ = R := by simpa only [Metric.mem_sphere, dist_zero_right] using hw
        simpa only [hwR] using hrR
      _ = 0 := by simp [circleIntegral]
  have hic : CircleIntegrable (fun z => c • resolvent T z) 0 r := by
    apply ContinuousOn.circleIntegrable hr
    intro z hz
    exact ((show ContinuousAt (fun _ : ℂ => c) z from continuousAt_const).smul
      (spectrum.hasDerivAt_resolvent_const_left (hresr z
        (by simpa only [Metric.mem_sphere, dist_zero_right] using hz))).continuousAt).continuousWithinAt
  have hip : CircleIntegrable (fun z => resolvent T z * QR) 0 r :=
    (hcr.mul continuousOn_const).circleIntegrable hr
  have he := circleIntegral.integral_congr hr hinner
  have hmap := circleIntegral_map_clm ((ContinuousLinearMap.mul ℂ A).flip QR) hir
  change (∮ z in C(0, r), resolvent T z * QR) = Qr * QR at hmap
  rw [he, circleIntegral.integral_sub hic hip, circleIntegral.integral_smul, hmap] at hHzero
  have hp : Qr * QR = c • Qr := (sub_eq_zero.mp hHzero).symm
  have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, I_ne_zero]
  change (c⁻¹ • Qr) * (c⁻¹ • QR) = c⁻¹ • Qr
  rw [smul_mul_smul_comm, hp, smul_smul]
  congr 1
  field_simp

theorem circleResolventOperator_idempotent_of_annulus (T : E →L[ℂ] E)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hres : ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ R → z ∈ resolventSet ℂ T) :
    circleResolventOperator T r * circleResolventOperator T r =
      circleResolventOperator T r := by
  have he := circleResolventOperator_eq_of_annulus T hr hrR.le hres
  calc
    circleResolventOperator T r * circleResolventOperator T r =
        circleResolventOperator T r * circleResolventOperator T R := by rw [he]
    _ = circleResolventOperator T r := circleResolventOperator_mul_nested T hr.le hrR
      (fun z hz => hres z hz.ge (hz.le.trans hrR.le))
      (fun z hz => hres z (hrR.le.trans hz.ge) hz.le)

/-- A compact spectrum disjoint from a circle is disjoint from a slightly
larger closed annulus as well. -/
theorem exists_resolvent_annulus (T : E →L[ℂ] E) {r : ℝ}
    (hres : ∀ z : ℂ, ‖z‖ = r → z ∈ resolventSet ℂ T) :
    ∃ R : ℝ, r < R ∧
      ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ ≤ R → z ∈ resolventSet ℂ T := by
  let S : Set ℝ := norm '' spectrum ℂ T
  have hclosed : IsClosed S := ((spectrum.isCompact T).image continuous_norm).isClosed
  have hrS : r ∉ S := by
    rintro ⟨z, hz, hzr⟩
    exact (spectrum.notMem_iff.mpr (hres z hzr)) hz
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds hrS)
  refine ⟨r + ε / 2, by linarith, fun z hz hR => ?_⟩
  apply spectrum.notMem_iff.mp
  intro hspec
  have hn : ‖z‖ ∈ Metric.ball r ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz)]
    linarith
  exact hball hn ⟨z, hspec, rfl⟩

theorem circleResolventOperator_idempotent (T : E →L[ℂ] E)
    {r : ℝ} (hr : 0 < r)
    (hres : ∀ z : ℂ, ‖z‖ = r → z ∈ resolventSet ℂ T) :
    IsIdempotentElem (circleResolventOperator T r) := by
  obtain ⟨R, hrR, hR⟩ := exists_resolvent_annulus T hres
  exact circleResolventOperator_idempotent_of_annulus T hr hrR hR

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCompactResolvent
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compactness of the resolvent-contour perturbation

The compact-operator subspace is closed. Integrating a continuous curve in
that subspace therefore still gives a compact operator. The second resolvent
identity applies this fact to the exact compact perturbation of the time step.
-/

open Complex Set

namespace DefocusingNLS

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem isCompactOperator_circleIntegral {f : ℂ → E →L[ℂ] E} {c : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hf : ContinuousOn f (Metric.sphere c r))
    (hc : ∀ z, IsCompactOperator (f z)) :
    IsCompactOperator (show E →L[ℂ] E from ∮ z in C(c, r), f z) := by
  let K := compactOperator (RingHom.id ℂ) E E
  have hclosed : IsClosed (K : Set (E →L[ℂ] E)) :=
    isClosed_setOfPred_isCompactOperator
  let : CompleteSpace K := hclosed.completeSpace_coe
  let g : ℂ → K := fun z => ⟨f z, hc z⟩
  have hg : ContinuousOn g (Metric.sphere c r) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuousOn_iff_continuous_domRestrict.mp hf).subtype_mk
      (fun z => hc z)
  have hi := hg.circleIntegrable hr
  have he := circleIntegral_map_clm K.subtypeL hi
  change (∮ z in C(c, r), f z) =
    ((∮ z in C(c, r), g z : K) : E →L[ℂ] E) at he
  rw [he]
  exact (∮ z in C(c, r), g z : K).property

theorem circleResolventOperator_sub_isCompact (T B : E →L[ℂ] E)
    (hc : IsCompactOperator (T - B)) {r : ℝ} (hr : 0 ≤ r)
    (hT : ∀ z : ℂ, ‖z‖ = r → z ∈ resolventSet ℂ T)
    (hB : ∀ z : ℂ, ‖z‖ = r → z ∈ resolventSet ℂ B) :
    IsCompactOperator (circleResolventOperator T r - circleResolventOperator B r) := by
  let f : ℂ → E →L[ℂ] E := fun z => resolvent T z * (T - B) * resolvent B z
  have hct : ContinuousOn (resolvent T) (Metric.sphere (0 : ℂ) r) := by
    intro z hz
    exact ((spectrum.hasDerivAt_resolvent_const_left (hT z
      (by simpa only [Metric.mem_sphere, dist_zero_right] using hz))).continuousAt).continuousWithinAt
  have hcb : ContinuousOn (resolvent B) (Metric.sphere (0 : ℂ) r) := by
    intro z hz
    exact ((spectrum.hasDerivAt_resolvent_const_left (hB z
      (by simpa only [Metric.mem_sphere, dist_zero_right] using hz))).continuousAt).continuousWithinAt
  have hcf : ContinuousOn f (Metric.sphere (0 : ℂ) r) :=
    (hct.mul continuousOn_const).mul hcb
  have hcompact (z : ℂ) : IsCompactOperator (f z) := by
    exact (hc.clm_comp (resolvent T z)).comp_clm (resolvent B z)
  have hi := isCompactOperator_circleIntegral hr hcf hcompact
  have he : (∮ z in C(0, r), f z) =
      (∮ z in C(0, r), resolvent T z) - ∮ z in C(0, r), resolvent B z := by
    rw [← circleIntegral.integral_sub
      (circleIntegrable_resolvent T hr hT) (circleIntegrable_resolvent B hr hB)]
    apply circleIntegral.integral_congr hr
    intro z hz
    have hzr : ‖z‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
    exact (spectrum.resolvent_sub_resolvent (hT z hzr) (hB z hzr)).symm
  rw [he] at hi
  simpa only [circleResolventOperator, ← smul_sub, ← FunLike.coe_smul] using
    hi.smul (2 * Real.pi * I : ℂ)⁻¹

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFiniteRankResolvent
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The finite-rank resolvent formula

The time-step decomposition reduces invertibility to the finite-dimensional
factor. This algebraic identity is used with the actual finite-rank factor;
it makes no spectral or evolution assumption.
-/

namespace DefocusingNLS

section

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem finiteRankResolvent_left (A R : E →L[𝕜] E) (U : F →L[𝕜] E)
    (V : E →L[𝕜] F) (W : F →L[𝕜] F)
    (hAR : A.comp R = ContinuousLinearMap.id 𝕜 E)
    (hDW : (ContinuousLinearMap.id 𝕜 F - V.comp (R.comp U)).comp W =
      ContinuousLinearMap.id 𝕜 F) :
    (A - U.comp V).comp (finiteRankResolvent R U V W) =
      ContinuousLinearMap.id 𝕜 E := by
  have hARx (x : E) : A (R x) = x :=
    congrArg (fun L : E →L[𝕜] E => L x) hAR
  ext x
  have hDx : W (V (R x)) - V (R (U (W (V (R x))))) = V (R x) :=
    congrArg (fun L : F →L[𝕜] F => L (V (R x))) hDW
  have hU := congrArg U hDx
  rw [map_sub, sub_eq_iff_eq_add] at hU
  change A (R x + R (U (W (V (R x))))) -
    U (V (R x + R (U (W (V (R x)))))) = x
  simp only [map_add, hARx]
  rw [← hU]
  abel

theorem finiteRankResolvent_right (A R : E →L[𝕜] E) (U : F →L[𝕜] E)
    (V : E →L[𝕜] F) (W : F →L[𝕜] F)
    (hRA : R.comp A = ContinuousLinearMap.id 𝕜 E)
    (hWD : W.comp (ContinuousLinearMap.id 𝕜 F - V.comp (R.comp U)) =
      ContinuousLinearMap.id 𝕜 F) :
    (finiteRankResolvent R U V W).comp (A - U.comp V) =
      ContinuousLinearMap.id 𝕜 E := by
  have hRAx (x : E) : R (A x) = x :=
    congrArg (fun L : E →L[𝕜] E => L x) hRA
  ext x
  have hWx : W (V x - V (R (U (V x)))) = V x :=
    congrArg (fun L : F →L[𝕜] F => L (V x)) hWD
  change R (A x - U (V x)) + R (U (W (V (R (A x - U (V x)))))) = x
  simp only [map_sub R, hRAx, map_sub V]
  rw [hWx]
  abel

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFiniteRankCriterion
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Invertibility reduces to the actual finite-dimensional remainder

This is the finite-dimensional Schur complement of the checked resolvent
formula. It will be applied to a contraction plus the actual finite-rank
remainder of the linearized time step.
-/

namespace DefocusingNLS

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

local instance instCompleteSpace_solutions : CompleteSpace F := FiniteDimensional.complete ℂ F

theorem finiteRank_isUnit_iff (A : E →L[ℂ] E) (U : F →L[ℂ] E)
    (V : E →L[ℂ] F) (hA : IsUnit A) :
    IsUnit (A - U.comp V) ↔
      IsUnit (ContinuousLinearMap.id ℂ F - V.comp ((Ring.inverse A).comp U)) := by
  let R := Ring.inverse A
  let D := ContinuousLinearMap.id ℂ F - V.comp (R.comp U)
  have hAR : A.comp R = ContinuousLinearMap.id ℂ E := Ring.mul_inverse_cancel A hA
  have hRA : R.comp A = ContinuousLinearMap.id ℂ E := Ring.inverse_mul_cancel A hA
  have hARx (x : E) : A (R x) = x :=
    congrArg (fun L : E →L[ℂ] E => L x) hAR
  constructor
  · intro hS
    have hSinj := (ContinuousLinearMap.isUnit_iff_bijective.mp hS).1
    have hDinj : Function.Injective D := by
      intro x y hxy
      have hz : D (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      change x - y - V (R (U (x - y))) = 0 at hz
      have hw : x - y = V (R (U (x - y))) := sub_eq_zero.mp hz
      have hU := congrArg U hw
      have hs : (A - U.comp V) (R (U (x - y))) = 0 := by
        change A (R (U (x - y))) - U (V (R (U (x - y)))) = 0
        rw [hARx]
        exact sub_eq_zero.mpr hU
      have hr : R (U (x - y)) = 0 := hSinj (hs.trans (map_zero _).symm)
      have hw0 : x - y = 0 := hw.trans (by rw [hr, map_zero])
      exact sub_eq_zero.mp hw0
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr
      ⟨hDinj, LinearMap.injective_iff_surjective.mp hDinj⟩
  · intro hD
    let W := Ring.inverse D
    have hDW : D.comp W = ContinuousLinearMap.id ℂ F := Ring.mul_inverse_cancel D hD
    have hWD : W.comp D = ContinuousLinearMap.id ℂ F := Ring.inverse_mul_cancel D hD
    have hleft := finiteRankResolvent_left A R U V W hAR hDW
    have hright := finiteRankResolvent_right A R U V W hRA hWD
    exact ⟨⟨A - U.comp V, finiteRankResolvent R U V W, hleft, hright⟩, rfl⟩

/-- The only obstruction is the determinant on the finite-dimensional range. -/
theorem finiteRank_isUnit_iff_det_ne_zero (A : E →L[ℂ] E) (U : F →L[ℂ] E)
    (V : E →L[ℂ] F) (hA : IsUnit A) :
    IsUnit (A - U.comp V) ↔
      (ContinuousLinearMap.id ℂ F - V.comp ((Ring.inverse A).comp U)).det ≠ 0 := by
  rw [finiteRank_isUnit_iff A U V hA, ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap,
    LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Outside the spectrum of the contracting part, the spectral problem is finite-dimensional. -/
theorem finiteRank_spectrum_iff_det_zero (B : E →L[ℂ] E) (U : F →L[ℂ] E)
    (V : E →L[ℂ] F) (z : ℂ) (hz : z ∈ resolventSet ℂ B) :
    z ∈ spectrum ℂ (B + U.comp V) ↔
      (ContinuousLinearMap.id ℂ F - V.comp ((resolvent B z).comp U)).det = 0 := by
  have he : algebraMap ℂ (E →L[ℂ] E) z - (B + U.comp V) =
      (algebraMap ℂ (E →L[ℂ] E) z - B) - U.comp V := by abel
  rw [spectrum.mem_iff, he]
  have h := finiteRank_isUnit_iff_det_ne_zero
    (algebraMap ℂ (E →L[ℂ] E) z - B) U V hz
  simpa only [resolvent, not_not] using not_congr h

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFiniteRankAnalytic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Holomorphic finite-dimensional obstruction for the linearized step

The Schur determinant is holomorphic on the resolvent of the contracting
part. This is the scalar analytic function used to isolate the remaining
spectral points of the actual finite-rank decomposition.
-/

namespace DefocusingNLS

private theorem matrix_det_analyticAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℂ → Matrix ι ι ℂ) (z : ℂ)
    (hM : ∀ i j, AnalyticAt ℂ (fun w => M w i j) z) :
    AnalyticAt ℂ (fun w => (M w).det) z := by
  simp_rw [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro i _
  exact hM (σ i) i

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

local instance instCompleteSpace_solutions_1_rb0d109_1 : CompleteSpace F := FiniteDimensional.complete ℂ F
theorem finiteDimensional_det_analyticAt (D : ℂ → F →L[ℂ] F) (z : ℂ)
    (hD : AnalyticAt ℂ D z) : AnalyticAt ℂ (fun w => (D w).det) z := by
  let b := Module.finBasis ℂ F
  have hentry (i j : Fin (Module.finrank ℂ F)) :
      AnalyticAt ℂ (fun w => LinearMap.toMatrix b b (D w).toLinearMap i j) z := by
    let L := ((b.coord i).toContinuousLinearMap).comp
      (ContinuousLinearMap.apply ℂ F (b j))
    simpa only [Function.comp_def, L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, LinearMap.toMatrix_apply]
      using! (L.analyticAt (D z)).comp hD
  have h := matrix_det_analyticAt
    (fun w => LinearMap.toMatrix b b (D w).toLinearMap) z hentry
  simpa only [LinearMap.det_toMatrix] using h

theorem operator_resolvent_analyticAt (B : E →L[ℂ] E) (z : ℂ)
    (hz : z ∈ resolventSet ℂ B) : AnalyticAt ℂ (resolvent B) z := by
  let A := fun w : ℂ => w • (1 : E →L[ℂ] E) - B
  have hA : AnalyticAt ℂ A z :=
    ((analyticAt_id : AnalyticAt ℂ (fun w : ℂ => w) z).smul
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : E →L[ℂ] E)) z)).sub
        analyticAt_const
  have hunit : IsUnit (A z) := by
    have hu : IsUnit (algebraMap ℂ (E →L[ℂ] E) z - B) := hz
    simpa only [A, Algebra.algebraMap_eq_smul_one] using hu
  have hi : AnalyticAt ℂ Ring.inverse (A z) := by
    convert! (analyticAt_inverse (𝕜 := ℂ) hunit.unit) using 1
    all_goals try with_reducible_and_instances rfl
  convert! hi.comp hA using 1
  all_goals try with_reducible_and_instances rfl

theorem finiteRank_determinant_analyticAt (B : E →L[ℂ] E) (U : F →L[ℂ] E)
    (V : E →L[ℂ] F) (z : ℂ) (hz : z ∈ resolventSet ℂ B) :
    AnalyticAt ℂ (fun w =>
      (ContinuousLinearMap.id ℂ F - V.comp ((resolvent B w).comp U)).det) z := by
  let K : (E →L[ℂ] E) →L[ℂ] (F →L[ℂ] F) :=
    (ContinuousLinearMap.compL ℂ F E F V).comp
      ((ContinuousLinearMap.compL ℂ F E E).flip U)
  have hR := operator_resolvent_analyticAt B z hz
  have hK := (K.analyticAt (resolvent B z)).comp hR
  exact finiteDimensional_det_analyticAt _ z (analyticAt_const.sub hK)

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFiniteRankLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The finite-dimensional obstruction tends to one at infinity

The same exact determinant that detects the exceptional spectrum is not
identically zero: the ambient resolvent tends to zero in operator norm.
-/

open Filter Topology Bornology

namespace DefocusingNLS

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem finiteRank_determinant_tendsto_one (B : E →L[ℂ] E) (U : F →L[ℂ] E)
    (V : E →L[ℂ] F) :
    Tendsto (fun w : ℂ =>
      (ContinuousLinearMap.id ℂ F - V.comp ((resolvent B w).comp U)).det)
      (cobounded ℂ) (𝓝 1) := by
  let K : (E →L[ℂ] E) →L[ℂ] (F →L[ℂ] F) :=
    (ContinuousLinearMap.compL ℂ F E F V).comp
      ((ContinuousLinearMap.compL ℂ F E E).flip U)
  have hR := spectrum.resolvent_tendsto_cobounded (𝕜 := ℂ) B
  have hK := (K.continuous.tendsto 0).comp hR
  have hD : Tendsto (fun w : ℂ => ContinuousLinearMap.id ℂ F - K (resolvent B w))
      (cobounded ℂ) (𝓝 (ContinuousLinearMap.id ℂ F)) := by
    simpa only [Function.comp_def, map_zero, sub_zero] using
      (tendsto_const_nhds (x := ContinuousLinearMap.id ℂ F)).sub hK
  have hd := ContinuousLinearMap.continuous_det.continuousAt.tendsto.comp hD
  have hid : (ContinuousLinearMap.id ℂ F).det = 1 := LinearMap.det_id
  rw [hid] at hd
  simpa only [Function.comp_def, K, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply] using hd

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFiniteRankFactor
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Canonical finite-dimensional factor of the actual finite-rank remainder

The factor space is the range of the remainder already constructed from
the evolution. No auxiliary factorization or spectral hypothesis is needed.
-/

open Filter Topology Bornology

namespace DefocusingNLS

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem finiteRank_range_factorization (K : E →L[ℂ] E) :
    (LinearMap.range K.toLinearMap).subtypeL.comp (finiteRankRangeMap K) = K := by
  ext x
  rfl

theorem finiteRankSchurDet_analyticAt (B K : E →L[ℂ] E)
    (hK : FiniteDimensional ℂ (LinearMap.range K.toLinearMap))
    (z : ℂ) (hz : z ∈ resolventSet ℂ B) :
    AnalyticAt ℂ (finiteRankSchurDet B K) z := by
  let : FiniteDimensional ℂ (LinearMap.range K.toLinearMap) := hK
  exact finiteRank_determinant_analyticAt B
    (LinearMap.range K.toLinearMap).subtypeL (finiteRankRangeMap K) z hz

theorem finiteRankSchurDet_tendsto_one (B K : E →L[ℂ] E) :
    Tendsto (finiteRankSchurDet B K) (cobounded ℂ) (𝓝 1) := by
  exact finiteRank_determinant_tendsto_one B
    (LinearMap.range K.toLinearMap).subtypeL (finiteRankRangeMap K)

theorem finiteRankSchurDet_spectrum_iff (B K : E →L[ℂ] E)
    (hK : FiniteDimensional ℂ (LinearMap.range K.toLinearMap))
    (z : ℂ) (hz : z ∈ resolventSet ℂ B) :
    z ∈ spectrum ℂ (B + K) ↔ finiteRankSchurDet B K z = 0 := by
  let : FiniteDimensional ℂ (LinearMap.range K.toLinearMap) := hK
  simpa only [finiteRank_range_factorization, finiteRankSchurDet] using
    finiteRank_spectrum_iff_det_zero B (LinearMap.range K.toLinearMap).subtypeL
      (finiteRankRangeMap K) z hz

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFiniteRankDiscrete
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finitely many exceptional spectral values outside a larger disk

The finite-dimensional determinant is nonzero near infinity. The identity
principle on the exterior disk makes its zeros discrete, and compactness
of the ambient spectrum makes every outer portion finite.
-/

open Set Filter Topology Bornology

namespace DefocusingNLS

private theorem complex_norm_exterior_preconnected (q : ℝ) (hq : 0 ≤ q) :
    IsPreconnected {z : ℂ | q < ‖z‖} := by
  let f : ℝ × ℂ → ℂ := fun p => p.1 • p.2
  have hi : f '' (Ioi q ×ˢ Metric.sphere (0 : ℂ) 1) = {z : ℂ | q < ‖z‖} := by
    ext z
    constructor
    · rintro ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩
      have hr0 : 0 < r := hq.trans_lt hr
      have hu1 : ‖u‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hu
      change q < ‖r • u‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hu1, mul_one]
      exact hr
    · intro hz
      have hz0 : 0 < ‖z‖ := hq.trans_lt hz
      refine ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨hz, ?_⟩, ?_⟩
      · simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos hz0, inv_mul_cancel₀ hz0.ne']
      · dsimp only [f]
        rw [smul_smul, mul_inv_cancel₀ hz0.ne', one_smul]
  rw [← hi]
  apply (isPreconnected_Ioi.prod
    (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ) 1)).image
  fun_prop

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private theorem exterior_mem_resolvent (B : E →L[ℂ] E) {z : ℂ} (hz : ‖B‖ < ‖z‖) :
    z ∈ resolventSet ℂ B := by
  apply spectrum.mem_resolventSet_of_norm_lt_mul
  exact (mul_le_of_le_one_right (norm_nonneg B)
    (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := E))).trans_lt hz

theorem finiteRankSchurDet_codiscrete (B K : E →L[ℂ] E)
    (hK : FiniteDimensional ℂ (LinearMap.range K.toLinearMap)) :
    {z : ℂ | finiteRankSchurDet B K z ≠ 0} ∈
      codiscreteWithin {z : ℂ | ‖B‖ < ‖z‖} := by
  have hf : AnalyticOnNhd ℂ (finiteRankSchurDet B K) {z : ℂ | ‖B‖ < ‖z‖} :=
    fun z hz => finiteRankSchurDet_analyticAt B K hK z (exterior_mem_resolvent B hz)
  have hnonzero := (finiteRankSchurDet_tendsto_one B K).eventually
    (eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0))
  have hlarge : ∀ᶠ z : ℂ in cobounded ℂ, ‖B‖ < ‖z‖ :=
    tendsto_norm_cobounded_atTop.eventually_gt_atTop ‖B‖
  obtain ⟨w, hw, hw0⟩ := (hlarge.and hnonzero).exists
  exact (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (complex_norm_exterior_preconnected ‖B‖ (norm_nonneg B))).resolve_left
      (fun hzero => hw0 (hzero hw))

theorem finiteRank_spectrum_outer_finite (B K : E →L[ℂ] E)
    (hK : FiniteDimensional ℂ (LinearMap.range K.toLinearMap))
    (r : ℝ) (hr : ‖B‖ < r) :
    {z : ℂ | z ∈ spectrum ℂ (B + K) ∧ r ≤ ‖z‖}.Finite := by
  let C := spectrum ℂ (B + K) ∩ {z : ℂ | r ≤ ‖z‖}
  have hc : IsCompact C :=
    (spectrum.isCompact (B + K)).inter_right (isClosed_le continuous_const continuous_norm)
  have hsub : C ⊆ {z : ℂ | ‖B‖ < ‖z‖} := fun z hz => hr.trans_le hz.2
  have hfinite := hc.finite_sdiff_of_mem_codiscreteWithin
    ((Filter.codiscreteWithin_mono hsub) (finiteRankSchurDet_codiscrete B K hK))
  have heq : C \ {z : ℂ | finiteRankSchurDet B K z ≠ 0} = C := by
    apply Subset.antisymm sdiff_subset
    intro z hz
    refine ⟨hz, ?_⟩
    exact fun hne => hne ((finiteRankSchurDet_spectrum_iff B K hK z
      (exterior_mem_resolvent B (hsub hz))).mp hz.1)
  rw [heq] at hfinite
  exact hfinite

/-- A contracting remainder admits a spectral contour strictly inside the unit circle. -/
theorem finiteRank_exists_resolvent_circle (B K : E →L[ℂ] E)
    (hK : FiniteDimensional ℂ (LinearMap.range K.toLinearMap))
    (hB : ‖B‖ < 1) (η : ℝ) (hη : η < 1) :
    ∃ r : ℝ, ‖B‖ < r ∧ η < r ∧ r < 1 ∧
      ∀ z : ℂ, ‖z‖ = r → z ∈ resolventSet ℂ (B + K) := by
  let a := (max ‖B‖ η + 1) / 2
  have hmax : max ‖B‖ η < 1 := max_lt hB hη
  have hBa : ‖B‖ < a := by
    have hle := le_max_left ‖B‖ η
    dsimp only [a]
    linarith
  have hηa : η < a := by
    have hle := le_max_right ‖B‖ η
    dsimp only [a]
    linarith
  have ha1 : a < 1 := by dsimp only [a] <;> linarith
  have hf := (finiteRank_spectrum_outer_finite B K hK a hBa).image
    (fun z : ℂ => ‖z‖)
  obtain ⟨r, hr, hnot⟩ := (Set.Ioo_infinite ha1).exists_notMem_finite hf
  refine ⟨r, hBa.trans hr.1, hηa.trans hr.1, hr.2, ?_⟩
  intro z hz
  by_contra hres
  have hs : z ∈ spectrum ℂ (B + K) := hres
  apply hnot
  exact ⟨z, ⟨hs, by simpa only [hz] using hr.1.le⟩, hz⟩

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousContourDecomposition
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite-dimensional complement of the decaying contour space

The decomposition is derived from a contraction plus a finite-rank operator.
Every bounded operator commuting with the time step preserves both pieces.
-/

open Complex Set

namespace DefocusingNLS

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem finiteRange_isCompactOperator (K : E →L[ℂ] E)
    (hK : FiniteDimensional ℂ (LinearMap.range K.toLinearMap)) :
    IsCompactOperator K := by
  let V := LinearMap.range K.toLinearMap
  let : FiniteDimensional ℂ V := hK
  let A : E →L[ℂ] V := K.codRestrict V (fun x => ⟨x, rfl⟩)
  exact (isCompactOperator_of_locallyCompactSpace_dom A).clm_comp V.subtypeL

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCanonicalContour
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Canonical identity and eigenvalue exclusion for the contour complement

The identity retained here makes the already-constructed finite-dimensional
complement available for generator eigenvalue classification.
-/

namespace DefocusingNLS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem contourComplement_eigenvector_modulus (T : E →L[ℂ] E)
    {r : ℝ} (hr : 0 < r)
    (hres : ∀ z : ℂ, ‖z‖ = r → z ∈ resolventSet ℂ T)
    {lam : ℂ} {u : E} (hu : u ≠ 0) (heigen : T u = lam • u)
    (hfix : (1 - circleResolventOperator T r) u = u) : r < ‖lam‖ := by
  by_contra! hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hP := circleResolventOperator_eigenvector_inside T hr hres heigen hlt
    change u - circleResolventOperator T r u = u at hfix
    rw [hP, sub_self] at hfix
    exact hu hfix.symm
  · let A : E →L[ℂ] E := algebraMap ℂ (E →L[ℂ] E) lam - T
    have hA : IsUnit A := hres lam heq
    have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp hA).1
    apply hu
    apply hinj
    change lam • u - T u = A 0
    rw [heigen, sub_self, map_zero]

theorem finiteRank_canonical_contour_decomposition (B K : E →L[ℂ] E)
    (hB : ‖B‖ < 1)
    (hK : FiniteDimensional ℂ (LinearMap.range K.toLinearMap))
    (η : ℝ) (hη : η < 1) :
    ∃ r : ℝ, η < r ∧ 0 < r ∧ r < 1 ∧
      (∀ z : ℂ, ‖z‖ = r → z ∈ resolventSet ℂ (B + K)) ∧
      ∃ Q : E →L[ℂ] E, Q = 1 - circleResolventOperator (B + K) r ∧
        IsIdempotentElem Q ∧ FiniteDimensional ℂ (LinearMap.range Q.toLinearMap) ∧
        (∀ U : E →L[ℂ] E, Commute U (B + K) → Commute U Q) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ x : E, Q x = 0 →
          ‖((B + K) ^ n) x‖ ≤ C * r ^ n * ‖x‖ := by
  obtain ⟨r, hBr, hηr, hr1, hres⟩ :=
    finiteRank_exists_resolvent_circle B K hK hB η hη
  have hr : 0 < r := (norm_nonneg B).trans_lt hBr
  let P := circleResolventOperator (B + K) r
  let Q : E →L[ℂ] E := 1 - P
  have hP : P * P = P := circleResolventOperator_idempotent (B + K) hr hres
  have hQ : IsIdempotentElem Q := by
    change (1 - P) * (1 - P) = 1 - P
    rw [mul_sub, mul_one, sub_mul, one_mul, hP, sub_self, sub_zero]
  have hc : IsCompactOperator (show E →L[ℂ] E from P - 1) := by
    have hcK : IsCompactOperator (B + K - B) := by
      simpa only [add_sub_cancel_left] using finiteRange_isCompactOperator K hK
    have hh := circleResolventOperator_sub_isCompact (B + K) B hcK hr.le hres
      (fun z hz => norm_lt_mem_resolvent B (hBr.trans_le hz.ge))
    simpa only [circleResolventOperator_eq_one B hBr] using hh
  have hcQ : IsCompactOperator Q := by
    simpa only [← FunLike.coe_neg, neg_sub, Q] using hc.neg
  obtain ⟨C, hC, hpow⟩ := powers_on_circleResolvent_fixedSpace (B + K) hr.le hres
  refine ⟨r, hηr, hr, hr1, hres, Q, rfl, hQ,
    finiteDimensional_range_of_compact_projection Q hQ hcQ, ?_, C, hC, ?_⟩
  · intro U hU
    exact (Commute.one_right U).sub_right
      (circleResolventOperator_commute_of_commute U (B + K) hU hr.le hres)
  · intro n x hx
    apply hpow n x
    change x - P x = 0 at hx
    exact (sub_eq_zero.mp hx).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCommutatorBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The high-frequency gain for the physical derivative commutator

For a Schwartz input with frequencies above R, the actual commutator costs
only R⁻¹ times its top homogeneous energy. The coefficient is an explicit
integrable Fourier moment of the fixed Schwartz potential.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem two_add_pow_le (N : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (2 + r) ^ N ≤ 3 ^ N * (1 + r ^ N) := by
  by_cases h : r ≤ 1
  · calc
      _ ≤ (3 : ℝ) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      _ ≤ _ := by nlinarith [pow_nonneg hr N, pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) N]
  · have h1 : 1 ≤ r := le_of_lt (lt_of_not_ge h)
    calc
      _ ≤ (3 * r) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
      _ = 3 ^ N * r ^ N := mul_pow _ _ _
      _ ≤ _ := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) N]

theorem homogeneousCommutatorMoment_nonneg (N : ℕ) (V : 𝓢(E, ℂ)) (ξ : E) :
    0 ≤ homogeneousCommutatorMoment N V ξ := by
  unfold homogeneousCommutatorMoment
  positivity

theorem homogeneousCommutatorMoment_integrable (N : ℕ) (V : 𝓢(E, ℂ)) :
    Integrable (homogeneousCommutatorMoment N V) := by
  have h := (((radianFourierKernel V).integrable_pow_mul volume 1).add
    ((radianFourierKernel V).integrable_pow_mul volume (N + 1))).const_mul
      ((N + 1 : ℕ) * (3 : ℝ) ^ N)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext ξ
  simp only [homogeneousCommutatorMoment, pow_one, Pi.add_apply]
  ring

private theorem commutator_integrand_high (N : ℕ) (j : Fin (N + 1) → Fin 12)
    (V f : 𝓢(E, ℂ)) (R : ℝ) (hR : 1 ≤ R)
    (hf : ∀ η : E, ‖η‖ < R → radianFourierKernel f η = 0) (ξ η : E) :
    ‖(homogeneousOrderedSymbol (N + 1) j ξ -
        homogeneousOrderedSymbol (N + 1) j (ξ - η)) *
      radianFourierKernel V η * radianFourierKernel f (ξ - η)‖ ≤
      R⁻¹ * (homogeneousCommutatorMoment N V η *
        homogeneousFourierMagnitude (N + 1) (radianFourierKernel f) (ξ - η)) := by
  by_cases h : ‖ξ - η‖ < R
  · rw [hf _ h, mul_zero, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ R))
      (mul_nonneg (homogeneousCommutatorMoment_nonneg _ _ _)
        (homogeneousFourierMagnitude_nonneg _ _ _))
  · have hs := homogeneousOrderedSymbol_highFrequency N j ξ (ξ - η) R hR (le_of_not_gt h)
    rw [sub_sub_cancel] at hs
    have ht := two_add_pow_le N ‖η‖ (norm_nonneg _)
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (N + 1 : ℕ) / R * ‖η‖))
        (pow_nonneg (norm_nonneg (ξ - η)) (N + 1)))
      (mul_nonneg (norm_nonneg (radianFourierKernel V η))
        (norm_nonneg (radianFourierKernel f (ξ - η))))
    have hh := mul_le_mul_of_nonneg_right hs
      (mul_nonneg (norm_nonneg (radianFourierKernel V η))
        (norm_nonneg (radianFourierKernel f (ξ - η))))
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (((N + 1 : ℕ) / R) * ‖η‖ * (2 + ‖η‖) ^ N * ‖ξ - η‖ ^ (N + 1)) *
          (‖radianFourierKernel V η‖ * ‖radianFourierKernel f (ξ - η)‖) := by
        convert hh using 1 <;> first | rfl | ring
      _ ≤ (((N + 1 : ℕ) / R) * ‖η‖ * ((3 : ℝ) ^ N * (1 + ‖η‖ ^ N)) *
          ‖ξ - η‖ ^ (N + 1)) *
          (‖radianFourierKernel V η‖ * ‖radianFourierKernel f (ξ - η)‖) := hm
      _ = _ := by
        have hexp : ‖ξ - η‖ ^ (N + 1 : ℝ) = ‖ξ - η‖ ^ (N + 1 : ℕ) := by
          simpa only [Nat.cast_add, Nat.cast_one] using Real.rpow_natCast ‖ξ - η‖ (N + 1)
        simp only [homogeneousCommutatorMoment, homogeneousFourierMagnitude, hexp,
          div_eq_mul_inv, pow_succ]
        ring

theorem homogeneousOrderedCommutator_high_pointwise (N : ℕ)
    (j : Fin (N + 1) → Fin 12) (V f : 𝓢(E, ℂ)) (R : ℝ) (hR : 1 ≤ R)
    (hf : ∀ η : E, ‖η‖ < R → radianFourierKernel f η = 0) (ξ : E) :
    ‖radianFourierKernel (homogeneousOrderedCommutator (N + 1) j V f) ξ‖ ≤
      (((2 * Real.pi) ^ (12 : ℕ))⁻¹ / R) *
        positiveFrequencyConvolution (homogeneousCommutatorMoment N V)
          (homogeneousFourierMagnitude (N + 1) (radianFourierKernel f)) ξ := by
  let K := homogeneousCommutatorMoment N V
  let g := homogeneousFourierMagnitude (N + 1) (radianFourierKernel f)
  obtain ⟨B, _hB, hB⟩ := homogeneousFourierMagnitude_bounded (N + 1) (by positivity)
    (radianFourierKernel f)
  have hi : Integrable (fun η : E => K η * g (ξ - η)) := by
    apply (homogeneousCommutatorMoment_integrable N V).mul_bdd (c := B)
      ((homogeneousFourierMagnitude_continuous (N + 1) (by positivity)
        (radianFourierKernel f)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    filter_upwards [] with η
    change ‖homogeneousFourierMagnitude (N + 1) (radianFourierKernel f) (ξ - η)‖ ≤ B
    rw [Real.norm_eq_abs, abs_of_nonneg (homogeneousFourierMagnitude_nonneg _ _ _)]
    exact hB _
  have hb := integral_mono_of_nonneg
    (ae_of_all _ (fun η : E => norm_nonneg
      ((homogeneousOrderedSymbol (N + 1) j ξ - homogeneousOrderedSymbol (N + 1) j (ξ - η)) *
        radianFourierKernel V η * radianFourierKernel f (ξ - η))))
    (hi.const_mul R⁻¹) (ae_of_all _ (commutator_integrand_high N j V f R hR hf ξ))
  rw [integral_const_mul] at hb
  rw [homogeneousOrderedCommutator_fourier, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc
    _ ≤ ((2 * Real.pi) ^ (12 : ℕ))⁻¹ *
        ∫ η : E, ‖(homogeneousOrderedSymbol (N + 1) j ξ -
          homogeneousOrderedSymbol (N + 1) j (ξ - η)) *
          radianFourierKernel V η * radianFourierKernel f (ξ - η)‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ ((2 * Real.pi) ^ (12 : ℕ))⁻¹ * (R⁻¹ * ∫ η : E, K η * g (ξ - η)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by rw [div_eq_mul_inv, mul_assoc]; rfl

theorem homogeneousOrderedCommutator_high_energy (N : ℕ)
    (j : Fin (N + 1) → Fin 12) (V f : 𝓢(E, ℂ)) (R : ℝ) (hR : 1 ≤ R)
    (hf : ∀ η : E, ‖η‖ < R → radianFourierKernel f η = 0) :
    (∫ ξ : E, ‖radianFourierKernel (homogeneousOrderedCommutator (N + 1) j V f) ξ‖ ^ 2) ≤
      ((((2 * Real.pi) ^ (12 : ℕ))⁻¹ / R) *
        ∫ ξ : E, homogeneousCommutatorMoment N V ξ) ^ 2 *
          homogeneousFrequencyEnergy (N + 1) (radianFourierKernel f) := by
  let c := ((2 * Real.pi) ^ (12 : ℕ))⁻¹ / R
  let K := homogeneousCommutatorMoment N V
  let g := homogeneousFourierMagnitude (N + 1) (radianFourierKernel f)
  obtain ⟨B, hB0, hB⟩ := homogeneousFourierMagnitude_bounded (N + 1) (by positivity)
    (radianFourierKernel f)
  have hY := continuousYoung_nonnegative K g (homogeneousCommutatorMoment_integrable N V)
    (homogeneousFourierMagnitude_continuous (N + 1) (by positivity) _)
    (homogeneousCommutatorMoment_nonneg N V) (homogeneousFourierMagnitude_nonneg _ _)
    (homogeneousFourierMagnitude_sq_integrable (N + 1) (by positivity) _) B hB0 hB
  have hpoint (ξ : E) :
      ‖radianFourierKernel (homogeneousOrderedCommutator (N + 1) j V f) ξ‖ ^ 2 ≤
        c ^ 2 * positiveFrequencyConvolution K g ξ ^ 2 := by
    have hp := pow_le_pow_left₀ (norm_nonneg _)
      (homogeneousOrderedCommutator_high_pointwise N j V f R hR hf ξ) 2
    change _ ≤ (c * positiveFrequencyConvolution K g ξ) ^ 2 at hp
    simpa only [mul_pow] using hp
  have hf2 := ((radianFourierKernel (homogeneousOrderedCommutator (N + 1) j V f)).memLp 2).integrable_norm_pow
    (p := 2) (by norm_num)
  have hi := integral_mono
    hf2 (hY.1.const_mul (c ^ 2)) hpoint
  rw [integral_const_mul] at hi
  have he : (∫ ξ : E, g ξ ^ 2) = homogeneousFrequencyEnergy (N + 1) (radianFourierKernel f) := by
    change (∫ ξ : E, g ξ ^ 2) = ∫ ξ : E,
      ‖ξ‖ ^ (2 * (N + 1 : ℝ)) * ‖radianFourierKernel f ξ‖ ^ 2
    apply integral_congr_ae
    filter_upwards [] with ξ
    simp only [g, homogeneousFourierMagnitude, mul_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 2
    ring
  calc
    _ ≤ c ^ 2 * ((∫ ξ : E, K ξ) ^ 2 * ∫ ξ : E, g ξ ^ 2) :=
      hi.trans (mul_le_mul_of_nonneg_left hY.2 (sq_nonneg c))
    _ = _ := by rw [he]; dsimp only [c, K] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCommutatorRows
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded rows of the frequency-localized commutator

Each row of the actual commutator kernel, after a fixed Schwartz frequency
cutoff, is a bounded functional on the faithful homogeneous space. This
gives pointwise convergence from weak convergence without assuming an
unproved compact operator.
-/

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousCommutatorRow_Schwartz (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (N : ℕ) (j : Fin N → Fin 12) (V χ ψ : 𝓢(E, ℂ)) (ξ : E) :
    homogeneousCommutatorRow a k ha ha1 hk N j V χ ξ
      (homogeneousFrequencyEmbedding a k ha ha1 hk ψ) =
      ∫ η : E, homogeneousCommutatorRowKernel N j V χ ξ η * ψ η := by
  let := homogeneousFourierMeasure_temperate a k ha ha1 hk
  have hψ := (SchwartzMap.coeFn_toLp ψ 2 (homogeneousFourierMeasure a k)).filter_mono
    (volume_absolutelyContinuous_homogeneousFourierMeasure a k ha1 hk).ae_le
  change (∫ η : E, homogeneousCommutatorRowKernel N j V χ ξ η *
    (homogeneousFrequencyEmbedding a k ha ha1 hk ψ) η) = _
  apply integral_congr_ae
  filter_upwards [hψ] with η hη
  change _ * ψ.toLp 2 (homogeneousFourierMeasure a k) η = _
  rw [hη]

theorem tendsto_homogeneousCommutatorRow_of_weakNull (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (N : ℕ) (j : Fin N → Fin 12) (V χ : 𝓢(E, ℂ)) (ξ : E)
    (u : ℕ → HomogeneousY a k)
    (hweak : ∀ ℓ : HomogeneousY a k →L[ℝ] ℂ,
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => homogeneousCommutatorRow a k ha ha1 hk N j V χ ξ (u n))
      atTop (𝓝 0) :=
  hweak ((homogeneousCommutatorRow a k ha ha1 hk N j V χ ξ).restrictScalars ℝ)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCommutatorDecay
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothDerivative_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # An integrable output bound for bounded input frequencies

The frequency-localized commutator has a square-integrable row majorant.
This is the bounded-frequency counterpart of the R⁻¹ estimate.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem schwartz_polynomial_decay (V : 𝓢(E, ℂ)) (n : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ ξ : E, (1 + ‖ξ‖) ^ n * ‖V ξ‖ ≤ M := by
  let M := 2 ^ n * (Finset.Iic (n, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) V
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun ξ => ?_⟩
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
    (m := (n, 0)) (k := n) (n := 0) (by rfl) (by rfl) V ξ
  have hh : (1 + ‖ξ‖) ^ n * ‖V ξ‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_zero] using h
  exact hh.trans (le_max_left _ _)

theorem homogeneousCommutatorRow_decay (N : ℕ) (j : Fin N → Fin 12)
    (V χ : 𝓢(E, ℂ)) (R : ℝ) (hR : 1 ≤ R)
    (hχ : ∀ η : E, R < ‖η‖ → χ η = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ η : E,
      ‖homogeneousCommutatorRowKernel N j V χ ξ η‖ ≤
        C * ((1 + ‖ξ‖) ^ (14 : ℕ))⁻¹ := by
  obtain ⟨M, hM, hMV⟩ := schwartz_polynomial_decay (radianFourierKernel V) (N + 14)
  let K := SchwartzMap.seminorm ℝ 0 0 χ
  let Q := 1 + R
  refine ⟨2 * Q ^ (2 * N + 14) * M * K, by dsimp [Q, K] <;> positivity, fun ξ η => ?_⟩
  by_cases hη : R < ‖η‖
  · simp only [homogeneousCommutatorRowKernel, hχ η hη, mul_zero, norm_zero]
    positivity
  · have hηR : ‖η‖ ≤ R := le_of_not_gt hη
    let X := 1 + ‖ξ‖
    let Z := 1 + ‖ξ - η‖
    have hQ : 1 ≤ Q := by dsimp [Q] <;> linarith
    have hX : 1 ≤ X := by dsimp [X] <;> linarith [norm_nonneg ξ]
    have hZ : 0 ≤ Z := by dsimp [Z] <;> positivity
    have hshift : X ≤ Q * Z := by
      have ht : ‖ξ‖ ≤ ‖ξ - η‖ + ‖η‖ := by
        calc
          ‖ξ‖ = ‖ξ - η + η‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      dsimp [X, Q, Z]
      nlinarith [norm_nonneg (ξ - η)]
    have hs : ‖homogeneousOrderedSymbol N j ξ - homogeneousOrderedSymbol N j η‖ ≤
        2 * Q ^ N * X ^ N := by
      have hx : ‖homogeneousOrderedSymbol N j ξ‖ ≤ X ^ N :=
        (homogeneousOrderedSymbol_norm_le N j ξ).trans
        (pow_le_pow_left₀ (norm_nonneg ξ) (by dsimp [X] <;> linarith) N)
      have hy : ‖homogeneousOrderedSymbol N j η‖ ≤ Q ^ N :=
        (homogeneousOrderedSymbol_norm_le N j η).trans
        (pow_le_pow_left₀ (norm_nonneg η) (by dsimp [Q] <;> linarith) N)
      have hQn : 1 ≤ Q ^ N := one_le_pow₀ hQ
      have hXn : 1 ≤ X ^ N := one_le_pow₀ hX
      have hqa : Q ^ N ≤ Q ^ N * X ^ N := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hXn (by positivity : 0 ≤ Q ^ N)
      have hxa : X ^ N ≤ Q ^ N * X ^ N := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hQn (by positivity : 0 ≤ X ^ N)
      exact (norm_sub_le _ _).trans (by nlinarith)
    have hp : X ^ (N + 14) ≤ Q ^ (N + 14) * Z ^ (N + 14) := by
      simpa only [mul_pow] using pow_le_pow_left₀ (by linarith : 0 ≤ X) hshift (N + 14)
    have hprod : ‖homogeneousCommutatorRowKernel N j V χ ξ η‖ ≤
        2 * Q ^ N * X ^ N * ‖radianFourierKernel V (ξ - η)‖ * K := by
      rw [homogeneousCommutatorRowKernel, norm_mul, norm_mul]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
        (SchwartzMap.norm_le_seminorm ℝ χ η) (norm_nonneg _) (by positivity)
    rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity : 0 < (1 + ‖ξ‖) ^ (14 : ℕ))).mpr
    calc
      _ ≤ (2 * Q ^ N * X ^ N * ‖radianFourierKernel V (ξ - η)‖ * K) * X ^ 14 :=
        mul_le_mul_of_nonneg_right hprod (pow_nonneg (by linarith : 0 ≤ X) 14)
      _ = 2 * Q ^ N * X ^ (N + 14) * ‖radianFourierKernel V (ξ - η)‖ * K := by
        rw [pow_add]
        ring
      _ ≤ 2 * Q ^ N * (Q ^ (N + 14) * Z ^ (N + 14)) *
          ‖radianFourierKernel V (ξ - η)‖ * K := by gcongr
      _ = 2 * Q ^ (2 * N + 14) *
          (Z ^ (N + 14) * ‖radianFourierKernel V (ξ - η)‖) * K := by
        rw [show 2 * N + 14 = N + (N + 14) by omega, pow_add]
        ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hMV (ξ - η)) (by positivity)) (by dsimp [K] <;> positivity)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCommutatorCompact
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compactness of the actual frequency-localized commutator

The row functionals and the integrable Schwartz majorant give strong L²
convergence for every bounded weakly null sequence in the exact Y space.
-/

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem row_norm_le_of_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (N : ℕ) (j : Fin N → Fin 12) (V χ : 𝓢(E, ℂ)) (ξ : E) (A : ℝ) (hA : 0 ≤ A)
    (hbound : ∀ η : E, ‖homogeneousCommutatorRowKernel N j V χ ξ η‖ ≤ A)
    (u : HomogeneousY a k) :
    ‖homogeneousCommutatorRow a k ha ha1 hk N j V χ ξ u‖ ≤
      A * Real.sqrt (∫ η : E, (homogeneousFourierWeight a k η)⁻¹) * ‖u‖ := by
  have hu := integrable_and_integral_norm_of_memLp_homogeneous a k ha ha1 hk (Lp.memLp u)
  have hn : Real.sqrt (∫ η : E, ‖u η‖ ^ 2 ∂homogeneousFourierMeasure a k) = ‖u‖ := by
    rw [Lp.norm_def, (Lp.memLp u).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
    norm_num
  rw [hn] at hu
  have hm := integral_mono_of_nonneg (ae_of_all _ (fun η : E => norm_nonneg
    (homogeneousCommutatorRowKernel N j V χ ξ η * u η)))
    (hu.1.norm.const_mul A) (ae_of_all _ (fun η => by
      change ‖homogeneousCommutatorRowKernel N j V χ ξ η * u η‖ ≤ A * ‖u η‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbound η) (norm_nonneg _)))
  calc
    _ ≤ ∫ η : E, ‖homogeneousCommutatorRowKernel N j V χ ξ η * u η‖ :=
      norm_integral_le_integral_norm _
    _ ≤ A * ∫ η : E, ‖u η‖ := hm.trans_eq (integral_const_mul _ _)
    _ ≤ A * (Real.sqrt (∫ η : E, (homogeneousFourierWeight a k η)⁻¹) * ‖u‖) :=
      mul_le_mul_of_nonneg_left hu.2 hA
    _ = _ := by ring

private theorem row_aestronglyMeasurable (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (N : ℕ) (j : Fin N → Fin 12) (V χ : 𝓢(E, ℂ)) (u : HomogeneousY a k) :
    AEStronglyMeasurable
      (fun ξ : E => homogeneousCommutatorRow a k ha ha1 hk N j V χ ξ u) volume := by
  have hK : Continuous (fun p : E × E => homogeneousCommutatorRowKernel N j V χ p.1 p.2) := by
    unfold homogeneousCommutatorRowKernel homogeneousOrderedSymbol
    fun_prop
  have hu : AEStronglyMeasurable (fun p : E × E => u p.2) (volume.prod volume) :=
    ((Lp.aestronglyMeasurable u).mono_ac
      (volume_absolutelyContinuous_homogeneousFourierMeasure a k ha1 hk)).comp_snd
  exact (hK.aestronglyMeasurable.mul hu).integral_prod_right'

theorem tendsto_homogeneousCommutator_cutoff_L2 (a k M R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hR : 1 ≤ R)
    (N : ℕ) (j : Fin N → Fin 12) (V χ : 𝓢(E, ℂ))
    (hχ : ∀ η : E, R < ‖η‖ → χ η = 0)
    (u : ℕ → HomogeneousY a k) (hu : ∀ n, ‖u n‖ ≤ M)
    (hweak : ∀ ℓ : HomogeneousY a k →L[ℝ] ℂ,
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ξ : E,
      ‖homogeneousCommutatorRow a k ha ha1 hk N j V χ ξ (u n)‖ ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hc⟩ := homogeneousCommutatorRow_decay N j V χ R hR hχ
  let D := Real.sqrt (∫ η : E, (homogeneousFourierWeight a k η)⁻¹)
  let B : E → ℝ := fun ξ => (C * D * M) ^ 2 * (1 + ‖ξ‖) ^ (-(28 : ℝ))
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hM : 0 ≤ M := (norm_nonneg (u 0)).trans (hu 0)
  have hpow (ξ : E) : (((1 + ‖ξ‖) ^ (14 : ℕ))⁻¹) ^ 2 = (1 + ‖ξ‖) ^ (-(28 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, ← inv_pow, ← pow_mul]
    norm_num
  have hb (n : ℕ) (ξ : E) :
      ‖‖homogeneousCommutatorRow a k ha ha1 hk N j V χ ξ (u n)‖ ^ 2‖ ≤ B ξ := by
    have hr := (row_norm_le_of_bound a k ha ha1 hk N j V χ ξ
      (C * ((1 + ‖ξ‖) ^ (14 : ℕ))⁻¹) (by positivity) (hc ξ) (u n)).trans
      (mul_le_mul_of_nonneg_left (hu n) (mul_nonneg (by positivity) hD))
    have hs := pow_le_pow_left₀ (norm_nonneg _) hr 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply hs.trans_eq
    dsimp only [B, D]
    rw [mul_pow, mul_pow, mul_pow, hpow]
    ring
  have hB : Integrable B := by
    apply Integrable.const_mul
    apply integrable_one_add_norm
    norm_num
  have hm (n : ℕ) : AEStronglyMeasurable
      (fun ξ : E => ‖homogeneousCommutatorRow a k ha ha1 hk N j V χ ξ (u n)‖ ^ 2) volume :=
    (row_aestronglyMeasurable a k ha ha1 hk N j V χ (u n)).norm.pow 2
  have hp (ξ : E) : Tendsto
      (fun n => ‖homogeneousCommutatorRow a k ha ha1 hk N j V χ ξ (u n)‖ ^ 2)
      atTop (𝓝 0) := by
    simpa only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      (tendsto_homogeneousCommutatorRow_of_weakNull a k ha ha1 hk N j V χ ξ u hweak).norm.pow 2
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence B hm hB
    (fun n => ae_of_all _ (hb n)) (ae_of_all _ hp)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFrequencySplit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A concrete low/high frequency splitting on the Schwartz domain

The low cutoff equals one up to R and vanishes beyond 2R. Its complement
does not increase any homogeneous Fourier energy.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousFrequencyCutoff_one (R : ℝ) (hR : 0 < R) (ξ : E) (hξ : ‖ξ‖ ≤ R) :
    homogeneousFrequencyCutoff R hR ξ = 1 := by
  rw [homogeneousFrequencyCutoff_apply, (homogeneousFrequencyBump R hR).one_of_mem_closedBall]
  · simp
  · simpa only [homogeneousFrequencyBump, Metric.mem_closedBall, dist_zero_right] using hξ

theorem homogeneousFrequencyCutoff_zero (R : ℝ) (hR : 0 < R) (ξ : E) (hξ : 2 * R ≤ ‖ξ‖) :
    homogeneousFrequencyCutoff R hR ξ = 0 := by
  rw [homogeneousFrequencyCutoff_apply, (homogeneousFrequencyBump R hR).zero_of_le_dist]
  · simp
  · simpa only [homogeneousFrequencyBump, dist_zero_right] using hξ

theorem homogeneousFrequencyCutoff_complement_norm (R : ℝ) (hR : 0 < R) (ξ : E) :
    ‖1 - homogeneousFrequencyCutoff R hR ξ‖ ≤ 1 := by
  let b := homogeneousFrequencyBump R hR
  have hb0 : 0 ≤ b ξ := b.nonneg
  have hb1 : b ξ ≤ 1 := b.le_one
  change ‖(1 : ℂ) - (b ξ : ℂ)‖ ≤ 1
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hb1)]
  linarith

theorem homogeneousLowFrequencyPart_fourier (R : ℝ) (hR : 0 < R) (f : 𝓢(E, ℂ)) (ξ : E) :
    radianFourierKernel (homogeneousLowFrequencyPart R hR f) ξ =
      homogeneousFrequencyCutoff R hR ξ * radianFourierKernel f ξ := by
  have h := Classical.choose_spec (radianFourierKernel_surjective
    (SchwartzMap.smulLeftCLM ℂ (homogeneousFrequencyCutoff R hR) (radianFourierKernel f)))
  rw [show radianFourierKernel (homogeneousLowFrequencyPart R hR f) = _ from h]
  exact SchwartzMap.smulLeftCLM_apply_apply (homogeneousFrequencyCutoff R hR).hasTemperateGrowth _ _

theorem homogeneousHighFrequencyPart_fourier (R : ℝ) (hR : 0 < R) (f : 𝓢(E, ℂ)) (ξ : E) :
    radianFourierKernel (homogeneousHighFrequencyPart R hR f) ξ =
      (1 - homogeneousFrequencyCutoff R hR ξ) * radianFourierKernel f ξ := by
  change radianFourierCLM (f - homogeneousLowFrequencyPart R hR f) ξ = _
  rw [map_sub, sub_apply, radianFourierCLM_apply, radianFourierCLM_apply,
    homogeneousLowFrequencyPart_fourier]
  ring

theorem homogeneousHighFrequencyPart_zero (R : ℝ) (hR : 0 < R) (f : 𝓢(E, ℂ)) (ξ : E)
    (hξ : ‖ξ‖ < R) : radianFourierKernel (homogeneousHighFrequencyPart R hR f) ξ = 0 := by
  rw [homogeneousHighFrequencyPart_fourier, homogeneousFrequencyCutoff_one R hR ξ hξ.le,
    sub_self, zero_mul]

theorem homogeneousHighFrequencyPart_energy_le (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R)
    (f : 𝓢(E, ℂ)) :
    homogeneousFrequencyEnergy s (radianFourierKernel (homogeneousHighFrequencyPart R hR f)) ≤
      homogeneousFrequencyEnergy s (radianFourierKernel f) := by
  have hi : Integrable (fun ξ : E => ‖ξ‖ ^ (2 * s) * ‖radianFourierKernel f ξ‖ ^ 2) := by
    have h := homogeneousFourierMagnitude_sq_integrable s hs (radianFourierKernel f)
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    funext ξ
    simp only [homogeneousFourierMagnitude, mul_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 2
    ring
  apply integral_mono_of_nonneg (ae_of_all _ (fun ξ => by positivity)) hi
  filter_upwards [] with ξ
  rw [homogeneousHighFrequencyPart_fourier, norm_mul, mul_pow]
  have hc := pow_le_pow_left₀ (norm_nonneg _)
    (homogeneousFrequencyCutoff_complement_norm R hR ξ) 2
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (sq_nonneg ‖radianFourierKernel f ξ‖))
    (Real.rpow_nonneg (norm_nonneg ξ) (2 * s))).trans_eq (by rw [one_pow, one_mul])

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCommutatorSplit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact low/high decomposition of the physical commutator -/

open MeasureTheory LineDeriv Filter Topology
open scoped SchwartzMap LineDeriv

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousOrderedCommutator_add (N : ℕ) (j : Fin N → Fin 12)
    (V f g : 𝓢(E, ℂ)) :
    homogeneousOrderedCommutator N j V (f + g) =
      homogeneousOrderedCommutator N j V f + homogeneousOrderedCommutator N j V g := by
  simp only [homogeneousOrderedCommutator, homogeneousOrderedDerivative, map_add,
    iteratedLineDerivOp_add]
  abel

theorem homogeneousOrderedCommutator_split (N : ℕ) (j : Fin N → Fin 12)
    (V f : 𝓢(E, ℂ)) (R : ℝ) (hR : 0 < R) :
    homogeneousOrderedCommutator N j V f =
      homogeneousOrderedCommutator N j V (homogeneousLowFrequencyPart R hR f) +
        homogeneousOrderedCommutator N j V (homogeneousHighFrequencyPart R hR f) := by
  rw [← homogeneousOrderedCommutator_add]
  congr 1
  dsimp only [homogeneousHighFrequencyPart]
  abel

theorem homogeneousLowCommutator_fourier_row (a k R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hR : 0 < R)
    (N : ℕ) (j : Fin N → Fin 12) (V f : 𝓢(E, ℂ)) (ξ : E) :
    radianFourierKernel
      (homogeneousOrderedCommutator N j V (homogeneousLowFrequencyPart R hR f)) ξ =
      ((((2 * Real.pi) ^ (12 : ℕ))⁻¹ : ℝ) : ℂ) *
        homogeneousCommutatorRow a k ha ha1 hk N j V (homogeneousFrequencyCutoff R hR) ξ
          (homogeneousSchwartzEmbedding a k ha ha1 hk f) := by
  rw [homogeneousOrderedCommutator_fourier]
  change _ = _ * homogeneousCommutatorRow a k ha ha1 hk N j V
    (homogeneousFrequencyCutoff R hR) ξ
    (homogeneousFrequencyEmbedding a k ha ha1 hk (radianFourierKernel f))
  rw [homogeneousCommutatorRow_Schwartz]
  congr 1
  rw [← integral_sub_left_eq_self
    (fun η : E => (homogeneousOrderedSymbol N j ξ - homogeneousOrderedSymbol N j (ξ - η)) *
      radianFourierKernel V η * radianFourierKernel (homogeneousLowFrequencyPart R hR f) (ξ - η))
    volume ξ]
  apply integral_congr_ae
  filter_upwards [] with η
  simp only [sub_sub_self, homogeneousLowFrequencyPart_fourier, homogeneousCommutatorRowKernel]
  ring

theorem tendsto_homogeneousLowCommutator_fourier_L2 (a k M R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hR : 1 ≤ R)
    (N : ℕ) (j : Fin N → Fin 12) (V : 𝓢(E, ℂ)) (f : ℕ → 𝓢(E, ℂ))
    (hf : ∀ n, ‖homogeneousSchwartzEmbedding a k ha ha1 hk (f n)‖ ≤ M)
    (hweak : ∀ ℓ : HomogeneousY a k →L[ℝ] ℂ,
      Tendsto (fun n => ℓ (homogeneousSchwartzEmbedding a k ha ha1 hk (f n))) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ξ : E, ‖radianFourierKernel
      (homogeneousOrderedCommutator N j V
        (homogeneousLowFrequencyPart R (by linarith) (f n))) ξ‖ ^ 2) atTop (𝓝 0) := by
  have ht := tendsto_homogeneousCommutator_cutoff_L2 a k M (2 * R) ha ha1 hk
    (by linarith) N j V (homogeneousFrequencyCutoff R (by linarith))
    (fun η hη => homogeneousFrequencyCutoff_zero R (by linarith) η hη.le)
    (fun n => homogeneousSchwartzEmbedding a k ha ha1 hk (f n)) hf hweak
  have he (n : ℕ) :
      (∫ ξ : E, ‖radianFourierKernel
        (homogeneousOrderedCommutator N j V
          (homogeneousLowFrequencyPart R (by linarith) (f n))) ξ‖ ^ 2) =
      (((2 * Real.pi) ^ (12 : ℕ))⁻¹) ^ 2 *
        ∫ ξ : E, ‖homogeneousCommutatorRow a k ha ha1 hk N j V
          (homogeneousFrequencyCutoff R (by linarith)) ξ
          (homogeneousSchwartzEmbedding a k ha ha1 hk (f n))‖ ^ 2 := by
    simp_rw [homogeneousLowCommutator_fourier_row a k R ha ha1 hk (by linarith),
      norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show 0 < ((2 * Real.pi) ^ (12 : ℕ))⁻¹ by positivity), mul_pow]
    rw [integral_const_mul]
  simp_rw [he]
  simpa only [mul_zero] using ht.const_mul ((((2 * Real.pi) ^ (12 : ℕ))⁻¹) ^ 2)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSchwartzCommutator
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact top-order commutator for a Schwartz coefficient

The concrete low-frequency part is compact by the kernel row argument.
The complementary high-frequency part is uniformly small by the proved
R⁻¹ estimate. No Rellich or compact-error hypothesis is assumed.
-/

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem commutator_split_energy (N : ℕ) (j : Fin N → Fin 12)
    (V f : 𝓢(E, ℂ)) (R : ℝ) (hR : 0 < R) :
    (∫ ξ : E, ‖radianFourierKernel (homogeneousOrderedCommutator N j V f) ξ‖ ^ 2) ≤
      2 * ((∫ ξ : E, ‖radianFourierKernel (homogeneousOrderedCommutator N j V
        (homogeneousLowFrequencyPart R hR f)) ξ‖ ^ 2) +
        ∫ ξ : E, ‖radianFourierKernel (homogeneousOrderedCommutator N j V
          (homogeneousHighFrequencyPart R hR f)) ξ‖ ^ 2) := by
  let F := radianFourierKernel (homogeneousOrderedCommutator N j V f)
  let L := radianFourierKernel (homogeneousOrderedCommutator N j V (homogeneousLowFrequencyPart R hR f))
  let H := radianFourierKernel (homogeneousOrderedCommutator N j V (homogeneousHighFrequencyPart R hR f))
  have he : F = L + H := by
    change radianFourierCLM (homogeneousOrderedCommutator N j V f) = _
    rw [homogeneousOrderedCommutator_split N j V f R hR, map_add]
    rfl
  have hF := (F.memLp 2).integrable_norm_pow (p := 2) (by norm_num)
  have hL := (L.memLp 2).integrable_norm_pow (p := 2) (by norm_num)
  have hH := (H.memLp 2).integrable_norm_pow (p := 2) (by norm_num)
  have hp (ξ : E) : ‖F ξ‖ ^ 2 ≤ 2 * (‖L ξ‖ ^ 2 + ‖H ξ‖ ^ 2) := by
    have hfξ : F ξ = L ξ + H ξ := by rw [he, add_apply]
    rw [hfξ]
    have hnorm := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (L ξ) (H ξ)) 2
    nlinarith [sq_nonneg (‖L ξ‖ - ‖H ξ‖)]
  have hi := integral_mono hF ((hL.add hH).const_mul 2) hp
  rw [integral_const_mul] at hi
  simp only [Pi.add_apply] at hi
  rw [integral_add hL hH] at hi
  exact hi

theorem tendsto_homogeneousSchwartzCommutator_fourierL2 (a M : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < ((N + 1 : ℕ) : ℝ))
    (j : Fin (N + 1) → Fin 12) (V : 𝓢(E, ℂ)) (f : ℕ → 𝓢(E, ℂ))
    (hf : ∀ n, ‖homogeneousSchwartzEmbedding a ((N + 1 : ℕ) : ℝ) ha ha1 hk (f n)‖ ≤ M)
    (hweak : ∀ ℓ : HomogeneousY a ((N + 1 : ℕ) : ℝ) →L[ℝ] ℂ,
      Tendsto (fun n => ℓ (homogeneousSchwartzEmbedding a ((N + 1 : ℕ) : ℝ) ha ha1 hk (f n)))
        atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ξ : E,
      ‖radianFourierKernel (homogeneousOrderedCommutator (N + 1) j V (f n)) ξ‖ ^ 2)
      atTop (𝓝 0) := by
  let c : ℝ := ((2 * Real.pi) ^ (12 : ℕ))⁻¹
  let J : ℝ := ∫ ξ : E, homogeneousCommutatorMoment N V ξ
  let D := M ^ 2 / c
  have hc : 0 < c := by dsimp [c] <;> positivity
  have henergy (n : ℕ) : homogeneousFrequencyEnergy (N + 1) (radianFourierKernel (f n)) ≤ D := by
    have hn := pow_le_pow_left₀ (norm_nonneg _)
      ((homogeneousHighEnergy_norm_le a ((N + 1 : ℕ) : ℝ) ha1 hk
        (homogeneousSchwartzEmbedding a ((N + 1 : ℕ) : ℝ) ha ha1 hk (f n))).trans (hf n)) 2
    change ‖homogeneousHighEnergy a ((N + 1 : ℕ) : ℝ) ha1 hk
      (homogeneousFrequencyEmbedding a ((N + 1 : ℕ) : ℝ) ha ha1 hk (radianFourierKernel (f n)))‖ ^ 2 ≤ M ^ 2 at hn
    rw [homogeneousHighEnergy_Schwartz_norm_sq] at hn
    exact (le_div_iff₀ hc).mpr (by simpa only [c, Nat.cast_add, Nat.cast_one, mul_comm] using hn)
  have htail : Tendsto (fun r : ℕ => ((c * J) / (r : ℝ)) ^ 2 * D) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul] using
      ((tendsto_const_div_atTop_nhds_zero_nat (c * J)).pow 2).mul_const D
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall (fun n => hb.trans_le (integral_nonneg (fun ξ => sq_nonneg _)))
  · intro ε hε
    have hsmall := htail.eventually (gt_mem_nhds (show 0 < ε / 4 by linarith))
    obtain ⟨r, hr1, hr⟩ := ((eventually_ge_atTop (1 : ℕ)).and hsmall).exists
    have hR : 1 ≤ (r : ℝ) := by exact_mod_cast hr1
    have hRp : 0 < (r : ℝ) := by linarith
    have hl := tendsto_homogeneousLowCommutator_fourier_L2 a ((N + 1 : ℕ) : ℝ) M r ha ha1 hk hR
      (N + 1) j V f hf hweak
    have hlow := hl.eventually (gt_mem_nhds (show 0 < ε / 4 by linarith))
    filter_upwards [hlow] with n hn
    have hh : (∫ ξ : E, ‖radianFourierKernel
        (homogeneousOrderedCommutator (N + 1) j V
          (homogeneousHighFrequencyPart r hRp (f n))) ξ‖ ^ 2) < ε / 4 := by
      have he := (homogeneousHighFrequencyPart_energy_le (N + 1) r (by positivity) hRp (f n)).trans
        (henergy n)
      calc
        _ ≤ (c / (r : ℝ) * J) ^ 2 *
            homogeneousFrequencyEnergy (N + 1)
              (radianFourierKernel (homogeneousHighFrequencyPart r hRp (f n))) :=
          homogeneousOrderedCommutator_high_energy N j V
            (homogeneousHighFrequencyPart r hRp (f n)) r hR
            (homogeneousHighFrequencyPart_zero r hRp (f n))
        _ ≤ (c / (r : ℝ) * J) ^ 2 * D := mul_le_mul_of_nonneg_left he (sq_nonneg _)
        _ = ((c * J) / (r : ℝ)) ^ 2 * D := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        _ < ε / 4 := hr
    have hb := commutator_split_energy (N + 1) j V (f n) r hRp
    linarith

theorem tendsto_homogeneousSchwartzCommutator_physicalL2 (a M : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < ((N + 1 : ℕ) : ℝ))
    (j : Fin (N + 1) → Fin 12) (V : 𝓢(E, ℂ)) (f : ℕ → 𝓢(E, ℂ))
    (hf : ∀ n, ‖homogeneousSchwartzEmbedding a ((N + 1 : ℕ) : ℝ) ha ha1 hk (f n)‖ ≤ M)
    (hweak : ∀ ℓ : HomogeneousY a ((N + 1 : ℕ) : ℝ) →L[ℝ] ℂ,
      Tendsto (fun n => ℓ (homogeneousSchwartzEmbedding a ((N + 1 : ℕ) : ℝ) ha ha1 hk (f n)))
        atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x : E, ‖homogeneousOrderedCommutator (N + 1) j V (f n) x‖ ^ 2)
      atTop (𝓝 0) := by
  have ht := tendsto_homogeneousSchwartzCommutator_fourierL2 a M N ha ha1 hk j V f hf hweak
  have he (n : ℕ) : (∫ x : E, ‖homogeneousOrderedCommutator (N + 1) j V (f n) x‖ ^ 2) =
      ((2 * Real.pi) ^ (12 : ℕ))⁻¹ *
        ∫ ξ : E, ‖radianFourierKernel (homogeneousOrderedCommutator (N + 1) j V (f n)) ξ‖ ^ 2 := by
    have h := radianFourier_energy_zero (homogeneousOrderedCommutator (N + 1) j V (f n))
    simp only [homogeneousFrequencyEnergy, mul_zero, Real.rpow_zero, one_mul] at h
    rw [h, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  simp_rw [he]
  simpa only [mul_zero] using ht.const_mul (((2 * Real.pi) ^ (12 : ℕ))⁻¹)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCommutatorCompletion
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Completing the compact commutator in the input variable

Approximation in the actual Y norm transfers the Schwartz result to every
bounded weakly null sequence, without an additional compactness hypothesis.
-/

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem schwartzLp2_norm_sq (f : 𝓢(E, ℂ)) :
    ‖f.toLp 2 volume‖ ^ 2 = ∫ x : E, ‖f x‖ ^ 2 := by
  have h := real_inner_self_eq_norm_sq (f.toLp 2 volume)
  rw [L2.inner_def] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards [SchwartzMap.coeFn_toLp f 2 volume] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

theorem tendsto_homogeneousTopCommutator_Schwartz_input (a M : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < ((N + 1 : ℕ) : ℝ))
    (j : Fin (N + 1) → Fin 12) (V : 𝓢(E, ℂ)) (f : ℕ → 𝓢(E, ℂ))
    (hf : ∀ n, ‖homogeneousSchwartzEmbedding a ((N + 1 : ℕ) : ℝ) ha ha1 hk (f n)‖ ≤ M)
    (hweak : ∀ ℓ : HomogeneousY a ((N + 1 : ℕ) : ℝ) →L[ℝ] ℂ,
      Tendsto (fun n => ℓ (homogeneousSchwartzEmbedding a ((N + 1 : ℕ) : ℝ) ha ha1 hk (f n)))
        atTop (𝓝 0)) :
    Tendsto (fun n => homogeneousTopCommutator a (N + 1) ha ha1 hk j
      (homogeneousSchwartzEmbedding a ((N + 1 : ℕ) : ℝ) ha ha1 hk V)
      (homogeneousSchwartzEmbedding a ((N + 1 : ℕ) : ℝ) ha ha1 hk (f n))) atTop (𝓝 0) := by
  have ht := tendsto_homogeneousSchwartzCommutator_physicalL2 a M N ha ha1 hk j V f hf hweak
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp ht
  simpa only [Function.comp_def, homogeneousTopCommutator_Schwartz, ← schwartzLp2_norm_sq,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs

theorem tendsto_homogeneousTopCommutator_Schwartz_coefficient (a M : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < ((N + 1 : ℕ) : ℝ))
    (j : Fin (N + 1) → Fin 12) (V : 𝓢(E, ℂ))
    (u : ℕ → HomogeneousY a ((N + 1 : ℕ) : ℝ)) (hu : ∀ n, ‖u n‖ ≤ M)
    (hweak : ∀ ℓ : HomogeneousY a ((N + 1 : ℕ) : ℝ) →L[ℝ] ℂ,
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => homogeneousTopCommutator a (N + 1) ha ha1 hk j
      (homogeneousSchwartzEmbedding a ((N + 1 : ℕ) : ℝ) ha ha1 hk V) (u n)) atTop (𝓝 0) := by
  let S := homogeneousSchwartzEmbedding a ((N + 1 : ℕ) : ℝ) ha ha1 hk
  have hd := homogeneousSchwartzEmbedding_dense a ((N + 1 : ℕ) : ℝ) ha ha1 hk
  have hchoose (n : ℕ) : ∃ f : 𝓢(E, ℂ), dist (u n) (S f) < 1 / ((n : ℝ) + 1) :=
    hd.exists_dist_lt (u n) (by positivity)
  choose f hf using hchoose
  have herrBound (n : ℕ) : ‖S (f n) - u n‖ ≤ 1 / ((n : ℝ) + 1) := by
    simpa only [dist_eq_norm, norm_sub_rev] using (hf n).le
  have herr : Tendsto (fun n => S (f n) - u n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun n => norm_nonneg _) herrBound
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hfb (n : ℕ) : ‖S (f n)‖ ≤ M + 1 := by
    have hδ : 1 / ((n : ℝ) + 1) ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    calc
      _ ≤ ‖S (f n) - u n‖ + ‖u n‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + M := add_le_add ((herrBound n).trans hδ) (hu n)
      _ = _ := add_comm _ _
  have hfw (ℓ : HomogeneousY a ((N + 1 : ℕ) : ℝ) →L[ℝ] ℂ) :
      Tendsto (fun n => ℓ (S (f n))) atTop (𝓝 0) := by
    have h := (ℓ.continuous.continuousAt.tendsto.comp herr).add (hweak ℓ)
    simpa only [Function.comp_apply, map_sub, map_zero, sub_add_cancel, add_zero] using h
  let T := homogeneousTopCommutator a (N + 1) ha ha1 hk j (S V)
  have hs := tendsto_homogeneousTopCommutator_Schwartz_input a (M + 1) N ha ha1 hk j V f hfb hfw
  have he := T.continuous.continuousAt.tendsto.comp herr
  have h := hs.sub he
  simpa only [T, S, Function.comp_apply, map_sub, map_zero, sub_sub_cancel, sub_zero] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCommutatorPotential
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact commutator for every actual Y coefficient

The coefficient approximation is in the faithful physical algebra norm.
In particular the theorem applies to the coefficients of the constructed
profile, without assuming extra rapid decay for that profile.
-/

open Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

theorem tendsto_homogeneousTopCommutator (a M : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < ((N + 1 : ℕ) : ℝ))
    (j : Fin (N + 1) → Fin 12) (V : HomogeneousY a ((N + 1 : ℕ) : ℝ))
    (u : ℕ → HomogeneousY a ((N + 1 : ℕ) : ℝ)) (hu : ∀ n, ‖u n‖ ≤ M)
    (hweak : ∀ ℓ : HomogeneousY a ((N + 1 : ℕ) : ℝ) →L[ℝ] ℂ,
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => homogeneousTopCommutator a (N + 1) ha ha1 hk j V (u n))
      atTop (𝓝 0) := by
  let T := homogeneousTopCommutator a (N + 1) ha ha1 hk j
  let C := ‖T‖
  have hC : 0 ≤ C := norm_nonneg T
  have hM : 0 ≤ M := (norm_nonneg (u 0)).trans (hu 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply tendsto_order.2
  constructor
  · intro r hr
    exact Eventually.of_forall (fun n => hr.trans_le (norm_nonneg _))
  · intro ε hε
    let δ := ε / (2 * (C * M + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨φ, hφ⟩ := (homogeneousSchwartzEmbedding_dense a ((N + 1 : ℕ) : ℝ) ha ha1 hk).exists_dist_lt V hδ
    let Vφ := homogeneousSchwartzEmbedding a ((N + 1 : ℕ) : ℝ) ha ha1 hk φ
    have hdiff : ‖V - Vφ‖ < δ := by simpa only [dist_eq_norm] using hφ
    have hs := tendsto_homogeneousTopCommutator_Schwartz_coefficient a M N ha ha1 hk j φ u hu hweak
    have he := hs.norm.eventually (gt_mem_nhds (show ‖(0 : MeasureTheory.Lp ℂ 2
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 12))))‖ < ε / 2 by
        simpa only [norm_zero] using half_pos hε))
    have hδbound : C * δ * M ≤ ε / 2 := by
      have hid : δ * (2 * (C * M + 1)) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith [hδ.le]
    filter_upwards [he] with n hn
    have herror : ‖T (V - Vφ) (u n)‖ ≤ ε / 2 := calc
      _ ≤ C * ‖V - Vφ‖ * ‖u n‖ := T.le_opNorm₂ _ _
      _ ≤ C * ‖V - Vφ‖ * M := mul_le_mul_of_nonneg_left (hu n)
        (mul_nonneg hC (norm_nonneg _))
      _ ≤ C * δ * M := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiff.le hC) hM
      _ ≤ ε / 2 := hδbound
    have hsum : T V (u n) = T Vφ (u n) + T (V - Vφ) (u n) := by
      simp only [map_sub, sub_apply]
      abel
    change ‖T V (u n)‖ < ε
    calc
      _ = ‖T Vφ (u n) + T (V - Vφ) (u n)‖ := congrArg norm hsum
      _ ≤ ‖T Vφ (u n)‖ + ‖T (V - Vφ) (u n)‖ := norm_add_le _ _
      _ < ε := by linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLocalL2Energy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact physical local L² norm and radius monotonicity -/

open MeasureTheory Set

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousLocalL2Observation_norm_sq (a k R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u : HomogeneousY a k) :
    ‖homogeneousLocalL2Observation a k R ha ha1 hk u‖ ^ 2 =
      ∫ x in Metric.closedBall (0 : E) R, ‖homogeneousPhysicalCLM a k ha ha1 hk u x‖ ^ 2 := by
  let f := homogeneousLocalL2Observation a k R ha ha1 hk u
  have h := real_inner_self_eq_norm_sq f
  rw [L2.inner_def] at h
  calc
    ‖f‖ ^ 2 = ∫ x : Metric.closedBall (0 : E) R,
        ‖homogeneousPhysicalCLM a k ha ha1 hk u x‖ ^ 2 ∂homogeneousBallMeasure R := by
      rw [← h]
      apply integral_congr_ae
      filter_upwards [homogeneousLocalL2Observation_ae a k R ha ha1 hk u] with x hx
      change inner ℝ (f x) (f x) = _
      rw [show f x = homogeneousPhysicalCLM a k ha ha1 hk u x from hx,
        real_inner_self_eq_norm_sq]
    _ = _ := by
      unfold homogeneousBallMeasure
      rw [integral_subtype_comap measurableSet_closedBall
        (fun x : E => ‖homogeneousPhysicalCLM a k ha ha1 hk u x‖ ^ 2),
        Measure.restrict_restrict measurableSet_closedBall, inter_self]

theorem homogeneousLocalL2Observation_norm_mono (a k R S : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hRS : R ≤ S) (u : HomogeneousY a k) :
    ‖homogeneousLocalL2Observation a k R ha ha1 hk u‖ ≤
      ‖homogeneousLocalL2Observation a k S ha ha1 hk u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [homogeneousLocalL2Observation_norm_sq, homogeneousLocalL2Observation_norm_sq]
  apply setIntegral_mono_set
    (((homogeneousPhysicalCLM a k ha ha1 hk u).continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : E) S))
    (ae_of_all _ (fun x => sq_nonneg _))
  exact ae_of_all _ (fun x hx => (Metric.closedBall_subset_closedBall hRS) hx)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousObservationSeparates
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Local physical L² observations separate the faithful Y space -/

open MeasureTheory Set

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousLocalL2_zero_on_ball (a k R : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u : HomogeneousY a k)
    (hu : homogeneousLocalL2Observation a k R ha ha1 hk u = 0) :
    EqOn (homogeneousPhysicalCLM a k ha ha1 hk u) 0 (Metric.ball (0 : E) R) := by
  have hsub : ∀ᵐ x : Metric.closedBall (0 : E) R ∂homogeneousBallMeasure R,
      homogeneousPhysicalCLM a k ha ha1 hk u x = 0 := by
    filter_upwards [homogeneousLocalL2Observation_ae a k R ha ha1 hk u,
      Lp.coeFn_zero ℂ 2 (homogeneousBallMeasure R)] with x hx hz
    rw [hu] at hx
    exact hx.symm.trans hz
  have hclosed : ∀ᵐ x : E ∂volume.restrict (Metric.closedBall (0 : E) R),
      homogeneousPhysicalCLM a k ha ha1 hk u x = 0 := by
    have h := (ae_restrict_iff_subtype (μ := volume.restrict (Metric.closedBall (0 : E) R))
      (p := fun x : E => homogeneousPhysicalCLM a k ha ha1 hk u x = 0)
      measurableSet_closedBall).mpr hsub
    simpa only [Measure.restrict_restrict measurableSet_closedBall, inter_self] using h
  have hopen := ae_restrict_of_ae_restrict_of_subset Metric.ball_subset_closedBall hclosed
  exact Measure.eqOn_open_of_ae_eq hopen Metric.isOpen_ball
    (homogeneousPhysicalCLM a k ha ha1 hk u).continuous.continuousOn continuous_const.continuousOn

theorem homogeneousLocalL2_observations_separate (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (u : HomogeneousY a k)
    (hu : ∀ R : ℝ, 0 < R → homogeneousLocalL2Observation a k R ha ha1 hk u = 0) :
    u = 0 := by
  apply homogeneousPhysicalCLM_injective a k ha ha1 hk
  rw [map_zero]
  apply DFunLike.ext
  intro x
  have he := homogeneousLocalL2_zero_on_ball a k (‖x‖ + 1) ha ha1 hk u
    (hu (‖x‖ + 1) (by positivity))
  exact he (by simpa only [Metric.mem_ball, dist_zero_right] using lt_add_one ‖x‖)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCompactLocalEstimate
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The local physical observation form of a compact Y error

A failure of the estimate produces unit vectors with vanishing observation
on expanding balls. Their weak subsequential limit is zero by faithfulness
of the physical realization, contradicting the proved compact-error bound.
-/

open MeasureTheory Filter Topology

namespace DefocusingNLS

theorem homogeneousCompactOperator_local_estimate
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (T : HomogeneousY a k →L[ℝ] F)
    (hcompact : ∀ (M : ℝ) (u : ℕ → HomogeneousY a k), (∀ n, ‖u n‖ ≤ M) →
      (∀ ℓ : HomogeneousY a k →L[ℝ] ℂ, Tendsto (fun n => ℓ (u n)) atTop (𝓝 0)) →
      Tendsto (fun n => T (u n)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ u : HomogeneousY a k,
      ‖T u‖ ≤ ε * ‖u‖ + C * ‖homogeneousLocalL2Observation a k R ha ha1 hk u‖ := by
  by_contra! h
  have hex (n : ℕ) : ∃ u : HomogeneousY a k,
      ε * ‖u‖ + ((n : ℝ) + 1) *
        ‖homogeneousLocalL2Observation a k ((n : ℝ) + 1) ha ha1 hk u‖ < ‖T u‖ :=
    h ((n : ℝ) + 1) (by positivity) ((n : ℝ) + 1) (by positivity)
  choose u hu using hex
  have hup (n : ℕ) : 0 < ‖u n‖ := by
    by_contra hn
    have hz : u n = 0 := norm_eq_zero.mp (le_antisymm (le_of_not_gt hn) (norm_nonneg _))
    simpa only [hz, map_zero, norm_zero, mul_zero, add_zero, lt_self_iff_false] using hu n
  let w : ℕ → HomogeneousY a k := fun n => (‖u n‖)⁻¹ • u n
  have hwn (n : ℕ) : ‖w n‖ = 1 := by
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hup n)),
      inv_mul_cancel₀ (hup n).ne']
  have hTn (n : ℕ) : ‖T (w n)‖ = ‖T (u n)‖ / ‖u n‖ := by
    dsimp only [w]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hup n))]
    exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  have hJn (n : ℕ) :
      ‖homogeneousLocalL2Observation a k ((n : ℝ) + 1) ha ha1 hk (w n)‖ =
        ‖homogeneousLocalL2Observation a k ((n : ℝ) + 1) ha ha1 hk (u n)‖ / ‖u n‖ := by
    dsimp only [w]
    rw [ContinuousLinearMap.map_smul_of_tower, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hup n))]
    exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  have hstep (n : ℕ) : ε + ((n : ℝ) + 1) *
      ‖homogeneousLocalL2Observation a k ((n : ℝ) + 1) ha ha1 hk (w n)‖ < ‖T (w n)‖ := by
    rw [hTn, hJn]
    calc
      _ = (ε * ‖u n‖ + ((n : ℝ) + 1) *
          ‖homogeneousLocalL2Observation a k ((n : ℝ) + 1) ha ha1 hk (u n)‖) / ‖u n‖ := by
        field_simp [(hup n).ne']
      _ < _ := div_lt_div_of_pos_right (hu n) (hup n)
  have hJbound (n : ℕ) :
      ‖homogeneousLocalL2Observation a k ((n : ℝ) + 1) ha ha1 hk (w n)‖ ≤
        ‖T‖ / ((n : ℝ) + 1) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have ht := T.le_opNorm (w n)
    rw [hwn, mul_one] at ht
    nlinarith [hstep n]
  have hJzero (R : ℝ) :
      Tendsto (fun n => homogeneousLocalL2Observation a k R ha ha1 hk (w n)) atTop (𝓝 0) := by
    obtain ⟨N, hRN⟩ := exists_nat_gt R
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _))
      (g := fun n : ℕ => ‖T‖ / ((n : ℝ) + 1))
    · filter_upwards [eventually_ge_atTop N] with n hn
      have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
      exact (homogeneousLocalL2Observation_norm_mono a k R ((n : ℝ) + 1)
        ha ha1 hk (by linarith) (w n)).trans (hJbound n)
    · simpa only [div_eq_mul_inv, one_mul, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ‖T‖
  obtain ⟨v, _hv, φ, hφ, hw⟩ := homogeneousY_weak_subsequence a k 1 ha1 hk w
    (fun n => (hwn n).le)
  have hv0 : v = 0 := by
    apply homogeneousLocalL2_observations_separate a k ha ha1 hk v
    intro R _hR
    let J := homogeneousLocalL2Observation a k R ha ha1 hk
    let ℓ : HomogeneousY a k →L[ℝ] ℂ := ((innerSL ℂ (J v)).comp J).restrictScalars ℝ
    have h₁ := hw ℓ
    have h₂ := (innerSL ℂ (J v)).continuous.continuousAt.tendsto.comp
      ((hJzero R).comp hφ.tendsto_atTop)
    have he := tendsto_nhds_unique h₁ h₂
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    simpa only [ℓ, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_zero_right] using he
  have hTzero := hcompact 1 (fun n => w (φ n)) (fun n => (hwn (φ n)).le)
    (fun ℓ => by simpa only [hv0, map_zero] using hw ℓ)
  have he := hTzero.norm.eventually (gt_mem_nhds (show ‖(0 : F)‖ < ε by simpa using hε))
  obtain ⟨n, hn⟩ := he.exists
  have hn' := hstep (φ n)
  have hnonneg : 0 ≤ ((φ n : ℝ) + 1) *
      ‖homogeneousLocalL2Observation a k ((φ n : ℝ) + 1) ha ha1 hk (w (φ n))‖ := by positivity
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLowCompact
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact low-order action of a fixed physical coefficient

The frequency interpolation inequality extends from Schwartz functions to
the faithful completion, using the actual weighted physical L² observation.
Consequently the low Sobolev part of multiplication by a fixed Schwartz
coefficient vanishes on every bounded weakly null sequence.
-/

open MeasureTheory Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousLowEnergy_coefficient_interpolation (a k ε : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hε : 0 < ε) (V : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : HomogeneousY a k,
      ‖homogeneousLowEnergy a k ha1 hk
        (homogeneousYProduct a k ha ha1 hk
          (homogeneousSchwartzEmbedding a k ha ha1 hk V) f)‖ ^ 2 ≤
      ε * ‖homogeneousYProduct a k ha ha1 hk
        (homogeneousSchwartzEmbedding a k ha ha1 hk V) f‖ ^ 2 +
      C * ‖homogeneousWeightedObservation a k ha ha1 hk V (V.memLp 2) f‖ ^ 2 := by
  obtain ⟨C, hC, hc⟩ := homogeneousLowEnergy_schwartz_interpolation a k ε ha ha1 hk hε V
  refine ⟨C, hC, fun f => ?_⟩
  let B := homogeneousYProduct a k ha ha1 hk (homogeneousSchwartzEmbedding a k ha ha1 hk V)
  let L := homogeneousLowEnergy a k ha1 hk
  let W := homogeneousWeightedObservation a k ha ha1 hk V (V.memLp 2)
  refine (homogeneousSchwartzEmbedding_dense a k ha ha1 hk).induction_on
    (p := fun f : HomogeneousY a k => ‖L (B f)‖ ^ 2 ≤ ε * ‖B f‖ ^ 2 + C * ‖W f‖ ^ 2) f ?_ ?_
  · apply isClosed_le <;> fun_prop
  · exact hc

theorem tendsto_homogeneousLowEnergy_schwartzCoefficient (a k M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (V : 𝓢(E, ℂ)) (u : ℕ → HomogeneousY a k) (hu : ∀ n, ‖u n‖ ≤ M)
    (hweak : ∀ ℓ : HomogeneousY a k →L[ℝ] ℂ,
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖homogeneousLowEnergy a k ha1 hk
      (homogeneousYProduct a k ha ha1 hk
        (homogeneousSchwartzEmbedding a k ha ha1 hk V) (u n))‖ ^ 2) atTop (𝓝 0) := by
  let B := homogeneousYProduct a k ha ha1 hk (homogeneousSchwartzEmbedding a k ha ha1 hk V)
  let D := ‖B‖ * M
  have hM : 0 ≤ M := (norm_nonneg (u 0)).trans (hu 0)
  have hD : 0 ≤ D := mul_nonneg (norm_nonneg _) hM
  have hn (n : ℕ) : ‖B (u n)‖ ≤ D :=
    (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu n) (norm_nonneg _))
  have hobs : Tendsto (fun n => ‖homogeneousWeightedObservation a k ha ha1 hk
      V (V.memLp 2) (u n)‖ ^ 2) atTop (𝓝 0) := by
    simpa only [homogeneousWeightedObservation_norm_sq] using
      tendsto_homogeneousPhysical_weighted_L2_of_weakNull a k M ha ha1 hk V (V.memLp 2) u hu hweak
  apply tendsto_order.2
  constructor
  · intro r hr
    exact Filter.Eventually.of_forall (fun n => hr.trans_le (sq_nonneg _))
  · intro ε hε
    let δ := ε / (2 * (D ^ 2 + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨C, _hC, hc⟩ := homogeneousLowEnergy_coefficient_interpolation a k δ ha ha1 hk hδ V
    have hs := (hobs.const_mul C).eventually
      (gt_mem_nhds (show C * 0 < ε / 2 by simpa only [mul_zero] using half_pos hε))
    have hδD : δ * D ^ 2 ≤ ε / 2 := by
      have he : δ * (2 * (D ^ 2 + 1)) = ε := div_mul_cancel₀ _ (by positivity)
      nlinarith [hδ.le]
    filter_upwards [hs] with n hsmall
    have hi := hc (u n)
    have hb := (sq_le_sq₀ (norm_nonneg _) hD).mpr (hn n)
    have hm := mul_le_mul_of_nonneg_left hb hδ.le
    change ‖homogeneousLowEnergy a k ha1 hk (B (u n))‖ ^ 2 < ε
    linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousProductCompact
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact low-energy multiplication for every coefficient in Y

Density of physical Schwartz functions in the actual Y norm and the proved
bilinear product bound extend the compact observation result to every fixed
Y coefficient. This applies to the polynomial coefficients of the actual
odd-power linearization.
-/

open Filter Topology
open scoped SchwartzMap

namespace DefocusingNLS

theorem tendsto_homogeneousLowEnergy_product (a k M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (V : HomogeneousY a k) (u : ℕ → HomogeneousY a k) (hu : ∀ n, ‖u n‖ ≤ M)
    (hweak : ∀ ℓ : HomogeneousY a k →L[ℝ] ℂ,
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => homogeneousLowEnergy a k ha1 hk
      (homogeneousYProduct a k ha ha1 hk V (u n))) atTop (𝓝 0) := by
  let B := homogeneousYProduct a k ha ha1 hk
  let L := homogeneousLowEnergy a k ha1 hk
  let C := ‖B‖
  have hC : 0 ≤ C := norm_nonneg B
  have hM : 0 ≤ M := (norm_nonneg (u 0)).trans (hu 0)
  have hnorm : Tendsto (fun n => ‖L (B V (u n))‖) atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro r hr
      exact Filter.Eventually.of_forall (fun n => hr.trans_le (norm_nonneg _))
    · intro ε hε
      let δ := ε / (2 * (C * M + 1))
      have hδ : 0 < δ := div_pos hε (by positivity)
      obtain ⟨φ, hφ⟩ := (homogeneousSchwartzEmbedding_dense a k ha ha1 hk).exists_dist_lt V hδ
      let Vφ := homogeneousSchwartzEmbedding a k ha ha1 hk φ
      have hdiff : ‖V - Vφ‖ < δ := by simpa only [dist_eq_norm] using hφ
      have hs := tendsto_homogeneousLowEnergy_schwartzCoefficient a k M ha ha1 hk φ u hu hweak
      have hs' : Tendsto (fun n => ‖L (B Vφ (u n))‖) atTop (𝓝 0) := by
        have h := Real.continuous_sqrt.continuousAt.tendsto.comp hs
        change Tendsto (fun n => Real.sqrt (‖L (B Vφ (u n))‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) at h
        simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h
      have he := hs'.eventually (gt_mem_nhds (half_pos hε))
      have hδbound : C * δ * M ≤ ε / 2 := by
        have hid : δ * (2 * (C * M + 1)) = ε := div_mul_cancel₀ _ (by positivity)
        nlinarith [hδ.le]
      filter_upwards [he] with n hn
      have herror : ‖L (B (V - Vφ) (u n))‖ ≤ ε / 2 := calc
        _ ≤ ‖B (V - Vφ) (u n)‖ := homogeneousLowEnergy_norm_le a k ha1 hk _
        _ ≤ C * ‖V - Vφ‖ * ‖u n‖ := B.le_opNorm₂ _ _
        _ ≤ C * ‖V - Vφ‖ * M := mul_le_mul_of_nonneg_left (hu n)
          (mul_nonneg hC (norm_nonneg _))
        _ ≤ C * δ * M := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiff.le hC) hM
        _ ≤ ε / 2 := hδbound
      have hsum : L (B V (u n)) = L (B Vφ (u n)) + L (B (V - Vφ) (u n)) := by
        simp only [map_sub, sub_apply]
        abel
      calc
        ‖L (B V (u n))‖ = ‖L (B Vφ (u n)) + L (B (V - Vφ) (u n))‖ := congrArg norm hsum
        _ ≤ ‖L (B Vφ (u n))‖ + ‖L (B (V - Vφ) (u n))‖ := norm_add_le _ _
        _ < ε := by linarith
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sub_zero] using hnorm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLinearizedCompact
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact low-order part of the actual linearized potential

The two coefficients of the odd-power derivative are actual vectors in Y.
Their physical formulas identify the algebraic decomposition, so the
low-order compactness theorem applies directly to the Schrödinger potential.
-/

open Filter Topology
open scoped ComplexConjugate ZeroAtInfty

namespace DefocusingNLS

theorem homogeneousLinearizedPotential_decomposition (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (q v : HomogeneousY a k) :
    homogeneousLinearizedPotential a k ha ha1 hk (m + 1) q v =
      homogeneousYProduct a k ha ha1 hk
        (homogeneousLinearizedFirstCoefficient a k ha ha1 hk m q) v +
      homogeneousYProduct a k ha ha1 hk
        (homogeneousLinearizedSecondCoefficient a k ha ha1 hk m q)
        (homogeneousConjugation a k ha ha1 hk v) := by
  apply homogeneousPhysicalCLM_injective a k ha ha1 hk
  apply DFunLike.ext
  intro x
  rw [homogeneousLinearizedPotential_physical, map_add, ZeroAtInftyContinuousMap.add_apply]
  simp only [homogeneousYProduct_physical, homogeneousLinearizedFirstCoefficient,
    homogeneousLinearizedSecondCoefficient, map_smul, ZeroAtInftyContinuousMap.smul_apply,
    homogeneousConjugation_physical, homogeneousOddPower_physical, smul_eq_mul,
    oddPowerDerivative, oddPowerNonlinearity, add_apply,
    smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearEquiv.coe_coe,
    starL'_apply, starRingEnd_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
  ring

theorem tendsto_homogeneousLowEnergy_linearizedPotential (a k M : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (q : HomogeneousY a k)
    (u : ℕ → HomogeneousY a k) (hu : ∀ n, ‖u n‖ ≤ M)
    (hweak : ∀ ℓ : HomogeneousY a k →L[ℝ] ℂ,
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => homogeneousLowEnergy a k ha1 hk
      (homogeneousLinearizedPotential a k ha ha1 hk (m + 1) q (u n))) atTop (𝓝 0) := by
  have hfirst := tendsto_homogeneousLowEnergy_product a k M ha ha1 hk
    (homogeneousLinearizedFirstCoefficient a k ha ha1 hk m q) u hu hweak
  have hconj (ℓ : HomogeneousY a k →L[ℝ] ℂ) :
      Tendsto (fun n => ℓ (homogeneousConjugation a k ha ha1 hk (u n))) atTop (𝓝 0) :=
    hweak (ℓ.comp (homogeneousConjugation a k ha ha1 hk))
  have hsecond := tendsto_homogeneousLowEnergy_product a k M ha ha1 hk
    (homogeneousLinearizedSecondCoefficient a k ha ha1 hk m q)
    (fun n => homogeneousConjugation a k ha ha1 hk (u n))
    (fun n => by simpa only [homogeneousConjugation_norm] using hu n) hconj
  simpa only [homogeneousLinearizedPotential_decomposition, map_add, add_zero] using
    hfirst.add hsecond

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLinearizedCommutator
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact top-order error for the actual odd-power linearization

The first two terms in the displayed identity are exactly the pointwise
principal coefficients acting on the ordered derivative. The remaining
real-linear map vanishes strongly on every bounded weakly null sequence.
-/

open MeasureTheory Filter Topology

namespace DefocusingNLS

theorem homogeneousLinearized_ordered_derivative (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < ((N + 1 : ℕ) : ℝ))
    (j : Fin (N + 1) → Fin 12) (m : ℕ) (q u : HomogeneousY a ((N + 1 : ℕ) : ℝ)) :
    homogeneousPhysicalDerivative a (N + 1) ha ha1 hk j
      (homogeneousLinearizedPotential a ((N + 1 : ℕ) : ℝ) ha ha1 hk (m + 1) q u) =
    homogeneousPhysicalL2Product a ((N + 1 : ℕ) : ℝ) ha ha1 hk
        (homogeneousLinearizedFirstCoefficient a ((N + 1 : ℕ) : ℝ) ha ha1 hk m q)
        (homogeneousPhysicalDerivative a (N + 1) ha ha1 hk j u) +
      homogeneousPhysicalL2Product a ((N + 1 : ℕ) : ℝ) ha ha1 hk
        (homogeneousLinearizedSecondCoefficient a ((N + 1 : ℕ) : ℝ) ha ha1 hk m q)
        (star (homogeneousPhysicalDerivative a (N + 1) ha ha1 hk j u)) +
      homogeneousLinearizedTopCommutator a N ha ha1 hk j m q u := by
  rw [homogeneousLinearizedPotential_decomposition, map_add]
  simp only [homogeneousLinearizedTopCommutator, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    homogeneousTopCommutator_apply, homogeneousTopCommutatorValue,
    homogeneousPhysicalDerivative_conjugation]
  abel

theorem tendsto_homogeneousLinearizedTopCommutator (a M : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < ((N + 1 : ℕ) : ℝ))
    (j : Fin (N + 1) → Fin 12) (m : ℕ) (q : HomogeneousY a ((N + 1 : ℕ) : ℝ))
    (u : ℕ → HomogeneousY a ((N + 1 : ℕ) : ℝ)) (hu : ∀ n, ‖u n‖ ≤ M)
    (hweak : ∀ ℓ : HomogeneousY a ((N + 1 : ℕ) : ℝ) →L[ℝ] ℂ,
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => homogeneousLinearizedTopCommutator a N ha ha1 hk j m q (u n))
      atTop (𝓝 0) := by
  have hfirst := tendsto_homogeneousTopCommutator a M N ha ha1 hk j
    (homogeneousLinearizedFirstCoefficient a ((N + 1 : ℕ) : ℝ) ha ha1 hk m q) u hu hweak
  have hconj (ℓ : HomogeneousY a ((N + 1 : ℕ) : ℝ) →L[ℝ] ℂ) :
      Tendsto (fun n => ℓ (homogeneousConjugation a ((N + 1 : ℕ) : ℝ) ha ha1 hk (u n))) atTop (𝓝 0) :=
    hweak (ℓ.comp (homogeneousConjugation a ((N + 1 : ℕ) : ℝ) ha ha1 hk))
  have hsecond := tendsto_homogeneousTopCommutator a M N ha ha1 hk j
    (homogeneousLinearizedSecondCoefficient a ((N + 1 : ℕ) : ℝ) ha ha1 hk m q)
    (fun n => homogeneousConjugation a ((N + 1 : ℕ) : ℝ) ha ha1 hk (u n))
    (fun n => by simpa only [homogeneousConjugation_norm] using hu n) hconj
  simpa only [homogeneousLinearizedTopCommutator, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', add_zero] using
      hfirst.add hsecond

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCompactErrors
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The whole-space compact-error estimate for the actual potential

The fractional low-order term and the entire ordered top-derivative error
are bounded by an arbitrarily small Y term and a fixed-ball physical L²
observation. Fourier estimates and density establish the compactness
needed for the potential and commutator terms.
-/

open MeasureTheory Filter Topology

namespace DefocusingNLS

theorem homogeneousLinearizedTopCommutator_local_estimate (a ε : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < ((N + 1 : ℕ) : ℝ))
    (j : Fin (N + 1) → Fin 12) (m : ℕ) (q : HomogeneousY a ((N + 1 : ℕ) : ℝ))
    (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ u : HomogeneousY a ((N + 1 : ℕ) : ℝ),
      ‖homogeneousLinearizedTopCommutator a N ha ha1 hk j m q u‖ ≤ ε * ‖u‖ +
        C * ‖homogeneousLocalL2Observation a ((N + 1 : ℕ) : ℝ) R ha ha1 hk u‖ := by
  exact homogeneousCompactOperator_local_estimate a ((N + 1 : ℕ) : ℝ) ha ha1 hk
    (homogeneousLinearizedTopCommutator a N ha ha1 hk j m q)
    (fun M u hu hw => tendsto_homogeneousLinearizedTopCommutator a M N ha ha1 hk j m q u hu hw)
    ε hε

theorem homogeneousLinearizedLowEnergy_local_estimate (a k ε : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (q : HomogeneousY a k) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ u : HomogeneousY a k,
      ‖homogeneousLowEnergy a k ha1 hk (homogeneousLinearizedPotential a k ha ha1 hk (m + 1) q u)‖ ≤
        ε * ‖u‖ + C * ‖homogeneousLocalL2Observation a k R ha ha1 hk u‖ := by
  let T := ((homogeneousLowEnergy a k ha1 hk).restrictScalars ℝ).comp
    (homogeneousLinearizedPotential a k ha ha1 hk (m + 1) q)
  exact homogeneousCompactOperator_local_estimate a k ha ha1 hk T
    (fun M u hu hw => tendsto_homogeneousLowEnergy_linearizedPotential a k M ha ha1 hk m q u hu hw)
    ε hε

theorem homogeneousLinearized_compact_errors (a ε : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < ((N + 1 : ℕ) : ℝ))
    (m : ℕ) (q : HomogeneousY a ((N + 1 : ℕ) : ℝ)) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ u : HomogeneousY a ((N + 1 : ℕ) : ℝ),
      ‖homogeneousLowEnergy a ((N + 1 : ℕ) : ℝ) ha1 hk
        (homogeneousLinearizedPotential a ((N + 1 : ℕ) : ℝ) ha ha1 hk (m + 1) q u)‖ +
      Real.sqrt (∑ j : Fin (N + 1) → Fin 12,
        ‖homogeneousLinearizedTopCommutator a N ha ha1 hk j m q u‖ ^ 2) ≤
      ε * ‖u‖ + C * ‖homogeneousLocalL2Observation a ((N + 1 : ℕ) : ℝ) R ha ha1 hk u‖ := by
  let J := Fin (N + 1) → Fin 12
  let d : ℝ := Fintype.card J
  have hd : 0 < d := by
    change (0 : ℝ) < (Fintype.card J : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  let δ := ε / (2 * d)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hd)
  obtain ⟨R₀, hR₀, C₀, hC₀, h₀⟩ := homogeneousLinearizedLowEnergy_local_estimate a
    ((N + 1 : ℕ) : ℝ) (ε / 2) ha ha1 hk m q (half_pos hε)
  have htop (j : J) := homogeneousLinearizedTopCommutator_local_estimate a δ N ha ha1 hk j m q hδ
  choose R hR C hC hc using htop
  let Rall := R₀ + ∑ j : J, R j
  let Call := C₀ + ∑ j : J, C j
  have hRsum : 0 ≤ ∑ j : J, R j := Finset.sum_nonneg (fun j _ => (hR j).le)
  have hCall : 0 ≤ Call := add_nonneg hC₀ (Finset.sum_nonneg (fun j _ => hC j))
  refine ⟨Rall, by dsimp [Rall] <;> linarith, Call, hCall, fun u => ?_⟩
  let O := ‖homogeneousLocalL2Observation a ((N + 1 : ℕ) : ℝ) Rall ha ha1 hk u‖
  have hlow := h₀ u
  have hO₀ : ‖homogeneousLocalL2Observation a ((N + 1 : ℕ) : ℝ) R₀ ha ha1 hk u‖ ≤ O :=
    homogeneousLocalL2Observation_norm_mono a ((N + 1 : ℕ) : ℝ) R₀ Rall ha ha1 hk
      (by dsimp [Rall] <;> linarith) u
  have hOj (j : J) : ‖homogeneousLocalL2Observation a ((N + 1 : ℕ) : ℝ) (R j) ha ha1 hk u‖ ≤ O := by
    have hj := Finset.single_le_sum (fun j _ => (hR j).le) (Finset.mem_univ j)
    apply homogeneousLocalL2Observation_norm_mono a ((N + 1 : ℕ) : ℝ) (R j) Rall ha ha1 hk
    dsimp [Rall]
    linarith
  have hs : (∑ j : J, ‖homogeneousLinearizedTopCommutator a N ha ha1 hk j m q u‖) ≤
      (ε / 2) * ‖u‖ + (∑ j : J, C j) * O := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun (j : J) _ =>
      (hc j u).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hOj j) (hC j))))
    have he : (Fintype.card J : ℝ) * δ = ε / 2 := by
      change d * δ = ε / 2
      dsimp [δ]
      field_simp [hd.ne']
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.sum_mul, ← mul_assoc, he] using h
  have hroot : Real.sqrt (∑ j : J, ‖homogeneousLinearizedTopCommutator a N ha ha1 hk j m q u‖ ^ 2) ≤
      ∑ j : J, ‖homogeneousLinearizedTopCommutator a N ha ha1 hk j m q u‖ := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨Finset.sum_nonneg (fun _ _ => norm_nonneg _),
      Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)⟩
  have hlow' := hlow.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hO₀ hC₀))
  dsimp only [Call]
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousComplexCoordinates
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Concrete complexification coordinates for the faithful homogeneous space

The two complex channels encode x+i y by (x+i y, J x+i J y), where J is
physical conjugation. Both real coordinates are bounded by the product norm.
-/

open scoped ComplexConjugate

namespace DefocusingNLS

section

variable (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)

local notation "H" => HomogeneousY a k
local notation "J" => homogeneousConjugation a k ha ha1 hk

theorem homogeneousComplexCoordinates_first (z : H × H) :
    homogeneousComplexReal a k ha ha1 hk z +
      Complex.I • homogeneousComplexImag a k ha ha1 hk z = z.1 := by
  simp only [homogeneousComplexReal_apply, homogeneousComplexImag_apply, smul_smul]
  have hc : Complex.I * (-Complex.I / 2) = (1 / 2 : ℂ) := by
    norm_num [div_eq_mul_inv, ← mul_assoc]
  rw [hc]
  match_scalars <;> norm_num

theorem homogeneousComplexCoordinates_second (z : H × H) :
    J (homogeneousComplexReal a k ha ha1 hk z) +
      Complex.I • J (homogeneousComplexImag a k ha ha1 hk z) = z.2 := by
  simp only [homogeneousComplexReal_apply, homogeneousComplexImag_apply,
    homogeneousConjugation_complex_smul, map_add, map_sub, homogeneousConjugation_involutive]
  simp only [smul_smul]
  have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := map_natCast (starRingEnd ℂ) 2
  match_scalars <;>
    simp only [map_div₀, map_neg, Complex.conj_I, map_one, htwo] <;> ring_nf <;> norm_num

theorem homogeneousComplexReal_norm_le (z : H × H) :
    ‖homogeneousComplexReal a k ha ha1 hk z‖ ≤ ‖z‖ := by
  rw [homogeneousComplexReal_apply, norm_smul]
  have hc : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hc]
  have he := norm_add_le z.1 (J z.2)
  rw [homogeneousConjugation_norm] at he
  nlinarith [norm_fst_le z, norm_snd_le z]

theorem homogeneousComplexImag_norm_le (z : H × H) :
    ‖homogeneousComplexImag a k ha ha1 hk z‖ ≤ ‖z‖ := by
  rw [homogeneousComplexImag_apply, norm_smul]
  have hc : ‖(-Complex.I / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hc]
  have he := norm_sub_le z.1 (J z.2)
  rw [homogeneousConjugation_norm] at he
  nlinarith [norm_fst_le z, norm_snd_le z]

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousComplexification
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTimeWeight_cancel _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Complexification of actual real-linear operators on Y

The doubled complex space uses its existing product norm. The factor two
in the norm estimate is harmless for the later fixed long-time contraction.
-/

namespace DefocusingNLS

section

variable (a k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)

local notation "H" => HomogeneousY a k
local notation "J" => homogeneousConjugation a k ha ha1 hk
local notation "X" => homogeneousComplexReal a k ha ha1 hk
local notation "Y" => homogeneousComplexImag a k ha ha1 hk

theorem homogeneousComplexification_real (T : H →L[ℝ] H) (z : H × H) :
    X (homogeneousComplexification a k ha ha1 hk T z) = T (X z) := by
  simp only [homogeneousComplexReal_apply, homogeneousComplexification_apply,
    homogeneousConjugation_complex_smul, map_add, homogeneousConjugation_involutive,
    Complex.conj_I]
  match_scalars <;> ring_nf

theorem homogeneousComplexification_imag (T : H →L[ℝ] H) (z : H × H) :
    Y (homogeneousComplexification a k ha ha1 hk T z) = T (Y z) := by
  simp only [homogeneousComplexImag_apply, homogeneousComplexification_apply,
    homogeneousConjugation_complex_smul, map_add, homogeneousConjugation_involutive,
    Complex.conj_I, smul_add, smul_sub, smul_smul]
  match_scalars
  all_goals ring_nf
  all_goals norm_num [Complex.I_sq]

@[simp] theorem homogeneousComplexification_id :
    homogeneousComplexification a k ha ha1 hk (ContinuousLinearMap.id ℝ H) =
      ContinuousLinearMap.id ℂ (H × H) := by
  apply ContinuousLinearMap.ext
  intro z
  change (X z + Complex.I • Y z, J (X z) + Complex.I • J (Y z)) = z
  apply Prod.ext
  · exact homogeneousComplexCoordinates_first a k ha ha1 hk z
  · exact homogeneousComplexCoordinates_second a k ha ha1 hk z

theorem homogeneousComplexification_comp (T S : H →L[ℝ] H) :
    homogeneousComplexification a k ha ha1 hk (T.comp S) =
      (homogeneousComplexification a k ha ha1 hk T).comp
        (homogeneousComplexification a k ha ha1 hk S) := by
  apply ContinuousLinearMap.ext
  intro z
  change homogeneousComplexification a k ha ha1 hk (T.comp S) z =
    homogeneousComplexification a k ha ha1 hk T
      (homogeneousComplexification a k ha ha1 hk S z)
  rw [homogeneousComplexification_apply, homogeneousComplexification_apply,
    homogeneousComplexification_real, homogeneousComplexification_imag]
  rfl

theorem homogeneousComplexification_add (T S : H →L[ℝ] H) :
    homogeneousComplexification a k ha ha1 hk (T + S) =
      homogeneousComplexification a k ha ha1 hk T +
        homogeneousComplexification a k ha ha1 hk S := by
  apply ContinuousLinearMap.ext
  intro z
  apply Prod.ext <;>
    simp only [homogeneousComplexification_apply, add_apply,
      Prod.fst_add, Prod.snd_add, map_add, smul_add] <;> match_scalars <;> ring_nf

theorem homogeneousComplexification_apply_norm_le (T : H →L[ℝ] H) (z : H × H) :
    ‖homogeneousComplexification a k ha ha1 hk T z‖ ≤ 2 * ‖T‖ * ‖z‖ := by
  have hX := homogeneousComplexReal_norm_le a k ha ha1 hk z
  have hY := homogeneousComplexImag_norm_le a k ha ha1 hk z
  have hTX : ‖T (X z)‖ ≤ ‖T‖ * ‖z‖ :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hX (norm_nonneg T))
  have hTY : ‖T (Y z)‖ ≤ ‖T‖ * ‖z‖ :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hY (norm_nonneg T))
  rw [homogeneousComplexification_apply, Prod.norm_def]
  apply max_le
  · have h := norm_add_le (T (X z)) (Complex.I • T (Y z))
    simp only [norm_smul, Complex.norm_I, one_mul] at h
    linarith
  · have h := norm_add_le (J (T (X z))) (Complex.I • J (T (Y z)))
    simp only [norm_smul, Complex.norm_I, one_mul, homogeneousConjugation_norm] at h
    linarith

theorem homogeneousComplexification_norm_le (T : H →L[ℝ] H) :
    ‖homogeneousComplexification a k ha ha1 hk T‖ ≤ 2 * ‖T‖ := by
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (homogeneousComplexification_apply_norm_le a k ha ha1 hk T)

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFreeEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact free energy rates on the completed space

The low and high squared Sobolev norms acquire the factors exp(-a s)
and exp((6-2a-k)s). Density extends the identities from Schwartz data to
every element of the faithful Y space.
-/

open scoped SchwartzMap

namespace DefocusingNLS

theorem homogeneousLowEnergy_free (a b k s : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) :
    ‖homogeneousLowEnergy a k ha1 hk (homogeneousFreeOperator a b k s ha ha1 hk f)‖ ^ 2 =
      Real.exp (-a * s) * ‖homogeneousLowEnergy a k ha1 hk f‖ ^ 2 := by
  have h : (fun g : HomogeneousY a k =>
      ‖homogeneousLowEnergy a k ha1 hk (homogeneousFreeOperator a b k s ha ha1 hk g)‖ ^ 2) =
      (fun g => Real.exp (-a * s) * ‖homogeneousLowEnergy a k ha1 hk g‖ ^ 2) :=
    (homogeneousFrequencyEmbedding_dense a k ha ha1 hk).equalizer
    (((homogeneousLowEnergy a k ha1 hk).continuous.comp
      (homogeneousFreeOperator a b k s ha ha1 hk).continuous).norm.pow 2)
    (continuous_const.mul ((homogeneousLowEnergy a k ha1 hk).continuous.norm.pow 2)) (by
      funext ψ
      simp only [Function.comp_apply]
      rw [homogeneousFreeOperator_on_Schwartz, homogeneousLowEnergy_Schwartz_norm_sq,
        homogeneousLowEnergy_Schwartz_norm_sq, homogeneousFreeFourier_energy]
      have he : 6 - 2 * a - (6 - a) = -a := by ring
      rw [he]
      ring)
  exact congrFun h f

theorem homogeneousHighEnergy_free (a b k s : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f : HomogeneousY a k) :
    ‖homogeneousHighEnergy a k ha1 hk (homogeneousFreeOperator a b k s ha ha1 hk f)‖ ^ 2 =
      Real.exp ((6 - 2 * a - k) * s) * ‖homogeneousHighEnergy a k ha1 hk f‖ ^ 2 := by
  have h : (fun g : HomogeneousY a k =>
      ‖homogeneousHighEnergy a k ha1 hk (homogeneousFreeOperator a b k s ha ha1 hk g)‖ ^ 2) =
      (fun g => Real.exp ((6 - 2 * a - k) * s) * ‖homogeneousHighEnergy a k ha1 hk g‖ ^ 2) :=
    (homogeneousFrequencyEmbedding_dense a k ha ha1 hk).equalizer
    (((homogeneousHighEnergy a k ha1 hk).continuous.comp
      (homogeneousFreeOperator a b k s ha ha1 hk).continuous).norm.pow 2)
    (continuous_const.mul ((homogeneousHighEnergy a k ha1 hk).continuous.norm.pow 2)) (by
      funext ψ
      simp only [Function.comp_apply]
      rw [homogeneousFreeOperator_on_Schwartz, homogeneousHighEnergy_Schwartz_norm_sq,
        homogeneousHighEnergy_Schwartz_norm_sq, homogeneousFreeFourier_energy]
      ring)
  exact congrFun h f

theorem homogeneousLowEnergy_free_inner (a b k s : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f g : HomogeneousY a k) :
    inner ℝ (homogeneousLowEnergy a k ha1 hk (homogeneousFreeOperator a b k s ha ha1 hk f))
      (homogeneousLowEnergy a k ha1 hk (homogeneousFreeOperator a b k s ha ha1 hk g)) =
      Real.exp (-a * s) * inner ℝ (homogeneousLowEnergy a k ha1 hk f)
        (homogeneousLowEnergy a k ha1 hk g) := by
  have h := homogeneousLowEnergy_free a b k s ha ha1 hk (f + g)
  simp only [map_add] at h
  rw [norm_add_sq_real, norm_add_sq_real,
    homogeneousLowEnergy_free a b k s ha ha1 hk f,
    homogeneousLowEnergy_free a b k s ha ha1 hk g] at h
  nlinarith [h]

theorem homogeneousHighEnergy_free_inner (a b k s : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (f g : HomogeneousY a k) :
    inner ℝ (homogeneousHighEnergy a k ha1 hk (homogeneousFreeOperator a b k s ha ha1 hk f))
      (homogeneousHighEnergy a k ha1 hk (homogeneousFreeOperator a b k s ha ha1 hk g)) =
      Real.exp ((6 - 2 * a - k) * s) * inner ℝ (homogeneousHighEnergy a k ha1 hk f)
        (homogeneousHighEnergy a k ha1 hk g) := by
  have h := homogeneousHighEnergy_free a b k s ha ha1 hk (f + g)
  simp only [map_add] at h
  rw [norm_add_sq_real, norm_add_sq_real,
    homogeneousHighEnergy_free a b k s ha ha1 hk f,
    homogeneousHighEnergy_free a b k s ha ha1 hk g] at h
  nlinarith [h]

theorem homogeneousEnergy_inner (a k : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (f g : HomogeneousY a k) :
    inner ℝ f g = inner ℝ (homogeneousLowEnergy a k ha1 hk f)
      (homogeneousLowEnergy a k ha1 hk g) +
        inner ℝ (homogeneousHighEnergy a k ha1 hk f) (homogeneousHighEnergy a k ha1 hk g) := by
  have h := homogeneousEnergy_norm_sq a k ha1 hk (f + g)
  simp only [map_add] at h
  rw [norm_add_sq_real, norm_add_sq_real, norm_add_sq_real,
    homogeneousEnergy_norm_sq a k ha1 hk f, homogeneousEnergy_norm_sq a k ha1 hk g] at h
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousInteractionPicture
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Differentiation in the free interaction picture

Removing the exact free group from a forced mild trajectory leaves the
ordinary integral of the transported source. Its derivative exists in Y
for continuous forcing, without additional spatial regularity.
-/

open MeasureTheory Set

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator

theorem continuous_homogeneousForcedTrajectory (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (f : HomogeneousY a k) (r : ℝ → HomogeneousY a k) (hr : Continuous r) :
    Continuous (homogeneousForcedTrajectory a b k ha ha1 hk f r) := by
  exact ((continuous_homogeneousFreeOperator_uncurry a b k ha ha1 hk).comp
    (continuous_id.prodMk continuous_const)).add
      (continuous_homogeneousDuhamel a b k ha ha1 hk r hr)

theorem homogeneousDuhamel_pullback (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (r : ℝ → HomogeneousY a k) (hr : Continuous r) (t : ℝ) :
    homogeneousFreeOperator a b k (-t) ha ha1 hk (homogeneousDuhamel a b k ha ha1 hk t r) =
      ∫ τ in (0 : ℝ)..t, homogeneousFreeOperator a b k (-τ) ha ha1 hk (r τ) := by
  have hc : Continuous (fun τ => homogeneousFreeOperator a b k (t - τ) ha ha1 hk (r τ)) :=
    (continuous_homogeneousFreeOperator_uncurry a b k ha ha1 hk).comp
      ((continuous_const.sub continuous_id).prodMk hr)
  unfold homogeneousDuhamel
  rw [← (homogeneousFreeOperator a b k (-t) ha ha1 hk).intervalIntegral_comp_comm
    (hc.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro τ _hτ
  dsimp only
  rw [← homogeneousFreeOperator_add, show -t + (t - τ) = -τ by abel]

theorem homogeneousForcedTrajectory_pullback (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (f : HomogeneousY a k) (r : ℝ → HomogeneousY a k) (hr : Continuous r) (t : ℝ) :
    homogeneousFreeOperator a b k (-t) ha ha1 hk
      (homogeneousForcedTrajectory a b k ha ha1 hk f r t) =
        f + ∫ τ in (0 : ℝ)..t, homogeneousFreeOperator a b k (-τ) ha ha1 hk (r τ) := by
  rw [homogeneousForcedTrajectory, map_add, homogeneousFreeOperator_neg_cancel,
    homogeneousDuhamel_pullback a b k ha ha1 hk r hr]

theorem hasDerivAt_homogeneousForcedTrajectory_pullback (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (f : HomogeneousY a k) (r : ℝ → HomogeneousY a k) (hr : Continuous r) (t : ℝ) :
    HasDerivAt (fun s => homogeneousFreeOperator a b k (-s) ha ha1 hk
      (homogeneousForcedTrajectory a b k ha ha1 hk f r s))
      (homogeneousFreeOperator a b k (-t) ha ha1 hk (r t)) t := by
  have hc : Continuous (fun τ => homogeneousFreeOperator a b k (-τ) ha ha1 hk (r τ)) :=
    (continuous_homogeneousFreeOperator_uncurry a b k ha ha1 hk).comp
      (continuous_neg.prodMk hr)
  have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter (hc.continuousAt (x := t))).const_add f
  convert hd using 1
  all_goals try with_reducible_and_instances rfl
  funext s
  exact homogeneousForcedTrajectory_pullback a b k ha ha1 hk f r hr s

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousMildEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact energy identity for forced mild evolution

The identity is proved in the interaction picture and therefore holds for
arbitrary Y data and continuous Y forcing. No generator-domain assumption
or extra pair of spatial derivatives is needed.
-/

open MeasureTheory

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator

private theorem forced_component_energy_derivative (a b k s c : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (J : HomogeneousY a k →L[ℝ] Lp ℂ 2 (homogeneousSobolevMeasure s))
    (hnorm : ∀ t f, ‖J (homogeneousFreeOperator a b k t ha ha1 hk f)‖ ^ 2 =
      Real.exp (c * t) * ‖J f‖ ^ 2)
    (hinner : ∀ t f g,
      inner ℝ (J (homogeneousFreeOperator a b k t ha ha1 hk f))
        (J (homogeneousFreeOperator a b k t ha ha1 hk g)) =
        Real.exp (c * t) * inner ℝ (J f) (J g))
    (f : HomogeneousY a k) (r : ℝ → HomogeneousY a k) (hr : Continuous r) (t : ℝ) :
    HasDerivAt (fun τ => ‖J (homogeneousForcedTrajectory a b k ha ha1 hk f r τ)‖ ^ 2)
      (c * ‖J (homogeneousForcedTrajectory a b k ha ha1 hk f r t)‖ ^ 2 +
        2 * inner ℝ (J (homogeneousForcedTrajectory a b k ha ha1 hk f r t)) (J (r t))) t := by
  let u := homogeneousForcedTrajectory a b k ha ha1 hk f r
  let v := fun τ => homogeneousFreeOperator a b k (-τ) ha ha1 hk (u τ)
  have hreturn (τ : ℝ) : homogeneousFreeOperator a b k τ ha ha1 hk (v τ) = u τ := by
    change homogeneousFreeOperator a b k τ ha ha1 hk
      (homogeneousFreeOperator a b k (-τ) ha ha1 hk (u τ)) = u τ
    rw [← homogeneousFreeOperator_add]
    simp only [add_neg_cancel, homogeneousFreeOperator_zero]
  have hv : HasDerivAt v (homogeneousFreeOperator a b k (-t) ha ha1 hk (r t)) t :=
    hasDerivAt_homogeneousForcedTrajectory_pullback a b k ha ha1 hk f r hr t
  have hJ := J.hasFDerivAt.comp_hasDerivAt t hv
  have hD : HasDerivAt (fun τ => Real.exp (c * τ) * ‖J (v τ)‖ ^ 2)
      (Real.exp (c * t) * c * ‖J (v t)‖ ^ 2 + Real.exp (c * t) *
        (2 * inner ℝ (J (v t))
          (J (homogeneousFreeOperator a b k (-t) ha ha1 hk (r t))))) t := by
    simpa only [id_eq, mul_one, Function.comp_apply, Pi.mul_apply] using!
      (((hasDerivAt_id t).const_mul c).exp).mul hJ.norm_sq
  have he (τ : ℝ) : ‖J (u τ)‖ ^ 2 = Real.exp (c * τ) * ‖J (v τ)‖ ^ 2 := by
    simpa only [hreturn] using hnorm τ (v τ)
  have hi : inner ℝ (J (u t)) (J (r t)) =
      Real.exp (c * t) * inner ℝ (J (v t))
        (J (homogeneousFreeOperator a b k (-t) ha ha1 hk (r t))) := by
    have hcancel : homogeneousFreeOperator a b k t ha ha1 hk
        (homogeneousFreeOperator a b k (-t) ha ha1 hk (r t)) = r t := by
      rw [← homogeneousFreeOperator_add]
      simp only [add_neg_cancel, homogeneousFreeOperator_zero]
    simpa only [hreturn, hcancel] using
      hinner t (v t) (homogeneousFreeOperator a b k (-t) ha ha1 hk (r t))
  change HasDerivAt (fun τ => ‖J (u τ)‖ ^ 2)
    (c * ‖J (u t)‖ ^ 2 + 2 * inner ℝ (J (u t)) (J (r t))) t
  rw [show (fun τ => ‖J (u τ)‖ ^ 2) =
    (fun τ => Real.exp (c * τ) * ‖J (v τ)‖ ^ 2) from funext he]
  convert! hD using 1
  all_goals try with_reducible_and_instances rfl
  rw [he, hi]
  ring

/-- The two free rates and the exact real forcing pairing, valid for arbitrary
mild data in the faithful homogeneous Hilbert space. -/
theorem hasDerivAt_homogeneousForcedEnergy (a b k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (f : HomogeneousY a k) (r : ℝ → HomogeneousY a k) (hr : Continuous r) (t : ℝ) :
    HasDerivAt (fun τ => ‖homogeneousForcedTrajectory a b k ha ha1 hk f r τ‖ ^ 2)
      (-a * ‖homogeneousLowEnergy a k ha1 hk
          (homogeneousForcedTrajectory a b k ha ha1 hk f r t)‖ ^ 2 +
        (6 - 2 * a - k) * ‖homogeneousHighEnergy a k ha1 hk
          (homogeneousForcedTrajectory a b k ha ha1 hk f r t)‖ ^ 2 +
        2 * inner ℝ (homogeneousForcedTrajectory a b k ha ha1 hk f r t) (r t)) t := by
  have hlow := forced_component_energy_derivative a b k (6 - a) (-a) ha ha1 hk
    (homogeneousLowEnergy a k ha1 hk)
    (fun τ g => homogeneousLowEnergy_free a b k τ ha ha1 hk g)
    (fun τ g h => homogeneousLowEnergy_free_inner a b k τ ha ha1 hk g h) f r hr t
  have hhigh := forced_component_energy_derivative a b k k (6 - 2 * a - k) ha ha1 hk
    (homogeneousHighEnergy a k ha1 hk)
    (fun τ g => homogeneousHighEnergy_free a b k τ ha ha1 hk g)
    (fun τ g h => homogeneousHighEnergy_free_inner a b k τ ha ha1 hk g h) f r hr t
  refine ((hlow.add hhigh).congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    exact homogeneousEnergy_norm_sq a k ha1 hk _
  · rw [homogeneousEnergy_inner a k ha1 hk]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDerivativeEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The completed-space energy of the ordered derivative tensor -/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

theorem homogeneousPhysicalDerivative_energy (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ)) (u : HomogeneousY a N) :
    (∑ j : Fin N → Fin 12, ‖homogeneousPhysicalDerivative a N ha ha1 hk j u‖ ^ 2) =
      ‖homogeneousHighEnergy a N ha1 hk u‖ ^ 2 := by
  have he : (fun v : HomogeneousY a N =>
      ∑ j : Fin N → Fin 12, ‖homogeneousPhysicalDerivative a N ha ha1 hk j v‖ ^ 2) =
      (fun v => ‖homogeneousHighEnergy a N ha1 hk v‖ ^ 2) :=
    (homogeneousSchwartzEmbedding_dense a N ha ha1 hk).equalizer
      (by fun_prop) (by fun_prop) (by
        funext f
        simp only [Function.comp_apply, homogeneousPhysicalDerivative_Schwartz,
          homogeneousOrderedDerivativeL2_norm_sq]
        rw [homogeneousOrderedDerivative_energy]
        exact (homogeneousHighEnergy_Schwartz_norm_sq a N ha ha1 hk
          (radianFourierKernel f)).symm)
  exact congrFun he u

theorem homogeneousPhysicalDerivative_inner (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < (N : ℝ)) (u v : HomogeneousY a N) :
    (∑ j : Fin N → Fin 12, inner ℝ
      (homogeneousPhysicalDerivative a N ha ha1 hk j u)
      (homogeneousPhysicalDerivative a N ha ha1 hk j v)) =
      inner ℝ (homogeneousHighEnergy a N ha1 hk u)
        (homogeneousHighEnergy a N ha1 hk v) := by
  have h := homogeneousPhysicalDerivative_energy a N ha ha1 hk (u + v)
  simp only [map_add, norm_add_sq_real, Finset.sum_add_distrib,
    ← Finset.mul_sum, homogeneousPhysicalDerivative_energy] at h
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPrincipalCommutator
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The compact-error estimate with the actual physical principal potential

The principal action on each ordered derivative is exactly the same
pointwise odd-power derivative as in the Schrödinger linearization.
-/

open MeasureTheory
open scoped ZeroAtInfty

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "H" => Lp ℂ 2 (volume : Measure E)

theorem homogeneousPrincipalPotential_decomposition (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (q : HomogeneousY a k)
    (M : ℝ) (hM : 0 ≤ M)
    (hQB : ∀ x : E, ‖homogeneousPhysicalCLM a k ha ha1 hk q x‖ ^ (2 * (m + 1)) ≤ M)
    (f : H) :
    homogeneousPrincipalPotential (m + 1) (homogeneousPhysicalCLM a k ha ha1 hk q)
        (homogeneousPhysicalCLM a k ha ha1 hk q).continuous M hM hQB f =
      homogeneousPhysicalL2Product a k ha ha1 hk
        (homogeneousLinearizedFirstCoefficient a k ha ha1 hk m q) f +
      homogeneousPhysicalL2Product a k ha ha1 hk
        (homogeneousLinearizedSecondCoefficient a k ha ha1 hk m q) (star f) := by
  let A := homogeneousLinearizedFirstCoefficient a k ha ha1 hk m q
  let B := homogeneousLinearizedSecondCoefficient a k ha ha1 hk m q
  apply Lp.ext
  filter_upwards [homogeneousPrincipalAction_ae (m + 1)
      (homogeneousPhysicalCLM a k ha ha1 hk q)
      (homogeneousPhysicalCLM a k ha ha1 hk q).continuous M hM hQB f,
    homogeneousPhysicalL2ProductValue_ae a k ha ha1 hk A f,
    homogeneousPhysicalL2ProductValue_ae a k ha ha1 hk B (star f),
    Lp.coeFn_star f,
    Lp.coeFn_add (homogeneousPhysicalL2Product a k ha ha1 hk A f)
      (homogeneousPhysicalL2Product a k ha ha1 hk B (star f))] with x hp hA hB hs hadd
  change homogeneousPrincipalAction (m + 1) (homogeneousPhysicalCLM a k ha ha1 hk q)
    (homogeneousPhysicalCLM a k ha ha1 hk q).continuous M hM hQB f x = _
  rw [hp, hadd, Pi.add_apply]
  change _ = homogeneousPhysicalL2ProductValue a k ha ha1 hk A f x +
    homogeneousPhysicalL2ProductValue a k ha ha1 hk B (star f) x
  rw [hA, hB, hs, Pi.star_apply]
  simp only [A, B, homogeneousLinearizedFirstCoefficient, homogeneousLinearizedSecondCoefficient,
    map_smul, ZeroAtInftyContinuousMap.smul_apply, homogeneousYProduct_physical,
    homogeneousOddPower_physical, homogeneousConjugation_physical, smul_eq_mul,
    oddPowerDerivative, oddPowerNonlinearity, add_apply, smul_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.id_apply, starL'_apply, starRingEnd_apply, Nat.add_sub_cancel,
    Nat.cast_add, Nat.cast_one, pow_succ]
  ring

theorem homogeneousLinearized_derivative_commutator (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < ((N + 1 : ℕ) : ℝ))
    (j : Fin (N + 1) → Fin 12) (m : ℕ) (q u : HomogeneousY a ((N + 1 : ℕ) : ℝ))
    (M : ℝ) (hM : 0 ≤ M)
    (hQB : ∀ x : E, ‖homogeneousPhysicalCLM a ((N + 1 : ℕ) : ℝ) ha ha1 hk q x‖ ^
      (2 * (m + 1)) ≤ M) :
    homogeneousPhysicalDerivative a (N + 1) ha ha1 hk j
        (homogeneousLinearizedPotential a ((N + 1 : ℕ) : ℝ) ha ha1 hk (m + 1) q u) -
      homogeneousPrincipalPotential (m + 1)
        (homogeneousPhysicalCLM a ((N + 1 : ℕ) : ℝ) ha ha1 hk q)
        (homogeneousPhysicalCLM a ((N + 1 : ℕ) : ℝ) ha ha1 hk q).continuous M hM hQB
        (homogeneousPhysicalDerivative a (N + 1) ha ha1 hk j u) =
      homogeneousLinearizedTopCommutator a N ha ha1 hk j m q u := by
  rw [homogeneousPrincipalPotential_decomposition,
    homogeneousLinearized_ordered_derivative]
  abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousPotentialEnergy
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_id _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual potential pairing in the homogeneous energy

Only the principal L² norm appears in the high-order coefficient. All
remaining terms are exactly the compact error previously constructed.
-/

open MeasureTheory

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousLinearized_energy_pairing_bound (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < ((N + 1 : ℕ) : ℝ))
    (m : ℕ) (q u : HomogeneousY a ((N + 1 : ℕ) : ℝ))
    (M : ℝ) (hM : 0 ≤ M)
    (hQB : ∀ x : E, ‖homogeneousPhysicalCLM a ((N + 1 : ℕ) : ℝ) ha ha1 hk q x‖ ^
      (2 * (m + 1)) ≤ M) :
    inner ℝ u (homogeneousLinearizedPotential a ((N + 1 : ℕ) : ℝ) ha ha1 hk (m + 1) q u) ≤
      ((2 * ((m + 1 : ℕ) : ℝ) + 1) * M) *
        ‖homogeneousHighEnergy a ((N + 1 : ℕ) : ℝ) ha1 hk u‖ ^ 2 +
      ‖u‖ * (‖homogeneousLowEnergy a ((N + 1 : ℕ) : ℝ) ha1 hk
        (homogeneousLinearizedPotential a ((N + 1 : ℕ) : ℝ) ha ha1 hk (m + 1) q u)‖ +
        Real.sqrt (∑ j : Fin (N + 1) → Fin 12,
          ‖homogeneousLinearizedTopCommutator a N ha ha1 hk j m q u‖ ^ 2)) := by
  let V := homogeneousLinearizedPotential a ((N + 1 : ℕ) : ℝ) ha ha1 hk (m + 1) q
  let D := homogeneousPhysicalDerivative a (N + 1) ha ha1 hk
  let K := fun j => homogeneousLinearizedTopCommutator a N ha ha1 hk j m q u
  let P := homogeneousPrincipalPotential (m + 1)
    (homogeneousPhysicalCLM a ((N + 1 : ℕ) : ℝ) ha ha1 hk q)
    (homogeneousPhysicalCLM a ((N + 1 : ℕ) : ℝ) ha ha1 hk q).continuous M hM hQB
  let B := (2 * ((m + 1 : ℕ) : ℝ) + 1) * M
  have hD (j : Fin (N + 1) → Fin 12) : D j (V u) = P (D j u) + K j := by
    have h := homogeneousLinearized_derivative_commutator a N ha ha1 hk j m q u M hM hQB
    change D j (V u) - P (D j u) = K j at h
    exact sub_eq_iff_eq_add.mp h |>.trans (add_comm _ _)
  have hhigh : inner ℝ (homogeneousHighEnergy a ((N + 1 : ℕ) : ℝ) ha1 hk u)
      (homogeneousHighEnergy a ((N + 1 : ℕ) : ℝ) ha1 hk (V u)) ≤
      B * ‖homogeneousHighEnergy a ((N + 1 : ℕ) : ℝ) ha1 hk u‖ ^ 2 +
        ‖u‖ * Real.sqrt (∑ j : Fin (N + 1) → Fin 12, ‖K j‖ ^ 2) := by
    rw [← homogeneousPhysicalDerivative_inner a (N + 1) ha ha1 hk]
    have hterm (j : Fin (N + 1) → Fin 12) :
        inner ℝ (D j u) (D j (V u)) ≤ B * ‖D j u‖ ^ 2 + ‖D j u‖ * ‖K j‖ := by
      rw [hD, inner_add_right]
      exact add_le_add (homogeneousPrincipalPotential_energy_le (m + 1)
        (homogeneousPhysicalCLM a ((N + 1 : ℕ) : ℝ) ha ha1 hk q)
        (homogeneousPhysicalCLM a ((N + 1 : ℕ) : ℝ) ha ha1 hk q).continuous M hM hQB (D j u))
        (real_inner_le_norm _ _)
    calc
      _ ≤ ∑ j : Fin (N + 1) → Fin 12, (B * ‖D j u‖ ^ 2 + ‖D j u‖ * ‖K j‖) :=
        Finset.sum_le_sum (fun j _ => hterm j)
      _ = B * ‖homogeneousHighEnergy a ((N + 1 : ℕ) : ℝ) ha1 hk u‖ ^ 2 +
          ∑ j : Fin (N + 1) → Fin 12, ‖D j u‖ * ‖K j‖ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 2
        exact homogeneousPhysicalDerivative_energy a (N + 1) ha ha1 hk u
      _ ≤ B * ‖homogeneousHighEnergy a ((N + 1 : ℕ) : ℝ) ha1 hk u‖ ^ 2 +
          Real.sqrt (∑ j : Fin (N + 1) → Fin 12, ‖D j u‖ ^ 2) *
            Real.sqrt (∑ j : Fin (N + 1) → Fin 12, ‖K j‖ ^ 2) :=
        add_le_add le_rfl (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
          (fun j => ‖D j u‖) (fun j => ‖K j‖))
      _ ≤ _ := by
        rw [homogeneousPhysicalDerivative_energy a (N + 1) ha ha1 hk,
          Real.sqrt_sq (norm_nonneg _)]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (homogeneousHighEnergy_norm_le a ((N + 1 : ℕ) : ℝ) ha1 hk u)
          (Real.sqrt_nonneg _))
  rw [homogeneousEnergy_inner a ((N + 1 : ℕ) : ℝ) ha1 hk]
  have hlow : inner ℝ (homogeneousLowEnergy a ((N + 1 : ℕ) : ℝ) ha1 hk u)
      (homogeneousLowEnergy a ((N + 1 : ℕ) : ℝ) ha1 hk (V u)) ≤
      ‖u‖ * ‖homogeneousLowEnergy a ((N + 1 : ℕ) : ℝ) ha1 hk (V u)‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (homogeneousLowEnergy_norm_le a ((N + 1 : ℕ) : ℝ) ha1 hk u) (norm_nonneg _))
  change _ ≤ B * _ + ‖u‖ * (_ + Real.sqrt (∑ j, ‖K j‖ ^ 2))
  nlinarith

theorem homogeneousLinearized_energy_observation (a : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < ((N + 1 : ℕ) : ℝ))
    (m : ℕ) (q : HomogeneousY a ((N + 1 : ℕ) : ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (hQB : ∀ x : E, ‖homogeneousPhysicalCLM a ((N + 1 : ℕ) : ℝ) ha ha1 hk q x‖ ^
      (2 * (m + 1)) ≤ M)
    (hgap : 0 < ((N + 1 : ℕ) : ℝ) + 2 * a - 6 -
      2 * ((2 * ((m + 1 : ℕ) : ℝ) + 1) * M)) :
    ∃ c : ℝ, 0 < c ∧ ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : HomogeneousY a ((N + 1 : ℕ) : ℝ),
        -a * ‖homogeneousLowEnergy a ((N + 1 : ℕ) : ℝ) ha1 hk u‖ ^ 2 +
          (6 - 2 * a - ((N + 1 : ℕ) : ℝ)) *
            ‖homogeneousHighEnergy a ((N + 1 : ℕ) : ℝ) ha1 hk u‖ ^ 2 +
          2 * inner ℝ u
            (homogeneousLinearizedPotential a ((N + 1 : ℕ) : ℝ) ha ha1 hk (m + 1) q u) ≤
          -c * ‖u‖ ^ 2 + C *
            ‖homogeneousLocalL2Observation a ((N + 1 : ℕ) : ℝ) R ha ha1 hk u‖ ^ 2 := by
  let B := (2 * ((m + 1 : ℕ) : ℝ) + 1) * M
  let g := ((N + 1 : ℕ) : ℝ) + 2 * a - 6 - 2 * B
  let γ := min a g
  have hγ : 0 < γ := lt_min ha hgap
  let ε := γ / 8
  have hε : 0 < ε := div_pos hγ (by norm_num)
  obtain ⟨R, hR, C, hC, herror⟩ := homogeneousLinearized_compact_errors a ε N ha ha1 hk m q hε
  refine ⟨γ / 2, half_pos hγ, R, hR, 4 * C ^ 2 / γ, by positivity, fun u => ?_⟩
  let x := ‖u‖
  let y := ‖homogeneousLocalL2Observation a ((N + 1 : ℕ) : ℝ) R ha ha1 hk u‖
  let L := ‖homogeneousLowEnergy a ((N + 1 : ℕ) : ℝ) ha1 hk u‖
  let H := ‖homogeneousHighEnergy a ((N + 1 : ℕ) : ℝ) ha1 hk u‖
  have hnorm : x ^ 2 = L ^ 2 + H ^ 2 := homogeneousEnergy_norm_sq a ((N + 1 : ℕ) : ℝ) ha1 hk u
  have hbase : -a * L ^ 2 - g * H ^ 2 ≤ -γ * x ^ 2 := by
    have h₁ := mul_nonneg (sub_nonneg.mpr (min_le_left a g)) (sq_nonneg L)
    have h₂ := mul_nonneg (sub_nonneg.mpr (min_le_right a g)) (sq_nonneg H)
    change 0 ≤ (a - γ) * L ^ 2 at h₁
    change 0 ≤ (g - γ) * H ^ 2 at h₂
    nlinarith
  have hpair : inner ℝ u
      (homogeneousLinearizedPotential a ((N + 1 : ℕ) : ℝ) ha ha1 hk (m + 1) q u) ≤
      B * H ^ 2 + x * (ε * x + C * y) := by
    exact (homogeneousLinearized_energy_pairing_bound a N ha ha1 hk m q u M hM hQB).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (herror u) (norm_nonneg u)))
  have hcross : 2 * C * x * y ≤ γ / 4 * x ^ 2 + (4 * C ^ 2 / γ) * y ^ 2 := by
    apply (mul_le_mul_iff_right₀ hγ).mp
    have hdiv : (4 * C ^ 2 / γ) * y ^ 2 * γ = 4 * C ^ 2 * y ^ 2 := by
      rw [mul_right_comm, div_mul_cancel₀ _ hγ.ne']
    nlinarith [sq_nonneg (γ * x - 4 * C * y)]
  change -a * L ^ 2 + (6 - 2 * a - ((N + 1 : ℕ) : ℝ)) * H ^ 2 +
    2 * inner ℝ u (homogeneousLinearizedPotential a ((N + 1 : ℕ) : ℝ) ha ha1 hk (m + 1) q u) ≤
      -(γ / 2) * x ^ 2 + (4 * C ^ 2 / γ) * y ^ 2
  dsimp only [g] at hbase
  dsimp only [ε] at hpair
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousEnergyObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_id _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Integrated local observation for the actual whole-space linear evolution

The constants depend on the fixed profile and k, and are independent of
both initial data and slab length. The proof uses the previously established
mild energy derivative, with no generator-domain hypothesis.
-/

open MeasureTheory Set

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

attribute [local irreducible] homogeneousFreeOperator

theorem homogeneousLinearized_integrated_observation (a b : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < ((N + 1 : ℕ) : ℝ))
    (m : ℕ) (q : HomogeneousY a ((N + 1 : ℕ) : ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (hQB : ∀ x : E, ‖homogeneousPhysicalCLM a ((N + 1 : ℕ) : ℝ) ha ha1 hk q x‖ ^
      (2 * (m + 1)) ≤ M)
    (hgap : 0 < ((N + 1 : ℕ) : ℝ) + 2 * a - 6 -
      2 * ((2 * ((m + 1 : ℕ) : ℝ) + 1) * M)) :
    ∃ c : ℝ, 0 < c ∧ ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : ℝ) (hT : 0 ≤ T) (f : HomogeneousY a ((N + 1 : ℕ) : ℝ)) (t : Icc (0 : ℝ) T),
        let S := homogeneousLinearizedTrajectory a b ((N + 1 : ℕ) : ℝ) T ha ha1 hk hT (m + 1) q f
        ‖S t‖ ^ 2 ≤ Real.exp (-c * (t : ℝ)) * ‖f‖ ^ 2 +
          C * ∫ τ in (0 : ℝ)..(t : ℝ), Real.exp (-c * ((t : ℝ) - τ)) *
            ‖homogeneousLocalL2Observation a ((N + 1 : ℕ) : ℝ) R ha ha1 hk
              (S (projIcc 0 T hT τ))‖ ^ 2 := by
  obtain ⟨c, hc, R, hR, C, hC, henergy⟩ :=
    homogeneousLinearized_energy_observation a N ha ha1 hk m q M hM hQB hgap
  refine ⟨c, hc, R, hR, C, hC, fun T hT f t => ?_⟩
  dsimp only
  let V := homogeneousLinearizedPotential a ((N + 1 : ℕ) : ℝ) ha ha1 hk (m + 1) q
  let S := homogeneousLinearizedTrajectory a b ((N + 1 : ℕ) : ℝ) T ha ha1 hk hT (m + 1) q f
  let r := homogeneousPotentialHistory T hT V S
  let u := homogeneousForcedTrajectory a b ((N + 1 : ℕ) : ℝ) ha ha1 hk f r
  let J := homogeneousLocalL2Observation a ((N + 1 : ℕ) : ℝ) R ha ha1 hk
  have hr : Continuous r := continuous_homogeneousPotentialHistory T hT V S
  have hu : Continuous u := continuous_homogeneousForcedTrajectory a b _ ha ha1 hk f r hr
  have heq (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) T) : u τ = S (projIcc 0 T hT τ) := by
    change homogeneousFreeOperator a b ((N + 1 : ℕ) : ℝ) τ ha ha1 hk f +
      homogeneousDuhamel a b ((N + 1 : ℕ) : ℝ) ha ha1 hk τ r = S (projIcc 0 T hT τ)
    have hp : projIcc 0 T hT τ = ⟨τ, hτ⟩ := by
      apply Subtype.ext
      exact congrArg Subtype.val (projIcc_of_mem hT hτ)
    rw [hp]
    exact (homogeneousLinearizedTrajectory_eq a b _ T ha ha1 hk hT (m + 1) q f ⟨τ,hτ⟩).symm
  have ht : u (t : ℝ) = S t := by
    rw [heq t t.2]
    congr 1
    apply Subtype.ext
    exact congrArg Subtype.val (projIcc_of_mem hT t.2)
  let D := fun τ : ℝ => -a * ‖homogeneousLowEnergy a ((N + 1 : ℕ) : ℝ) ha1 hk (u τ)‖ ^ 2 +
    (6 - 2 * a - ((N + 1 : ℕ) : ℝ)) *
      ‖homogeneousHighEnergy a ((N + 1 : ℕ) : ℝ) ha1 hk (u τ)‖ ^ 2 +
    2 * inner ℝ (u τ) (r τ)
  have hD (τ : ℝ) : HasDerivAt (fun s => ‖u s‖ ^ 2) (D τ) τ :=
    hasDerivAt_homogeneousForcedEnergy a b _ ha ha1 hk f r hr τ
  have hDc : Continuous D := by
    dsimp only [D]
    exact ((continuous_const.mul (((homogeneousLowEnergy a _ ha1 hk).continuous.comp hu).norm.pow 2)).add
      (continuous_const.mul (((homogeneousHighEnergy a _ ha1 hk).continuous.comp hu).norm.pow 2))).add
        (continuous_const.mul (hu.inner hr))
  have hDbound (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) T) :
      D τ ≤ -c * ‖u τ‖ ^ 2 + C * ‖J (u τ)‖ ^ 2 := by
    have hrt : r τ = V (u τ) := by
      change V (S (projIcc 0 T hT τ)) = V (u τ)
      rw [heq τ hτ]
    dsimp only [D]
    rw [hrt]
    exact henergy (u τ)
  let F := fun τ : ℝ => Real.exp (c * τ) * ‖u τ‖ ^ 2
  let dF := fun τ : ℝ => Real.exp (c * τ) * (c * ‖u τ‖ ^ 2 + D τ)
  have hF (τ : ℝ) : HasDerivAt F (dF τ) τ := by
    have h := (((hasDerivAt_id τ).const_mul c).exp).mul (hD τ)
    refine h.congr_deriv (Eq.symm ?_)
    · dsimp only [dF, id_eq]
      ring
  have hdFc : Continuous dF := by
    dsimp only [dF]
    fun_prop
  have hmono : (∫ τ in (0 : ℝ)..(t : ℝ), dF τ) ≤
      ∫ τ in (0 : ℝ)..(t : ℝ), C * Real.exp (c * τ) * ‖J (u τ)‖ ^ 2 := by
    have hg : Continuous (fun τ : ℝ => C * Real.exp (c * τ) * ‖J (u τ)‖ ^ 2) := by
      fun_prop
    apply intervalIntegral.integral_mono_on t.2.1 (hdFc.intervalIntegrable 0 t)
      (hg.intervalIntegrable 0 t)
    intro τ hτ
    have hτT : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1, hτ.2.trans t.2.2⟩
    have h := mul_le_mul_of_nonneg_left (hDbound τ hτT) (Real.exp_nonneg (c * τ))
    dsimp only [dF]
    nlinarith
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ => hF τ) (hdFc.intervalIntegrable 0 t)
  have hweighted : F (t : ℝ) ≤ F 0 +
      ∫ τ in (0 : ℝ)..(t : ℝ), C * Real.exp (c * τ) * ‖J (u τ)‖ ^ 2 := by
    linarith
  have hF0 : F 0 = ‖f‖ ^ 2 := by
    simp only [F, u, homogeneousForcedTrajectory_zero, mul_zero, Real.exp_zero, one_mul]
  calc
    ‖S t‖ ^ 2 = Real.exp (-c * (t : ℝ)) * F (t : ℝ) := by
      dsimp only [F]
      rw [ht, ← mul_assoc, ← Real.exp_add]
      simp
    _ ≤ Real.exp (-c * (t : ℝ)) * (F 0 +
        ∫ τ in (0 : ℝ)..(t : ℝ), C * Real.exp (c * τ) * ‖J (u τ)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hweighted (Real.exp_nonneg _)
    _ = _ := by
      rw [hF0, mul_add, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      congr 1
      apply intervalIntegral.integral_congr
      intro τ hτ
      have hτT : τ ∈ Icc (0 : ℝ) T := by
        rw [uIcc_of_le t.2.1] at hτ
        exact ⟨hτ.1,hτ.2.trans t.2.2⟩
      dsimp only [J]
      rw [heq τ hτT]
      have hexp : Real.exp (-c * (t : ℝ)) * Real.exp (c * τ) =
          Real.exp (-c * ((t : ℝ) - τ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        _ = C * (Real.exp (-c * (t : ℝ)) * Real.exp (c * τ)) *
            ‖homogeneousLocalL2Observation a ((N + 1 : ℕ) : ℝ) R ha ha1 hk
              (S (projIcc 0 T hT τ))‖ ^ 2 := by ring
        _ = _ := by
          rw [hexp]
          dsimp only [S]
          ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousTimeObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_id _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Integrated compact observation for the actual linearized evolution

Bounded weakly null data have vanishing local observation integrated over
any fixed time interval. This is the compact term used in the time-one
energy argument; no spectral-decay assumption occurs here.
-/

open Set Filter Topology MeasureTheory

namespace DefocusingNLS

theorem tendsto_homogeneousLinearized_timeObservation (a b k T R M c : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hT : 0 ≤ T)
    (m : ℕ) (q : HomogeneousY a k)
    (u : ℕ → HomogeneousY a k) (hu : ∀ n, ‖u n‖ ≤ M)
    (hweak : ∀ ℓ : HomogeneousY a k →L[ℝ] ℂ,
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..T, Real.exp (-c * (T - s)) *
      ‖homogeneousLocalL2Observation a k R ha ha1 hk
        (homogeneousLinearizedPropagator a b k T ha ha1 hk hT m q (u n)
          (projIcc 0 T hT s))‖ ^ 2) atTop (𝓝 0) := by
  let U := homogeneousLinearizedPropagator a b k T ha ha1 hk hT m q
  let J := homogeneousLocalL2Observation a k R ha ha1 hk
  let C := ‖J‖ * ‖U‖ * M
  let F := fun n s => Real.exp (-c * (T - s)) * ‖J (U (u n) (projIcc 0 T hT s))‖ ^ 2
  have hcont (n : ℕ) : Continuous (F n) := by
    exact (Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).mul
      ((J.continuous.comp ((U (u n)).continuous.comp continuous_projIcc)).norm.pow 2)
  have hbound (n : ℕ) (s : ℝ) : ‖F n s‖ ≤ Real.exp (-c * (T - s)) * C ^ 2 := by
    have hv : ‖J (U (u n) (projIcc 0 T hT s))‖ ≤ C := calc
      _ ≤ ‖J‖ * ‖U (u n) (projIcc 0 T hT s)‖ := J.le_opNorm _
      _ ≤ ‖J‖ * ‖U (u n)‖ := mul_le_mul_of_nonneg_left
        (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg J)
      _ ≤ ‖J‖ * (‖U‖ * ‖u n‖) := mul_le_mul_of_nonneg_left (U.le_opNorm _) (norm_nonneg J)
      _ ≤ ‖J‖ * (‖U‖ * M) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hu n) (norm_nonneg U)) (norm_nonneg J)
      _ = C := by dsimp only [C] <;> ring
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (Real.exp_pos _).le
  have hpoint (s : ℝ) : Tendsto (fun n => F n s) atTop (𝓝 0) := by
    have h := tendsto_homogeneousLinearized_localL2_of_weakNull a b k T R M ha ha1 hk hT
      m q (projIcc 0 T hT s) u hu hweak
    simpa only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using
      (h.norm.pow 2).const_mul (Real.exp (-c * (T - s)))
  have hdom : IntegrableOn (fun s => Real.exp (-c * (T - s)) * C ^ 2) (Ioc (0 : ℝ) T) :=
    (((Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).mul continuous_const).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hlim := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Ioc (0 : ℝ) T)) (fun s => Real.exp (-c * (T - s)) * C ^ 2)
    (fun n => (hcont n).aestronglyMeasurable)
    hdom (fun n => ae_of_all _ (hbound n)) (ae_of_all _ hpoint)
  simpa only [intervalIntegral.integral_of_le hT, integral_zero] using hlim

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousEssentialContraction
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual time-step contraction on weakly null data

The integrated local term tends to zero by the already proved compact
physical observation. This is the whole-space time-step estimate used
before the finite-rank spectral decomposition.
-/

open MeasureTheory Set Filter Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousLinearized_weakNull_contraction (a b : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < ((N + 1 : ℕ) : ℝ))
    (m : ℕ) (q : HomogeneousY a ((N + 1 : ℕ) : ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (hQB : ∀ x : E, ‖homogeneousPhysicalCLM a ((N + 1 : ℕ) : ℝ) ha ha1 hk q x‖ ^
      (2 * (m + 1)) ≤ M)
    (hgap : 0 < ((N + 1 : ℕ) : ℝ) + 2 * a - 6 -
      2 * ((2 * ((m + 1 : ℕ) : ℝ) + 1) * M)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : ℝ) (hT : 0 ≤ T) (A : ℝ)
      (u : ℕ → HomogeneousY a ((N + 1 : ℕ) : ℝ)), (∀ n, ‖u n‖ ≤ A) →
      (∀ ℓ : HomogeneousY a ((N + 1 : ℕ) : ℝ) →L[ℝ] ℂ,
        Tendsto (fun n => ℓ (u n)) atTop (𝓝 0)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ‖homogeneousLinearizedPropagator a b ((N + 1 : ℕ) : ℝ) T ha ha1 hk hT
          (m + 1) q (u n) ⟨T, hT, le_rfl⟩‖ ^ 2 < Real.exp (-c * T) * A ^ 2 + ε := by
  obtain ⟨c, hc, R, _hR, C, _hC, hobs⟩ :=
    homogeneousLinearized_integrated_observation a b N ha ha1 hk m q M hM hQB hgap
  refine ⟨c, hc, fun T hT A u hu hw ε hε => ?_⟩
  have htime := tendsto_homogeneousLinearized_timeObservation a b ((N + 1 : ℕ) : ℝ)
    T R A c ha ha1 hk hT (m + 1) q u hu hw
  have hsmall := (htime.const_mul C).eventually
    (gt_mem_nhds (show C * 0 < ε by simpa only [mul_zero] using hε))
  filter_upwards [hsmall] with n hn
  have he := hobs T hT (u n) ⟨T,hT,le_rfl⟩
  dsimp only at he
  have hA : ‖u n‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hu n) 2
  have hb := mul_le_mul_of_nonneg_left hA (Real.exp_nonneg (-c * T))
  change _ < Real.exp (-c * T) * A ^ 2 + ε
  simpa only [homogeneousLinearizedPropagator_apply] using he.trans_lt (add_lt_add_of_le_of_lt hb hn)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFiniteCodimension
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_id _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A finite-dimensional exception to the actual weak-null contraction

The argument uses a countable dense family only to choose finitely many
orthogonality constraints. The weak-null bound is supplied by the proved
whole-space energy observation inequality.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace DefocusingNLS

theorem homogeneousOperator_finite_annihilator (a k r δ : ℝ)
    (ha1 : a < 1) (hk : 8 < k) (hδ : 0 < δ)
    (T : HomogeneousY a k →L[ℝ] HomogeneousY a k)
    (hweak : ∀ u : ℕ → HomogeneousY a k, (∀ j, ‖u j‖ ≤ 1) →
      (∀ ℓ : HomogeneousY a k →L[ℝ] ℂ,
        Tendsto (fun j => ℓ (u j)) atTop (𝓝 0)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ‖T (u j)‖ ^ 2 < r + ε) :
    ∃ (d : ℕ → HomogeneousY a k) (N : ℕ),
      ∀ u : HomogeneousY a k, (∀ i ≤ N, inner ℂ (d i) u = 0) →
        ‖T u‖ ^ 2 ≤ (r + δ) * ‖u‖ ^ 2 := by
  let := homogeneousFourierMeasure_locallyFinite a k ha1 hk
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : MeasureTheory.IsSeparable (homogeneousFourierMeasure a k) := inferInstance
  let : SecondCountableTopology (HomogeneousY a k) := inferInstance
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (HomogeneousY a k)
  refine ⟨d, ?_⟩
  by_contra! h
  choose u horth hlarge using h
  have hup (j : ℕ) : 0 < ‖u j‖ := by
    by_contra hz
    have hu0 : u j = 0 := norm_eq_zero.mp (le_antisymm (le_of_not_gt hz) (norm_nonneg _))
    simpa only [hu0, map_zero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero,
      lt_self_iff_false] using hlarge j
  let w : ℕ → HomogeneousY a k := fun j => (‖u j‖)⁻¹ • u j
  have hwn (j : ℕ) : ‖w j‖ = 1 := by
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hup j)),
      inv_mul_cancel₀ (hup j).ne']
  have hTw (j : ℕ) : ‖T (w j)‖ = ‖T (u j)‖ / ‖u j‖ := by
    dsimp only [w]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hup j))]
    exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  have hwlarge (j : ℕ) : r + δ < ‖T (w j)‖ ^ 2 := by
    rw [hTw j, div_pow]
    exact (lt_div_iff₀ (sq_pos_of_pos (hup j))).mpr (hlarge j)
  have hworth (i j : ℕ) (hij : i ≤ j) : inner ℂ (d i) (w j) = 0 := by
    dsimp only [w]
    rw [inner_smul_right_eq_smul, horth j i hij, smul_zero]
  obtain ⟨v, _hv, φ, hφ, hw⟩ := homogeneousY_weak_subsequence a k 1 ha1 hk w
    (fun j => (hwn j).le)
  have hv0 : v = 0 := by
    have hi (i : ℕ) : inner ℂ (d i) v = 0 := by
      let ℓ : HomogeneousY a k →L[ℝ] ℂ := (innerSL ℂ (d i)).restrictScalars ℝ
      have hlim := hw ℓ
      change Tendsto (fun j => inner ℂ (d i) (w (φ j))) atTop (𝓝 (inner ℂ (d i) v)) at hlim
      have hzero : Tendsto (fun j => inner ℂ (d i) (w (φ j))) atTop (𝓝 0) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop i)] with j hj
        exact (hworth i (φ j) hj).symm
      exact tendsto_nhds_unique hlim hzero
    have he : (fun x : HomogeneousY a k => inner ℂ x v) = fun _ => (0 : ℂ) :=
      hd.equalizer (by fun_prop) continuous_const (funext hi)
    exact (inner_self_eq_zero (𝕜 := ℂ)).mp (congrFun he v)
  have hupper := hweak (fun j => w (φ j)) (fun j => (hwn (φ j)).le)
    (fun ℓ => by simpa only [hv0, map_zero] using hw ℓ) δ hδ
  obtain ⟨j, hj⟩ := hupper.exists
  exact (not_lt_of_ge (hwlarge (φ j)).le) hj

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFiniteRankStep
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite-rank decomposition of a contracting time step

Orthogonal projection onto finitely many vectors turns the proved weak-null
bound into an operator-norm contraction with a finite-rank remainder.
-/

open MeasureTheory Filter Topology

namespace DefocusingNLS

theorem homogeneousOperator_finiteRank_bound (a k r R : ℝ)
    (ha1 : a < 1) (hk : 8 < k) (hr : 0 ≤ r) (hR : 0 < R) (hrR : r < R ^ 2)
    (T : HomogeneousY a k →L[ℝ] HomogeneousY a k)
    (hweak : ∀ u : ℕ → HomogeneousY a k, (∀ j, ‖u j‖ ≤ 1) →
      (∀ ℓ : HomogeneousY a k →L[ℝ] ℂ,
        Tendsto (fun j => ℓ (u j)) atTop (𝓝 0)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ‖T (u j)‖ ^ 2 < r + ε) :
    ∃ B K : HomogeneousY a k →L[ℝ] HomogeneousY a k,
      T = B + K ∧ ‖B‖ < R ∧ FiniteDimensional ℝ (LinearMap.range K.toLinearMap) := by
  let δ := (R ^ 2 - r) / 2
  have hδ : 0 < δ := by dsimp only [δ] <;> linarith
  obtain ⟨d, N, hsmall⟩ := homogeneousOperator_finite_annihilator a k r δ ha1 hk hδ T hweak
  let V : Submodule ℂ (HomogeneousY a k) :=
    Submodule.span ℂ (Set.range (fun i : Fin (N + 1) => d i.val))
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  let P : HomogeneousY a k →L[ℝ] HomogeneousY a k := V.starProjection.restrictScalars ℝ
  let Q : HomogeneousY a k →L[ℝ] HomogeneousY a k := Vᗮ.starProjection.restrictScalars ℝ
  let B := T.comp Q
  let K := T.comp P
  have hmember (i : ℕ) (hi : i ≤ N) : d i ∈ V :=
    Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩
  have hQ (u : HomogeneousY a k) : ‖T (Q u)‖ ^ 2 ≤ (r + δ) * ‖u‖ ^ 2 := by
    have h := hsmall (Q u) (fun i hi =>
      Submodule.inner_right_of_mem_orthogonal (K := V) (hmember i hi) (Vᗮ.starProjection_apply_mem u))
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (Vᗮ.norm_starProjection_apply_le u) 2)
      (by dsimp only [δ] <;> linarith))
  have hB : ‖B‖ ≤ Real.sqrt (r + δ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro u
    have h := hQ u
    have hs : (Real.sqrt (r + δ)) ^ 2 = r + δ := Real.sq_sqrt (by dsimp only [δ] <;> linarith)
    have hp : 0 ≤ Real.sqrt (r + δ) * ‖u‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    change ‖T (Q u)‖ ≤ _
    apply (sq_le_sq₀ (norm_nonneg _) hp).mp
    calc
      _ ≤ (r + δ) * ‖u‖ ^ 2 := h
      _ = (Real.sqrt (r + δ) * ‖u‖) ^ 2 := by rw [mul_pow, hs]
  have hs1 : Real.sqrt (r + δ) < R := by
    apply (Real.sqrt_lt' hR).mpr
    dsimp only [δ]
    nlinarith
  refine ⟨B, K, ?_, hB.trans_lt hs1, ?_⟩
  · apply ContinuousLinearMap.ext
    intro u
    change T u = T (Q u) + T (P u)
    rw [← map_add]
    congr 1
    exact ((add_comm _ _).trans (Submodule.starProjection_add_starProjection_orthogonal (K := V) u)).symm
  · let A : V →L[ℝ] HomogeneousY a k := T.comp (V.subtypeL.restrictScalars ℝ)
    let F : HomogeneousY a k →L[ℝ] V := V.orthogonalProjectionOnto.restrictScalars ℝ
    have he : K.toLinearMap = A.toLinearMap.comp F.toLinearMap := rfl
    have hle : LinearMap.range K.toLinearMap ≤ LinearMap.range A.toLinearMap := by
      rw [he]
      exact LinearMap.range_comp_le_range _ _
    exact FiniteDimensional.of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousComplexFiniteRank
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Complexification preserves the finite-rank remainder

The range embeds into two copies of the original real finite-dimensional
range by the explicit real and imaginary coordinate maps.
-/

namespace DefocusingNLS

theorem homogeneousComplexification_finiteRank (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (K : HomogeneousY a k →L[ℝ] HomogeneousY a k)
    (hK : FiniteDimensional ℝ (LinearMap.range K.toLinearMap)) :
    FiniteDimensional ℂ
      (LinearMap.range (homogeneousComplexification a k ha ha1 hk K).toLinearMap) := by
  let V := LinearMap.range K.toLinearMap
  let R := LinearMap.range (homogeneousComplexification a k ha ha1 hk K).toLinearMap
  let X := homogeneousComplexReal a k ha ha1 hk
  let Y := homogeneousComplexImag a k ha ha1 hk
  let : FiniteDimensional ℝ V := hK
  have hX (v : R) : X v.val ∈ V := by
    obtain ⟨z, hz⟩ := v.prop
    rw [← hz]
    change homogeneousComplexReal a k ha ha1 hk
      (homogeneousComplexification a k ha ha1 hk K z) ∈ V
    rw [homogeneousComplexification_real]
    exact ⟨X z, rfl⟩
  have hY (v : R) : Y v.val ∈ V := by
    obtain ⟨z, hz⟩ := v.prop
    rw [← hz]
    change homogeneousComplexImag a k ha ha1 hk
      (homogeneousComplexification a k ha ha1 hk K z) ∈ V
    rw [homogeneousComplexification_imag]
    exact ⟨Y z, rfl⟩
  let F : R →ₗ[ℝ] V × V :=
    { toFun := fun v => (⟨X v.val, hX v⟩, ⟨Y v.val, hY v⟩)
      map_add' := by
        intro u v
        apply Prod.ext <;> apply Subtype.ext <;> exact map_add _ _ _
      map_smul' := by
        intro c v
        apply Prod.ext <;> apply Subtype.ext <;> exact map_smul _ _ _ }
  have hF : Function.Injective F := by
    intro u v huv
    have hx : X u.val = X v.val :=
      congrArg (fun z : V × V => (z.1 : HomogeneousY a k)) huv
    have hy : Y u.val = Y v.val :=
      congrArg (fun z : V × V => (z.2 : HomogeneousY a k)) huv
    apply Subtype.ext
    apply Prod.ext
    · rw [← homogeneousComplexCoordinates_first a k ha ha1 hk u.val,
        ← homogeneousComplexCoordinates_first a k ha ha1 hk v.val]
      exact congrArg₂ (fun x y => x + Complex.I • y) hx hy
    · rw [← homogeneousComplexCoordinates_second a k ha ha1 hk u.val,
        ← homogeneousComplexCoordinates_second a k ha ha1 hk v.val]
      exact congrArg₂ (fun x y => homogeneousConjugation a k ha ha1 hk x +
        Complex.I • homogeneousConjugation a k ha ha1 hk y) hx hy
  let : FiniteDimensional ℝ R := FiniteDimensional.of_injective F hF
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ R

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousComplexDecomposition
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Complex finite-rank decomposition from the actual weak-null estimate

Choosing a sufficiently small real remainder absorbs the norm factor in
complexification. The only input is the quantitative weak-null estimate
already proved for the actual linearized propagator.
-/

open Filter Topology

namespace DefocusingNLS

theorem homogeneousOperator_complexFiniteRank_contraction (a k r : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (hr : 0 ≤ r) (hr1 : r < 1 / 4)
    (T : HomogeneousY a k →L[ℝ] HomogeneousY a k)
    (hweak : ∀ u : ℕ → HomogeneousY a k, (∀ j, ‖u j‖ ≤ 1) →
      (∀ ℓ : HomogeneousY a k →L[ℝ] ℂ,
        Tendsto (fun j => ℓ (u j)) atTop (𝓝 0)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ‖T (u j)‖ ^ 2 < r + ε) :
    ∃ B K : (HomogeneousY a k × HomogeneousY a k) →L[ℂ]
        (HomogeneousY a k × HomogeneousY a k),
      homogeneousComplexification a k ha ha1 hk T = B + K ∧
      ‖B‖ < 1 ∧ FiniteDimensional ℂ (LinearMap.range K.toLinearMap) := by
  obtain ⟨B, K, hT, hB, hK⟩ := homogeneousOperator_finiteRank_bound a k r (1 / 2)
    ha1 hk hr (by norm_num) (by norm_num at *; exact hr1) T hweak
  refine ⟨homogeneousComplexification a k ha ha1 hk B,
    homogeneousComplexification a k ha ha1 hk K, ?_, ?_, ?_⟩
  · rw [hT, homogeneousComplexification_add]
  · have h := homogeneousComplexification_norm_le a k ha ha1 hk B
    linarith
  · exact homogeneousComplexification_finiteRank a k ha ha1 hk K hK

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLinearizedRestart
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Restart for the actual whole-space profile linearization

Splitting the Duhamel integral proves the autonomous restart identity on
finite slabs. The same physical potential is used on both sides.
-/

open Set

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator

theorem homogeneousDuhamel_congr_on (a b k t : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (ht : 0 ≤ t)
    (r q : ℝ → HomogeneousY a k) (hrq : EqOn r q (Icc 0 t)) :
    homogeneousDuhamel a b k ha ha1 hk t r =
      homogeneousDuhamel a b k ha ha1 hk t q := by
  unfold homogeneousDuhamel
  apply intervalIntegral.integral_congr
  intro s hs
  change homogeneousFreeOperator a b k (t - s) ha ha1 hk (r s) =
    homogeneousFreeOperator a b k (t - s) ha ha1 hk (q s)
  rw [hrq (by simpa only [uIcc_of_le ht] using hs)]

theorem homogeneousLinearizedTrajectory_restrict
    (a b k S T : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (hS : 0 ≤ S) (hST : S ≤ T) (m : ℕ) (q u₀ : HomogeneousY a k)
    (t : Icc (0 : ℝ) S) :
    homogeneousLinearizedTrajectory a b k T ha ha1 hk (hS.trans hST) m q u₀
        ⟨t, t.2.1, t.2.2.trans hST⟩ =
      homogeneousLinearizedTrajectory a b k S ha ha1 hk hS m q u₀ t := by
  let B := homogeneousLinearizedPotential a k ha ha1 hk m q
  let u := homogeneousLinearizedTrajectory a b k T ha ha1 hk (hS.trans hST) m q u₀
  let v : C(Icc (0 : ℝ) S, HomogeneousY a k) :=
    { toFun := fun s => u ⟨s, s.2.1, s.2.2.trans hST⟩
      continuous_toFun := u.continuous.comp (continuous_subtype_val.subtype_mk _) }
  have hv : ∀ s : Icc (0 : ℝ) S,
      v s = homogeneousFreeOperator a b k s ha ha1 hk u₀ +
        homogeneousDuhamel a b k ha ha1 hk s (homogeneousPotentialHistory S hS B v) := by
    intro s
    have heq : homogeneousDuhamel a b k ha ha1 hk s
        (homogeneousPotentialHistory T (hS.trans hST) B u) =
        homogeneousDuhamel a b k ha ha1 hk s (homogeneousPotentialHistory S hS B v) := by
      apply homogeneousDuhamel_congr_on a b k s ha ha1 hk s.2.1
      intro τ hτ
      have hτS : τ ∈ Icc 0 S := ⟨hτ.1, hτ.2.trans s.2.2⟩
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτS.2.trans hST⟩
      change B (u (projIcc 0 T (hS.trans hST) τ)) = B (v (projIcc 0 S hS τ))
      rw [projIcc_of_mem _ hτT, projIcc_of_mem _ hτS]
      rfl
    exact (homogeneousLinearizedTrajectory_eq a b k T ha ha1 hk (hS.trans hST)
      m q u₀ ⟨s, s.2.1, s.2.2.trans hST⟩).trans
        (congrArg (fun w => homogeneousFreeOperator a b k s ha ha1 hk u₀ + w) heq)
  have heq := homogeneousLinearizedTrajectory_unique a b k S ha ha1 hk hS m q u₀ v hv
  exact congrArg (fun w : C(Icc (0 : ℝ) S, HomogeneousY a k) => w t) heq

theorem homogeneousLinearizedTrajectory_restart
    (a b k S T : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (m : ℕ) (q u₀ : HomogeneousY a k)
    (t : Icc (0 : ℝ) T) :
    homogeneousLinearizedTrajectory a b k (S + T) ha ha1 hk (add_nonneg hS hT) m q u₀
        ⟨S + t, add_nonneg hS t.2.1, add_le_add le_rfl t.2.2⟩ =
      homogeneousLinearizedTrajectory a b k T ha ha1 hk hT m q
        (homogeneousLinearizedTrajectory a b k (S + T) ha ha1 hk (add_nonneg hS hT) m q u₀
          ⟨S, hS, le_add_of_nonneg_right hT⟩) t := by
  let B := homogeneousLinearizedPotential a k ha ha1 hk m q
  let u := homogeneousLinearizedTrajectory a b k (S + T) ha ha1 hk (add_nonneg hS hT) m q u₀
  let v : C(Icc (0 : ℝ) T, HomogeneousY a k) :=
    { toFun := fun s => u ⟨S + s, add_nonneg hS s.2.1, add_le_add le_rfl s.2.2⟩
      continuous_toFun := u.continuous.comp
        ((continuous_const.add continuous_subtype_val).subtype_mk _) }
  let r := homogeneousPotentialHistory (S + T) (add_nonneg hS hT) B u
  have hr : Continuous r := continuous_homogeneousPotentialHistory _ _ _ _
  have hv : ∀ s : Icc (0 : ℝ) T,
      v s = homogeneousFreeOperator a b k s ha ha1 hk
        (u ⟨S, hS, le_add_of_nonneg_right hT⟩) +
          homogeneousDuhamel a b k ha ha1 hk s (homogeneousPotentialHistory T hT B v) := by
    intro s
    have hfree : homogeneousFreeOperator a b k (S + s) ha ha1 hk u₀ =
        homogeneousFreeOperator a b k s ha ha1 hk
          (homogeneousFreeOperator a b k S ha ha1 hk u₀) := by
      rw [add_comm S (s : ℝ), homogeneousFreeOperator_add]
    have hduh : homogeneousDuhamel a b k ha ha1 hk s (fun τ => r (S + τ)) =
        homogeneousDuhamel a b k ha ha1 hk s (homogeneousPotentialHistory T hT B v) := by
      apply homogeneousDuhamel_congr_on a b k s ha ha1 hk s.2.1
      intro τ hτ
      have hτT : τ ∈ Icc 0 T := ⟨hτ.1, hτ.2.trans s.2.2⟩
      have hSτ : S + τ ∈ Icc 0 (S + T) :=
        ⟨add_nonneg hS hτ.1, add_le_add le_rfl hτT.2⟩
      change B (u (projIcc 0 (S + T) (add_nonneg hS hT) (S + τ))) =
        B (v (projIcc 0 T hT τ))
      rw [projIcc_of_mem _ hSτ, projIcc_of_mem _ hτT]
      rfl
    calc
      v s = homogeneousFreeOperator a b k (S + s) ha ha1 hk u₀ +
          homogeneousDuhamel a b k ha ha1 hk (S + s) r :=
        homogeneousLinearizedTrajectory_eq a b k (S + T) ha ha1 hk
          (add_nonneg hS hT) m q u₀ _
      _ = homogeneousFreeOperator a b k s ha ha1 hk
          (homogeneousFreeOperator a b k S ha ha1 hk u₀ +
            homogeneousDuhamel a b k ha ha1 hk S r) +
          homogeneousDuhamel a b k ha ha1 hk s (homogeneousPotentialHistory T hT B v) := by
        rw [hfree, homogeneousDuhamel_restart a b k S s ha ha1 hk r hr, hduh, map_add]
        abel
      _ = _ := by
        rw [← homogeneousLinearizedTrajectory_eq a b k (S + T) ha ha1 hk
          (add_nonneg hS hT) m q u₀ ⟨S, hS, le_add_of_nonneg_right hT⟩]
  have heq := homogeneousLinearizedTrajectory_unique a b k T ha ha1 hk hT m q
    (u ⟨S, hS, le_add_of_nonneg_right hT⟩) v hv
  exact congrArg (fun w : C(Icc (0 : ℝ) T, HomogeneousY a k) => w t) heq

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousLinearizedSemigroup
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual homogeneous linearized semigroup

Finite-slab solutions agree on their common interval and restart at every
nonnegative time. These identities give the strongly continuous evolution
whose time-one map enters the finite-rank decomposition.
-/

open Set Filter Topology
open scoped NNReal

namespace DefocusingNLS

attribute [local irreducible] homogeneousFreeOperator

section

variable (a b k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
  (m : ℕ) (q : HomogeneousY a k)

theorem homogeneousLinearizedStep_eq_slab (T : ℝ) (hT : 0 ≤ T)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ T) (f : HomogeneousY a k) :
    homogeneousLinearizedStep a b k ha ha1 hk m q t f =
      homogeneousLinearizedTrajectory a b k T ha ha1 hk hT m q f ⟨t, t.2, ht⟩ := by
  symm
  exact homogeneousLinearizedTrajectory_restrict a b k t T ha ha1 hk t.2 ht m q f
    ⟨t, t.2, le_rfl⟩

theorem homogeneousLinearizedStep_add (s t : ℝ≥0) :
    homogeneousLinearizedStep a b k ha ha1 hk m q (s + t) =
      (homogeneousLinearizedStep a b k ha ha1 hk m q t).comp
        (homogeneousLinearizedStep a b k ha ha1 hk m q s) := by
  apply ContinuousLinearMap.ext
  intro f
  have hr := homogeneousLinearizedTrajectory_restart a b k s t ha ha1 hk s.2 t.2 m q f
    ⟨t, t.2, le_rfl⟩
  have hs := homogeneousLinearizedTrajectory_restrict a b k s (s + t) ha ha1 hk s.2
    (le_add_of_nonneg_right t.2) m q f ⟨s, s.2, le_rfl⟩
  change homogeneousLinearizedTrajectory a b k (s + t) ha ha1 hk (add_nonneg s.2 t.2)
    m q f ⟨s + t, add_nonneg s.2 t.2, le_rfl⟩ =
      homogeneousLinearizedTrajectory a b k t ha ha1 hk t.2 m q
        (homogeneousLinearizedTrajectory a b k s ha ha1 hk s.2 m q f
          ⟨s, s.2, le_rfl⟩) ⟨t, t.2, le_rfl⟩
  exact hr.trans (congrArg (fun v => homogeneousLinearizedTrajectory a b k t ha ha1 hk
    t.2 m q v ⟨t, t.2, le_rfl⟩) hs)

theorem continuous_homogeneousLinearizedStep_apply :
    Continuous (fun p : ℝ≥0 × HomogeneousY a k =>
      homogeneousLinearizedStep a b k ha ha1 hk m q p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let T : ℝ := p.1 + 1
  have hT : 0 ≤ T := by dsimp only [T] <;> positivity
  let g := fun z : ℝ≥0 × HomogeneousY a k =>
    homogeneousLinearizedPropagator a b k T ha ha1 hk hT m q z.2
      (projIcc 0 T hT z.1)
  have hg : Continuous g :=
    (continuous_homogeneousLinearizedPropagator_apply a b k T ha ha1 hk hT m q).comp
      ((((continuous_projIcc (h := hT)).comp (continuous_subtype_val.comp continuous_fst))).prodMk
        continuous_snd)
  apply hg.continuousAt.congr_of_eventuallyEq
  have hp : (p.1 : ℝ) < T := by dsimp only [T] <;> linarith
  have htime : Tendsto (fun z : ℝ≥0 × HomogeneousY a k => (z.1 : ℝ)) (𝓝 p)
      (𝓝 (p.1 : ℝ)) := (continuous_subtype_val.comp continuous_fst).continuousAt
  filter_upwards [htime.eventually (gt_mem_nhds hp)] with z hz
  rw [homogeneousLinearizedStep_eq_slab a b k ha ha1 hk m q T hT z.1 hz.le]
  change _ = homogeneousLinearizedTrajectory a b k T ha ha1 hk hT m q z.2
    (projIcc 0 T hT z.1)
  congr 1
  exact (projIcc_of_mem hT ⟨z.1.2, hz.le⟩).symm

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousComplexSemigroup
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The strongly continuous complexified linearized semigroup -/

open scoped NNReal

namespace DefocusingNLS

section

variable (a b k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
  (m : ℕ) (q : HomogeneousY a k)

local notation "H" => HomogeneousY a k

@[simp] theorem homogeneousComplexLinearizedStep_zero :
    homogeneousComplexLinearizedStep a b k ha ha1 hk m q 0 =
      ContinuousLinearMap.id ℂ (H × H) := by
  rw [homogeneousComplexLinearizedStep, homogeneousLinearizedStep_zero,
    homogeneousComplexification_id]

theorem homogeneousComplexLinearizedStep_add (s t : ℝ≥0) :
    homogeneousComplexLinearizedStep a b k ha ha1 hk m q (s + t) =
      (homogeneousComplexLinearizedStep a b k ha ha1 hk m q t).comp
        (homogeneousComplexLinearizedStep a b k ha ha1 hk m q s) := by
  simp only [homogeneousComplexLinearizedStep, homogeneousLinearizedStep_add,
    homogeneousComplexification_comp]

theorem continuous_homogeneousComplexLinearizedStep_apply :
    Continuous (fun p : ℝ≥0 × (H × H) =>
      homogeneousComplexLinearizedStep a b k ha ha1 hk m q p.1 p.2) := by
  let X := homogeneousComplexReal a k ha ha1 hk
  let Y := homogeneousComplexImag a k ha ha1 hk
  let J := homogeneousConjugation a k ha ha1 hk
  have hX := (continuous_homogeneousLinearizedStep_apply a b k ha ha1 hk m q).comp
    (continuous_fst.prodMk (X.continuous.comp continuous_snd))
  have hY := (continuous_homogeneousLinearizedStep_apply a b k ha ha1 hk m q).comp
    (continuous_fst.prodMk (Y.continuous.comp continuous_snd))
  change Continuous (fun p : ℝ≥0 × (H × H) =>
    (homogeneousLinearizedStep a b k ha ha1 hk m q p.1 (X p.2) +
        Complex.I • homogeneousLinearizedStep a b k ha ha1 hk m q p.1 (Y p.2),
      J (homogeneousLinearizedStep a b k ha ha1 hk m q p.1 (X p.2)) +
        Complex.I • J (homogeneousLinearizedStep a b k ha ha1 hk m q p.1 (Y p.2))))
  exact (hX.add (hY.const_smul Complex.I)).prodMk
    ((J.continuous.comp hX).add ((J.continuous.comp hY).const_smul Complex.I))

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousComplexStrongContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Strong continuity of the complexified physical evolution

This section of the joint continuity theorem keeps its proof independent of
any concrete matched profile or shooting parameters.
-/

open scoped NNReal

namespace DefocusingNLS

theorem stronglyContinuous_homogeneousComplexLinearizedStep
    (a b k : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (m : ℕ) (q : HomogeneousY a k) (u : HomogeneousY a k × HomogeneousY a k) :
    Continuous (fun t : ℝ≥0 =>
      homogeneousComplexLinearizedStep a b k ha ha1 hk m q t u) := by
  exact (continuous_homogeneousComplexLinearizedStep_apply a b k ha ha1 hk m q).curry_left

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFiniteSemigroup
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Short-time averaging for the finite-dimensional semigroup

On a finite-dimensional invariant subspace, strong continuity is norm
continuity. An invertible short-time integral then converts the semigroup
identity into a differential equation. These are supporting lemmas for the
actual contour subspace, with no spectral classification premise.
-/

open Set Filter Topology MeasureTheory
open scoped NNReal

namespace DefocusingNLS

section Averaging

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- A continuous operator family starting at the identity has an invertible
integral over some short positive interval. -/
theorem continuous_exists_unit_integral (f : ℝ → A) (hf : Continuous f)
    (hzero : f 0 = 1) :
    ∃ ε : ℝ, 0 < ε ∧ IsUnit (∫ s in (0 : ℝ)..ε, f s) := by
  have hd : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, f s) (1 : A) 0 := by
    simpa only [hzero] using (hf.integral_hasStrictDerivAt 0 0).hasDerivAt
  have hlim : Tendsto (fun t : ℝ => t⁻¹ • ∫ s in (0 : ℝ)..t, f s)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : A)) := by
    simpa only [zero_add, intervalIntegral.integral_same, sub_zero] using
      hd.tendsto_slope_zero_right
  have hu := hlim.eventually
    (Units.isOpen.mem_nhds (show IsUnit (1 : A) from isUnit_one))
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨ε, hε, hunit⟩ := (hpos.and hu).exists
  change 0 < ε at hε
  refine ⟨ε, hε, ?_⟩
  have hscalar : IsUnit (algebraMap ℝ A ε) :=
    (isUnit_iff_ne_zero.mpr hε.ne').map (algebraMap ℝ A)
  have hproduct := hscalar.mul hunit
  simpa only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    smul_smul, mul_inv_cancel₀ hε.ne', one_smul] using hproduct

/-- The integrated semigroup identity. -/
theorem continuous_semigroup_integral_shift (f : ℝ → A) (hf : Continuous f)
    (hmul : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → f (s + t) = f s * f t)
    {ε s : ℝ} (hε : 0 ≤ ε) (hs : 0 ≤ s) :
    f s * (∫ t in (0 : ℝ)..ε, f t) = ∫ t in s..s + ε, f t := by
  have hmap := (ContinuousLinearMap.mul ℝ A (f s)).intervalIntegral_comp_comm
    (hf.intervalIntegrable (μ := volume) 0 ε)
  change (∫ t in (0 : ℝ)..ε, f s * f t) =
    f s * (∫ t in (0 : ℝ)..ε, f t) at hmap
  rw [← hmap]
  calc
    (∫ t in (0 : ℝ)..ε, f s * f t) = ∫ t in (0 : ℝ)..ε, f (s + t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht0 : 0 ≤ t := (Set.uIcc_of_le hε ▸ ht).1
      exact (hmul s t hs ht0).symm
    _ = ∫ t in s..s + ε, f t := by
      simpa only [add_zero] using intervalIntegral.integral_comp_add_left (a := 0) (b := ε) f s

/-- Norm continuity and the semigroup identity produce a bounded generator,
without a differentiability hypothesis on the semigroup. -/
theorem continuous_semigroup_hasRightDerivative (f : ℝ → A) (hf : Continuous f)
    (hzero : f 0 = 1)
    (hmul : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → f (s + t) = f s * f t) :
    ∃ G : A, ∀ s : ℝ, 0 ≤ s →
      HasDerivWithinAt f (f s * G) (Ici s) s := by
  obtain ⟨ε, hε, hunit⟩ := continuous_exists_unit_integral f hf hzero
  let F : ℝ → A := fun t => ∫ u in (0 : ℝ)..t, f u
  let J : A := ∫ u in (0 : ℝ)..ε, f u
  let G : A := (f ε - 1) * Ring.inverse J
  let H : ℝ → A := fun s => (F (s + ε) - F s) * Ring.inverse J
  have hF (s : ℝ) : HasDerivAt F (f s) s :=
    (hf.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hH (s : ℝ) (hs : 0 ≤ s) : H s = f s := by
    have hshift := continuous_semigroup_integral_shift f hf hmul hε.le hs
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) 0 s) (hf.intervalIntegrable (μ := volume) s (s + ε))
    have hdiff : F (s + ε) - F s = f s * J := by
      change (∫ u in (0 : ℝ)..s + ε, f u) - (∫ u in (0 : ℝ)..s, f u) =
        f s * (∫ u in (0 : ℝ)..ε, f u)
      rw [← hadd, add_sub_cancel_left, hshift]
    dsimp only [H]
    rw [hdiff, mul_assoc, Ring.mul_inverse_cancel J hunit, mul_one]
  refine ⟨G, fun s hs => ?_⟩
  have hnum : HasDerivAt (fun t => F (t + ε) - F t)
      (f (s + ε) - f s) s := by
    refine (((hF (s + ε)).scomp s ((hasDerivAt_id s).add_const ε)).sub (hF s)).congr_deriv (Eq.symm ?_)
    · simp only [one_smul]
  have hd : HasDerivAt H (f s * G) s := by
    convert hnum.mul_const (Ring.inverse J) using 1
    all_goals try with_reducible_and_instances rfl
    dsimp only [G]
    rw [hmul s ε hs hε.le]
    simp only [mul_sub, one_mul, sub_mul, mul_assoc]
  exact hd.hasDerivWithinAt.congr
    (fun t ht => (hH t (hs.trans ht)).symm) (hH s hs).symm

/-- The bounded generator obtained by averaging represents the semigroup
by an exponential for every nonnegative time. -/
theorem continuous_semigroup_eq_exp (f : ℝ → A) (hf : Continuous f)
    (hzero : f 0 = 1)
    (hmul : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → f (s + t) = f s * f t) :
    ∃ G : A, ∀ t : ℝ, 0 ≤ t → f t = NormedSpace.exp (t • G) := by
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  obtain ⟨G, hG⟩ := continuous_semigroup_hasRightDerivative f hf hzero hmul
  let g : ℝ → A := fun t => f t * NormedSpace.exp (t • (-G))
  have hg : Continuous g := hf.mul
    (differentiable_exp_smul_const ℝ (-G)).continuous
  have hgderiv (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt g 0 (Ici s) s := by
    have h := (hG s hs).mul
      (hasDerivAt_exp_smul_const' (-G) s).hasDerivWithinAt
    convert h using 1
    all_goals try with_reducible_and_instances rfl
    simp only [neg_mul, mul_neg, mul_assoc, add_neg_cancel]
  refine ⟨G, fun t ht => ?_⟩
  have heq : f t * NormedSpace.exp (t • (-G)) = 1 := by
    have h := constant_of_has_deriv_right_zero (a := 0) (b := t)
      hg.continuousOn (fun s hs => hgderiv s hs.1) t ⟨ht, le_rfl⟩
    simpa only [g, hzero, zero_smul, NormedSpace.exp_zero, mul_one] using h
  have hinv : NormedSpace.exp (t • (-G)) * NormedSpace.exp (t • G) = 1 := by
    rw [smul_neg, ← NormedSpace.exp_add_of_commute ((Commute.refl (t • G)).neg_left),
      neg_add_cancel, NormedSpace.exp_zero]
  calc
    f t = f t * (NormedSpace.exp (t • (-G)) * NormedSpace.exp (t • G)) := by
      rw [hinv, mul_one]
    _ = (f t * NormedSpace.exp (t • (-G))) * NormedSpace.exp (t • G) :=
      (mul_assoc _ _ _).symm
    _ = NormedSpace.exp (t • G) := by rw [heq, one_mul]

end Averaging

section FiniteDimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- Strongly continuous finite-dimensional semigroups are matrix
exponentials; differentiability is a conclusion. -/
theorem finiteDimensional_semigroup_eq_exp (S : ℝ≥0 → E →L[ℂ] E)
    (hS : ∀ x : E, Continuous (fun t => S t x)) (hzero : S 0 = 1)
    (hadd : ∀ s t : ℝ≥0, S (s + t) = S t * S s) :
    ∃ G : E →L[ℂ] E, ∀ t : ℝ≥0, S t = NormedSpace.exp ((t : ℝ) • G) := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hc : Continuous S := continuous_clm_apply.mpr hS
  let f : ℝ → E →L[ℂ] E := fun t => S t.toNNReal
  have hf : Continuous f := hc.comp continuous_real_toNNReal
  have hf0 : f 0 = 1 := by simpa only [f, Real.toNNReal_zero] using hzero
  have hmul (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : f (s + t) = f s * f t := by
    dsimp only [f]
    rw [Real.toNNReal_add hs ht, add_comm, hadd]
  obtain ⟨G, hG⟩ := continuous_semigroup_eq_exp f hf hf0 hmul
  refine ⟨G, fun t => ?_⟩
  simpa only [f, Real.toNNReal_coe] using hG t t.2

end FiniteDimension

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousInvariantSemigroup
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Restriction to the finite-dimensional contour space

A projection commuting with the actual evolution has an invariant range.
Strong continuity therefore gives a matrix generator on that range.
-/

open Set
open scoped NNReal

namespace DefocusingNLS

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The finite contour space of a strongly continuous semigroup has an
actual matrix generator. -/
theorem projectionSemigroupRestriction_eq_exp
    (S : ℝ≥0 → E →L[ℂ] E) (Q : E →L[ℂ] E)
    (hcomm : ∀ t, Commute (S t) Q)
    (hfin : FiniteDimensional ℂ Q.range)
    (hS : ∀ x : E, Continuous (fun t => S t x)) (hzero : S 0 = 1)
    (hadd : ∀ s t : ℝ≥0, S (s + t) = S t * S s) :
    ∃ G : Q.range →L[ℂ] Q.range, ∀ t : ℝ≥0,
      projectionSemigroupRestriction S Q hcomm t =
        NormedSpace.exp ((t : ℝ) • G) := by
  let : FiniteDimensional ℂ Q.range := hfin
  let R := projectionSemigroupRestriction S Q hcomm
  have hRc (x : Q.range) : Continuous (fun t => R t x) := by
    exact (hS x).subtype_mk (fun t => projection_range_invariant
      (S t) Q (hcomm t) x x.property)
  have hR0 : R 0 = 1 := by
    ext x
    change S 0 (x : E) = x
    rw [hzero]
    rfl
  have hRadd (s t : ℝ≥0) : R (s + t) = R t * R s := by
    ext x
    change S (s + t) (x : E) = S t (S s (x : E))
    rw [hadd]
    rfl
  exact finiteDimensional_semigroup_eq_exp R hRc hR0 hRadd

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousGeneratorEigenvector
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Generator eigenvectors and the contour radius

The exponential representation identifies generator eigenvectors with step
multipliers and converts their modulus into a real-part estimate.
-/

namespace DefocusingNLS

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem operator_exp_apply_of_eigenvector (G : E →L[ℂ] E) (lam : ℂ) (u : E)
    (hu : G u = lam • u) : NormedSpace.exp G u = Complex.exp lam • u := by
  have hp (n : ℕ) : (G ^ n) u = lam ^ n • u := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hu]
        simp only [smul_smul, pow_succ, mul_comm]
  have hs := (ContinuousLinearMap.apply ℂ E u).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) G)
  have ht := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) lam).smul_const u
  have he : NormedSpace.exp G u = NormedSpace.exp lam • u := by
    apply HasSum.unique hs
    convert ht using 1
    all_goals try with_reducible_and_instances rfl
    ext n
    simp only [ContinuousLinearMap.apply_apply, smul_apply,
      hp, smul_smul, smul_eq_mul]
  simpa only [← Complex.exp_eq_exp_ℂ] using he

theorem real_smul_operator_exp_apply_of_eigenvector (G : E →L[ℂ] E)
    (lam : ℂ) (u : E) (hu : G u = lam • u) (t : ℝ) :
    NormedSpace.exp (t • G) u = Complex.exp ((t : ℂ) * lam) • u := by
  apply operator_exp_apply_of_eigenvector
  rw [smul_apply, hu, ← smul_assoc, Complex.real_smul]

theorem generator_realPart_gt_of_step_modulus (lam : ℂ) (t γ : ℝ)
    (ht : 0 < t) (hmod : Real.exp (-γ * t) < ‖Complex.exp ((t : ℂ) * lam)‖) :
    -γ < lam.re := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hmod
  have h := Real.exp_lt_exp.mp hmod
  nlinarith

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSemigroupDecay
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # From a decaying time step to continuous-time decay

Strong continuity gives the bounded propagation on one compact time interval.
The remaining estimate is a division of time into integral steps and one
bounded remainder interval.
-/

open Set
open scoped NNReal

namespace DefocusingNLS

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem stronglyContinuous_family_compact_bound (S : ℝ≥0 → E →L[ℂ] E)
    (hS : ∀ x : E, Continuous (fun t => S t x)) (τ : ℝ≥0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ≥0, t ≤ τ → ‖S t‖ ≤ M := by
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun t : Icc (0 : ℝ≥0) τ => S t) (by
    intro x
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) τ)).exists_bound_of_continuousOn
      (hS x).continuousOn
    exact ⟨C, fun t => hC t t.property⟩)
  exact ⟨max M 0, le_max_right _ _, fun t ht =>
    (hM ⟨t, bot_le, ht⟩).trans (le_max_left _ _)⟩

omit [CompleteSpace E] in
theorem semigroup_nat_mul (S : ℝ≥0 → E →L[ℂ] E)
    (hzero : S 0 = 1)
    (hadd : ∀ s t, S (s + t) = S t * S s) (τ : ℝ≥0) (n : ℕ) :
    S ((n : ℝ≥0) * τ) = (S τ) ^ n := by
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_mul, pow_zero] using hzero
  | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hadd, ih, pow_succ']

theorem continuous_decay_of_step_decay (S : ℝ≥0 → E →L[ℂ] E)
    (hzero : S 0 = 1) (hadd : ∀ s t, S (s + t) = S t * S s)
    (hS : ∀ x : E, Continuous (fun t => S t x))
    (V : Set E) (τ : ℝ≥0) (hτ : 0 < τ) (r C : ℝ)
    (hr : 0 < r) (hr1 : r < 1) (hC : 0 ≤ C)
    (hstep : ∀ n : ℕ, ∀ x ∈ V, ‖((S τ) ^ n) x‖ ≤ C * r ^ n * ‖x‖) :
    ∃ D δ : ℝ, 0 ≤ D ∧ 0 < δ ∧ ∀ t : ℝ≥0, ∀ x ∈ V,
      ‖S t x‖ ≤ D * Real.exp (-δ * (t : ℝ)) * ‖x‖ := by
  obtain ⟨M, hM, hbound⟩ := stronglyContinuous_family_compact_bound S hS τ
  have hτR : 0 < (τ : ℝ) := hτ
  let δ : ℝ := -Real.log r / τ
  have hlog : Real.log r < 0 := Real.log_neg hr hr1
  have hδ : 0 < δ := div_pos (neg_pos.mpr hlog) hτR
  refine ⟨M * C / r, δ, by positivity, hδ, ?_⟩
  intro t x hx
  let n : ℕ := ⌊(t : ℝ) / τ⌋₊
  have hn : (n : ℝ) ≤ (t : ℝ) / τ := Nat.floor_le (div_nonneg t.2 hτR.le)
  have hn' : (t : ℝ) / τ < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hnτ : (n : ℝ) * τ ≤ (t : ℝ) := (le_div_iff₀ hτR).mp hn
  let u : ℝ≥0 := ⟨(t : ℝ) - (n : ℝ) * τ, sub_nonneg.mpr hnτ⟩
  have hu : u ≤ τ := by
    change (t : ℝ) - (n : ℝ) * τ ≤ (τ : ℝ)
    have h := (div_lt_iff₀ hτR).mp hn'
    nlinarith
  have ht : t = (n : ℝ≥0) * τ + u := by
    apply Subtype.ext
    change (t : ℝ) = (n : ℝ) * τ + ((t : ℝ) - (n : ℝ) * τ)
    ring
  have hsplit : S t = S u * (S τ) ^ n := by
    rw [ht, hadd, semigroup_nat_mul S hzero hadd]
  have hgeom : r ^ n ≤ Real.exp (-δ * (t : ℝ)) / r := by
    have hh : (n : ℝ) * Real.log r ≤ ((t : ℝ) / τ - 1) * Real.log r :=
      mul_le_mul_of_nonpos_right (by linarith : (t : ℝ) / τ - 1 ≤ (n : ℝ)) hlog.le
    have he : ((t : ℝ) / τ - 1) * Real.log r = -δ * (t : ℝ) - Real.log r := by
      dsimp only [δ]
      field_simp
    calc
      r ^ n = Real.exp ((n : ℝ) * Real.log r) := by
        rw [Real.exp_nat_mul, Real.exp_log hr]
      _ ≤ Real.exp (((t : ℝ) / τ - 1) * Real.log r) := Real.exp_le_exp.mpr hh
      _ = Real.exp (-δ * (t : ℝ)) / r := by rw [he, Real.exp_sub, Real.exp_log hr]
  calc
    ‖S t x‖ = ‖S u (((S τ) ^ n) x)‖ := by rw [hsplit]; rfl
    _ ≤ ‖S u‖ * ‖((S τ) ^ n) x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M * (C * r ^ n * ‖x‖) :=
      mul_le_mul (hbound u hu) (hstep n x hx) (norm_nonneg _) hM
    _ ≤ M * (C * (Real.exp (-δ * (t : ℝ)) / r) * ‖x‖) := by
      gcongr
    _ = M * C / r * Real.exp (-δ * (t : ℝ)) * ‖x‖ := by ring

end

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousContourGenerator
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The generator on the actual contour complement

For the manuscript threshold -1/32, a contracting-plus-finite-rank step
produces a finite-dimensional generator whose eigenvalues are strictly to
the right of that line. The complementary evolution decays exponentially.
-/

open scoped NNReal

namespace DefocusingNLS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem semigroup_contour_generator (S : ℝ≥0 → E →L[ℂ] E)
    (hzero : S 0 = 1) (hadd : ∀ s t, S (s + t) = S t * S s)
    (hS : ∀ x : E, Continuous (fun t => S t x))
    (τ : ℝ≥0) (hτ : 0 < τ) (B K : E →L[ℂ] E)
    (hstep : S τ = B + K) (hB : ‖B‖ < 1)
    (hK : FiniteDimensional ℂ (LinearMap.range K.toLinearMap)) :
    HasFiniteContourGenerator S := by
  have hτR : 0 < (τ : ℝ) := hτ
  have hη : Real.exp (-(τ : ℝ) / 32) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hτR) (by norm_num)
  obtain ⟨r, hηr, hr0, hr1, hres, Q, hQeq, hQ, hfin, hcomm0, C, hC, hpowers⟩ :=
    finiteRank_canonical_contour_decomposition B K hB hK
      (Real.exp (-(τ : ℝ) / 32)) hη
  have hcomm (s : ℝ≥0) : Commute (S s) Q := by
    apply hcomm0
    rw [← hstep]
    change S s * S τ = S τ * S s
    rw [← hadd, ← hadd, add_comm s τ]
  obtain ⟨G, hG⟩ := projectionSemigroupRestriction_eq_exp S Q hcomm hfin hS hzero hadd
  refine ⟨Q, hQ, hfin, hcomm, ?_, G, hG, ?_⟩
  · apply continuous_decay_of_step_decay S hzero hadd hS
      {u | Q u = 0} τ hτ r C hr0 hr1 hC
    intro j u hu
    simpa only [hstep] using hpowers j u hu
  · intro lam u hu hGu
    let : FiniteDimensional ℂ Q.range := hfin
    have hu0 : (u : E) ≠ 0 := by
      intro he
      apply hu
      exact Subtype.ext he
    have hfix : Q (u : E) = u := by
      obtain ⟨v, hv⟩ := u.property
      rw [← hv]
      exact congrArg (fun L : E →L[ℂ] E => L v) hQ
    have he := real_smul_operator_exp_apply_of_eigenvector G lam u hGu (τ : ℝ)
    have hsu : (S τ) (u : E) = Complex.exp (((τ : ℝ) : ℂ) * lam) • (u : E) := by
      have hh := congrArg (fun L : Q.range →L[ℂ] Q.range => (L u : E)) (hG τ)
      change S τ (u : E) = (NormedSpace.exp ((τ : ℝ) • G) u : E) at hh
      rw [he] at hh
      exact hh
    have hmod : r < ‖Complex.exp (((τ : ℝ) : ℂ) * lam)‖ := by
      apply contourComplement_eigenvector_modulus (S τ) hr0
        (fun z hz => by simpa only [hstep] using hres z hz) hu0 hsu
      simpa only [hstep, ← hQeq] using hfix
    apply generator_realPart_gt_of_step_modulus lam (τ : ℝ) (1 / 32) hτR
    convert hηr.trans hmod using 1
    all_goals try with_reducible_and_instances rfl
    congr 1
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousEnergyGenerator
attribute [-instance] _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The finite contour generator at a prescribed coercive Sobolev order -/

open Filter Topology
open scoped NNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousLinearized_finite_generator_of_gap (a b : ℝ) (N : ℕ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < ((N + 1 : ℕ) : ℝ))
    (m : ℕ) (q : HomogeneousY a ((N + 1 : ℕ) : ℝ)) (M : ℝ) (hM : 0 ≤ M)
    (hQB : ∀ x : E, ‖homogeneousPhysicalCLM a ((N + 1 : ℕ) : ℝ) ha ha1 hk q x‖ ^
      (2 * (m + 1)) ≤ M)
    (hgap : 0 < ((N + 1 : ℕ) : ℝ) + 2 * a - 6 -
      2 * ((2 * ((m + 1 : ℕ) : ℝ) + 1) * M)) :
    HasFiniteContourGenerator
      (homogeneousComplexLinearizedStep a b ((N + 1 : ℕ) : ℝ) ha ha1 hk (m + 1) q) := by
  obtain ⟨c, hc, hcontract⟩ :=
    homogeneousLinearized_weakNull_contraction a b N ha ha1 hk m q M hM hQB hgap
  let T := (Real.log 4 + 1) / c
  have hT : 0 < T := div_pos (by have := Real.log_pos (show (1 : ℝ) < 4 by norm_num); linarith) hc
  let t : ℝ≥0 := ⟨T, hT.le⟩
  have hexp : Real.exp (-c * T) < 1 / 4 := by
    have heq : -c * T = -(Real.log 4 + 1) := by
      dsimp only [T]
      field_simp
    rw [heq, Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num)]
    rw [inv_eq_one_div]
    apply (div_lt_iff₀ (by positivity)).mpr
    have h := (Real.one_lt_exp_iff).mpr (show (0 : ℝ) < 1 by norm_num)
    nlinarith
  let S := homogeneousLinearizedStep a b ((N + 1 : ℕ) : ℝ) ha ha1 hk (m + 1) q t
  have hvalue (v : HomogeneousY a ((N + 1 : ℕ) : ℝ)) :
      S v = homogeneousLinearizedPropagator a b ((N + 1 : ℕ) : ℝ) T ha ha1 hk
        hT.le (m + 1) q v ⟨T, hT.le, le_rfl⟩ := rfl
  have hweak : ∀ u : ℕ → HomogeneousY a ((N + 1 : ℕ) : ℝ), (∀ j, ‖u j‖ ≤ 1) →
      (∀ ℓ : HomogeneousY a ((N + 1 : ℕ) : ℝ) →L[ℝ] ℂ,
        Tendsto (fun j => ℓ (u j)) atTop (𝓝 0)) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ‖S (u j)‖ ^ 2 < Real.exp (-c * T) + ε := by
    intro u hu hw ε hε
    simp_rw [hvalue]
    simpa only [one_pow, mul_one] using
      hcontract T hT.le 1 u hu hw ε hε
  obtain ⟨B, K, hS, hB, hK⟩ := homogeneousOperator_complexFiniteRank_contraction a
    ((N + 1 : ℕ) : ℝ) (Real.exp (-c * T)) ha ha1 hk (Real.exp_pos _).le hexp S hweak
  let SC := homogeneousComplexLinearizedStep a b ((N + 1 : ℕ) : ℝ) ha ha1 hk (m + 1) q
  have hSc (u : HomogeneousY a ((N + 1 : ℕ) : ℝ) ×
      HomogeneousY a ((N + 1 : ℕ) : ℝ)) : Continuous (fun s : ℝ≥0 => SC s u) :=
    stronglyContinuous_homogeneousComplexLinearizedStep a b
      ((N + 1 : ℕ) : ℝ) ha ha1 hk (m + 1) q u
  exact semigroup_contour_generator SC
    (homogeneousComplexLinearizedStep_zero a b ((N + 1 : ℕ) : ℝ) ha ha1 hk (m + 1) q)
    (fun s t => homogeneousComplexLinearizedStep_add a b ((N + 1 : ℕ) : ℝ)
      ha ha1 hk (m + 1) q s t) hSc t hT B K hS hB hK

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSymbolMembership
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousComplexReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.homogeneousComplexificationReal_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_apply _root_.OAI.DefocusingNLS.homogeneousComplexification_id _root_.OAI.DefocusingNLS.homogeneousDuhamel_zero _root_.OAI.DefocusingNLS.homogeneousForcedTrajectory_zero _root_.OAI.DefocusingNLS.homogeneousFourierPairing_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedHistory_zero _root_.OAI.DefocusingNLS.homogeneousLinearizedPropagator_apply _root_.OAI.DefocusingNLS.homogeneousLinearizedStep_zero _root_.OAI.DefocusingNLS.homogeneousLocalObservation_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.homogeneousPhysicalL2Product_apply _root_.OAI.DefocusingNLS.homogeneousTopCommutator_apply _root_.OAI.DefocusingNLS.homogeneousTranslationVector_norm _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual homogeneous-space membership from physical symbol estimates

A smooth physical profile with the manuscript's `|x|^(-2a)` derivative decay
has a representative in the faithful Fourier completion.  The proof builds
the representative from a compact core and normalized dyadic annuli.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem exists_finite_symbol_membership_order (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    ∃ N : ℕ, ∀ (Q : E → ℂ), ContDiff ℝ ∞ Q → ∀ D : ℝ, 0 ≤ D →
      (∀ n ≤ N, ∀ y : E, y ≠ 0 →
        ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) →
      ∃ q : HomogeneousY a k, ∀ y : E, homogeneousPhysicalCLM a k ha ha1 hk q y = Q y := by
  obtain ⟨N, C, _hC, hCbound⟩ := exists_homogeneous_from_schwartz_annuli a k ha ha1 hk
  refine ⟨N, ?_⟩
  intro Q hQ D hD hsymbol
  let κ := homogeneousAnnulusCutoff
  let hκ := homogeneousAnnulusCutoff_hasCompactSupport
  let ψ : ℕ → 𝓢(E, ℂ) := fun j =>
    homogeneousAnnulusPiece a ((2 : ℝ) ^ j) κ hκ Q hQ
  let J := homogeneousAnnulusJetConstant a κ N
  have hJ : 0 ≤ J := homogeneousAnnulusJetConstant_nonneg a κ N
  have hjet (j n : ℕ) (hn : n ≤ N) (x : E) :
      (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n (ψ j) x‖ ≤ J * D :=
    homogeneousAnnulusPiece_jet_bound a ((2 : ℝ) ^ j) D ha (by positivity) hD
      κ hκ homogeneousAnnulusCutoff_support Q hQ N hsymbol n hn x
  obtain ⟨qtail, htail, _hnorm⟩ := hCbound ψ (J * D) (mul_nonneg hJ hD) hjet
  let core : 𝓢(E, ℂ) :=
    (homogeneousCoreCutoff_hasCompactSupport.mul_right (f' := Q)).toSchwartzMap
      (homogeneousCoreCutoff.smooth'.mul hQ)
  refine ⟨homogeneousSchwartzEmbedding a k ha ha1 hk core + qtail, ?_⟩
  intro y
  have ht : homogeneousPhysicalCLM a k ha ha1 hk qtail y =
      (1 - homogeneousCoreCutoff y) * Q y := by
    rw [htail]
    have he (j : ℕ) :
        (((2 : ℝ) ^ j) ^ (-2 * a) : ℝ) * ψ j (((2 : ℝ) ^ j)⁻¹ • y) =
          homogeneousAnnulusCutoff (((2 : ℝ) ^ j)⁻¹ • y) * Q y :=
      homogeneousAnnulusPiece_rescale a ((2 : ℝ) ^ j) (by positivity) κ hκ Q hQ y
    simp_rw [he]
    exact ((homogeneousAnnulusCutoff_dyadic_sum y).mul_right (Q y)).tsum_eq
  rw [map_add]
  change homogeneousPhysicalCLM a k ha ha1 hk
    (homogeneousSchwartzEmbedding a k ha ha1 hk core) y +
      homogeneousPhysicalCLM a k ha ha1 hk qtail y = _
  rw [homogeneousPhysicalCLM_Schwartz, ht]
  change homogeneousCoreCutoff y * Q y + (1 - homogeneousCoreCutoff y) * Q y = Q y
  ring

theorem exists_homogeneous_of_symbol_decay (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) :
    ∃ q : HomogeneousY a k, ∀ y : E, homogeneousPhysicalCLM a k ha ha1 hk q y = Q y := by
  obtain ⟨N, hN⟩ := exists_finite_symbol_membership_order a k ha ha1 hk
  choose D hD hDbound using hsymbol
  let B := ∑ n ∈ Finset.range (N + 1), D n
  have hB : 0 ≤ B := Finset.sum_nonneg (fun n _ => hD n)
  apply hN Q hQ B hB
  intro n hn y hy
  have hnB : D n ≤ B :=
    Finset.single_le_sum (fun j _ => hD j) (Finset.mem_range.mpr (by omega))
  exact (hDbound n y hy).trans
    (mul_le_mul_of_nonneg_right hnB (Real.rpow_nonneg (norm_nonneg _) _))

/-- Only the decay at infinity needs to be supplied; smoothness controls the core. -/
theorem exists_homogeneous_of_symbol_decay_at_infinity (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ n : ℕ, ∃ D : ℝ, ∀ y : E, 1 ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) :
    ∃ q : HomogeneousY a k, ∀ y : E, homogeneousPhysicalCLM a k ha ha1 hk q y = Q y := by
  apply exists_homogeneous_of_symbol_decay a k ha ha1 hk Q hQ
  intro n
  obtain ⟨D, hD⟩ := hsymbol n
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    ((hQ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (n : ℕ∞ω) ≤ ∞)).continuous_iteratedFDeriv'.continuousOn)
  let B := max (max C 0) D
  have hB : 0 ≤ B := (le_max_right C 0).trans (le_max_left _ _)
  refine ⟨B, hB, ?_⟩
  intro y hy
  by_cases hlarge : 1 ≤ ‖y‖
  · exact (hD y hlarge).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _))
  · have hsmall : ‖y‖ ≤ 1 := (lt_of_not_ge hlarge).le
    have hyB : ‖iteratedFDeriv ℝ n Q y‖ ≤ B :=
      (hC y (by simpa [Metric.mem_closedBall, dist_zero_right] using hsmall)).trans
        ((le_max_left C 0).trans (le_max_left _ _))
    have hpow : 1 ≤ ‖y‖ ^ (-2 * a - (n : ℝ)) := by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
      have h := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy) hsmall
        (show -2 * a - (n : ℝ) ≤ 0 by linarith)
      simpa using h
    exact hyB.trans (le_mul_of_one_le_right hB hpow)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzCoreSampling
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform sampling of the fixed compact core of a profile -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem exists_schwartz_weightedJet_bound (ψ : 𝓢(E, ℂ)) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n ≤ N, ∀ x : E,
      (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n ψ x‖ ≤ D := by
  let D : ℝ := 2 ^ N * (Finset.Iic (N, N)).sup (schwartzSeminormFamily ℝ E ℂ) ψ
  refine ⟨D, by dsimp [D] <;> positivity, ?_⟩
  intro n hn x
  simpa only [D, schwartzSeminormFamily] using!
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (N, N)) (k := N) (n := n) le_rfl hn ψ x

theorem exists_schwartzCore_sampling_bound (a k : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (χ ψ : 𝓢(E, ℂ)) (hψ : HasCompactSupport (ψ : E → ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L),
      ‖schwartzTorusSample a k L ha1 hk hL
        (radianFourierKernel (schwartzScaledCutoff L⁻¹ χ ψ hψ))‖ ≤ C := by
  obtain ⟨N, C, hC, hb⟩ := exists_schwartzTorusSample_physicalJet_bound a k ha1 hk
  obtain ⟨D, hD, hjet⟩ := exists_schwartz_weightedJet_bound ψ N
  let B := schwartzCutoffJetConstant χ N
  have hB : 0 ≤ B := schwartzCutoffJetConstant_nonneg χ N
  refine ⟨C * (B * D), mul_nonneg hC (mul_nonneg hB hD), ?_⟩
  intro L hL
  have hLp : 0 < L := by linarith
  exact hb (schwartzScaledCutoff L⁻¹ χ ψ hψ) (B * D) (mul_nonneg hB hD)
    (fun n hn x => schwartzScaledCutoff_jet_bound L⁻¹ D (inv_pos.mpr hLp)
      ((inv_le_one₀ hLp).mpr hL) hD χ ψ hψ N hjet n hn x) L hL

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzDilationJets
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Physical Schwartz dilation and bounded scale ratios

The annulus immediately outside radius L has radius at most 2L.  Its extra
scale ratio lies in [1,2], where finite weighted jets remain uniformly bounded.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartzPhysicalDilation_comp (a R S : ℝ) (hR : 0 < R) (hS : 0 < S)
    (ψ : 𝓢(E, ℂ)) :
    schwartzPhysicalDilation a R hR (schwartzPhysicalDilation a S hS ψ) =
      schwartzPhysicalDilation a (R * S) (mul_pos hR hS) ψ := by
  ext x
  simp only [schwartzPhysicalDilation_apply]
  have harg : S⁻¹ • (R⁻¹ • x) = (R * S)⁻¹ • x := by
    rw [smul_smul, mul_inv_rev]
  rw [harg, Real.mul_rpow hR.le hS.le, Complex.ofReal_mul]
  ring

theorem schwartzPhysicalDilation_jet_norm (a R : ℝ) (hR : 0 < R)
    (ψ : 𝓢(E, ℂ)) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (schwartzPhysicalDilation a R hR ψ) x‖ =
      R ^ (-2 * a) * (R⁻¹) ^ n * ‖iteratedFDeriv ℝ n ψ (R⁻¹ • x)‖ := by
  have hin : ContDiff ℝ ∞ (fun y : E => ψ (R⁻¹ • y)) :=
    ψ.smooth'.comp (contDiff_id.const_smul R⁻¹)
  have hf : (schwartzPhysicalDilation a R hR ψ : E → ℂ) =
      fun y => (R ^ (-2 * a) : ℝ) • ψ (R⁻¹ • y) := by
    funext y
    simp only [schwartzPhysicalDilation_apply, Complex.real_smul]
  have hd : iteratedFDeriv ℝ n (fun y : E => ψ (R⁻¹ • y)) =
      fun y => (R⁻¹) ^ n • iteratedFDeriv ℝ n ψ (R⁻¹ • y) := by
    simpa only using! iteratedFDeriv_comp_const_smul R⁻¹ (ψ.smooth'.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
  rw [hf, iteratedFDeriv_const_smul_apply' ((hin.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).contDiffAt), hd]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hR.le _),
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) n)]
  ring

theorem schwartzPhysicalDilation_boundedRatio_jets (a R D : ℝ)
    (ha : 0 < a) (hR : 1 ≤ R) (hR2 : R ≤ 2) (_hD : 0 ≤ D)
    (ψ : 𝓢(E, ℂ)) (N : ℕ)
    (hjet : ∀ n ≤ N, ∀ x : E, (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n ψ x‖ ≤ D)
    (n : ℕ) (hn : n ≤ N) (x : E) :
    (1 + ‖x‖) ^ N *
      ‖iteratedFDeriv ℝ n (schwartzPhysicalDilation a R (by linarith) ψ) x‖ ≤
        2 ^ N * D := by
  have hRp : 0 < R := by linarith
  have hc : R ^ (-2 * a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
  have hi : (R⁻¹) ^ n ≤ 1 := pow_le_one₀ (by positivity)
    ((inv_le_one₀ hRp).mpr hR)
  have hderiv : ‖iteratedFDeriv ℝ n (schwartzPhysicalDilation a R hRp ψ) x‖ ≤
      ‖iteratedFDeriv ℝ n ψ (R⁻¹ • x)‖ := by
    rw [schwartzPhysicalDilation_jet_norm]
    have hfac : R ^ (-2 * a) * (R⁻¹) ^ n ≤ 1 := by
      exact (mul_le_mul hc hi (by positivity) (by norm_num)).trans_eq (one_mul _)
    exact mul_le_of_le_one_left (norm_nonneg _) hfac
  have hnorm : ‖x‖ = R * ‖R⁻¹ • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRp),
      ← mul_assoc, mul_inv_cancel₀ hRp.ne', one_mul]
  have hweight : (1 + ‖x‖) ^ N ≤ 2 ^ N * (1 + ‖R⁻¹ • x‖) ^ N := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [hnorm]
    nlinarith [norm_nonneg (R⁻¹ • x)]
  calc
    _ ≤ (2 ^ N * (1 + ‖R⁻¹ • x‖) ^ N) * ‖iteratedFDeriv ℝ n ψ (R⁻¹ • x)‖ :=
      mul_le_mul hweight hderiv (norm_nonneg _) (by positivity)
    _ = 2 ^ N * ((1 + ‖R⁻¹ • x‖) ^ N * ‖iteratedFDeriv ℝ n ψ (R⁻¹ • x)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hjet n hn _) (by positivity)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzDyadicCutoff
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.smoothFrequencyCutoff_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite physical dyadic assembly of a cutoff profile -/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousAnnulusCutoff_zero_core (y : E) (hy : ‖y‖ ≤ 1 / 2) :
    homogeneousAnnulusCutoff y = 0 := by
  have hh : ‖(1 / 2 : ℝ) • y‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    norm_num
    linarith [norm_nonneg y]
  rw [homogeneousAnnulusCutoff_apply, homogeneousCoreCutoff_one _ hh,
    homogeneousCoreCutoff_one _ hy, sub_self]

theorem homogeneousAnnulusCutoff_partial_sum (N : ℕ) (y : E) :
    ∑ j ∈ Finset.range N, homogeneousAnnulusCutoff (((2 : ℝ) ^ j)⁻¹ • y) =
      homogeneousCoreCutoff (((2 : ℝ) ^ N)⁻¹ • y) - homogeneousCoreCutoff y := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, homogeneousAnnulusCutoff_apply]
    have he : (1 / 2 : ℝ) • (((2 : ℝ) ^ N)⁻¹ • y) = ((2 : ℝ) ^ (N + 1))⁻¹ • y := by
      rw [smul_smul, pow_succ, mul_inv_rev]
      norm_num
    rw [he]
    ring

theorem cutoffProfileAnnulus_zero_of_large_radius (a R L : ℝ)
    (hL : 0 < L) (hRL : 2 * L ≤ R)
    (χ : 𝓢(E, ℂ)) (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    schwartzPhysicalDilation a R (by linarith)
      (cutoffProfileAnnulus a R L χ homogeneousAnnulusCutoff
        homogeneousAnnulusCutoff_hasCompactSupport Q hQ) = 0 := by
  have hRp : 0 < R := by linarith
  ext y
  rw [cutoffProfileAnnulus_physical a R L hRp hL]
  by_cases hy : L ≤ ‖y‖
  · have hz : χ (L⁻¹ • y) = 0 := by
      apply hχzero
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
      exact (one_le_inv_mul₀ hL).mpr hy
    simp [hz]
  · have hn : ‖R⁻¹ • y‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRp)]
      apply (inv_mul_le_iff₀ hRp).mpr
      linarith [lt_of_not_ge hy]
    simp [homogeneousAnnulusCutoff_zero_core _ hn]

theorem cutoffProfileSchwartz_dyadic_assembly (a L : ℝ) (hL : 0 < L)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (N : ℕ) (hN : 2 * L ≤ (2 : ℝ) ^ N) :
    cutoffProfileSchwartz L hL χ hχ Q hQ =
      schwartzScaledCutoff L⁻¹ χ (profileCoreSchwartz Q hQ)
        (profileCoreSchwartz_hasCompactSupport Q hQ) +
      ∑ j ∈ Finset.range N, schwartzPhysicalDilation a ((2 : ℝ) ^ j) (by positivity)
        (cutoffProfileAnnulus a ((2 : ℝ) ^ j) L χ homogeneousAnnulusCutoff
          homogeneousAnnulusCutoff_hasCompactSupport Q hQ) := by
  ext y
  simp only [cutoffProfileSchwartz_apply, add_apply, schwartzScaledCutoff_apply,
    profileCoreSchwartz_apply, sum_apply]
  simp_rw [cutoffProfileAnnulus_physical a ((2 : ℝ) ^ _) L (by positivity) hL]
  rw [← Finset.sum_mul, ← Finset.sum_mul, homogeneousAnnulusCutoff_partial_sum]
  by_cases hy : L ≤ ‖y‖
  · have hz : χ (L⁻¹ • y) = 0 := by
      apply hχzero
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
      exact (one_le_inv_mul₀ hL).mpr hy
    simp [hz]
  · have hn : ‖((2 : ℝ) ^ N)⁻¹ • y‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
      apply (inv_mul_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ N)).mpr
      linarith [lt_of_not_ge hy]
    rw [homogeneousCoreCutoff_one _ hn]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzOuterAnnulusSampling
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothDerivative_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The outer annulus in the uniform cutoff estimate

The radius-R annulus with L ≤ R ≤ 2L is reduced to a bounded dilation at
effective period one.  This covers the final annulus in a dyadic decomposition.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem exists_outerSchwartzDilation_sampling_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (ψ : 𝓢(E, ℂ)) (D : ℝ), 0 ≤ D →
      (∀ n ≤ N, ∀ x : E, (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ n ψ x‖ ≤ D) →
      ∀ (L R : ℝ) (hL : 1 ≤ L) (hLR : L ≤ R), R ≤ 2 * L →
        ‖schwartzTorusSample a k L ha1 hk hL (radianFourierKernel
          (schwartzPhysicalDilation a R (by linarith) ψ))‖ ≤ C * D * L ^ (-a) := by
  obtain ⟨N, C, hC, hb⟩ := exists_schwartzTorusSample_physicalJet_bound a k ha1 hk
  refine ⟨N, C * 2 ^ N, mul_nonneg hC (by positivity), ?_⟩
  intro ψ D hD hjet L R hL hLR hR2L
  have hLp : 0 < L := by linarith
  have hRp : 0 < R := by linarith
  let σ := R / L
  have hσ : 1 ≤ σ := (le_div_iff₀ hLp).mpr (by simpa using hLR)
  have hσp : 0 < σ := by linarith
  have hσ2 : σ ≤ 2 := (div_le_iff₀ hLp).mpr hR2L
  let φ := schwartzPhysicalDilation a σ hσp ψ
  have hφ : ‖schwartzTorusSample a k 1 ha1 hk le_rfl (radianFourierKernel φ)‖ ≤
      C * (2 ^ N * D) :=
    hb φ (2 ^ N * D) (by positivity)
      (fun n hn x => schwartzPhysicalDilation_boundedRatio_jets a σ D ha hσ hσ2 hD
        ψ N hjet n hn x) 1 le_rfl
  have he : schwartzPhysicalDilation a R hRp ψ =
      schwartzPhysicalDilation a L hLp φ := by
    dsimp only [φ]
    rw [schwartzPhysicalDilation_comp]
    have hRσ : L * σ = R := by dsimp [σ]; field_simp
    simp only [hRσ]
  rw [he, radianFourierKernel_schwartzPhysicalDilation]
  have hs := schwartzTorusSample_homogeneousDilation_norm_le a k L L ha ha1 hk hL le_rfl
    (radianFourierKernel φ)
  simp only [div_self hLp.ne'] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_left hφ (Real.rpow_nonneg hLp.le _)).trans_eq
    (by ring))

theorem cutoffProfileAnnulus_outer_rescale (a R L : ℝ) (χ κ : 𝓢(E, ℂ))
    (hκ : HasCompactSupport (κ : E → ℂ)) (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) :
    cutoffProfileAnnulus a R L χ κ hκ Q hQ =
      schwartzScaledCutoff (R / (2 * L)) (schwartzDoubleScale χ)
        (homogeneousAnnulusPiece a R κ hκ Q hQ)
        (hκ.mul_right (f' := normalizedPhysicalProfile a R Q)) := by
  ext x
  change homogeneousAnnulusPiece a R κ hκ Q hQ x * χ ((R / L) • x) =
    homogeneousAnnulusPiece a R κ hκ Q hQ x *
      schwartzDoubleScale χ ((R / (2 * L)) • x)
  rw [schwartzDoubleScale_apply, smul_smul]
  have he : (2 : ℝ) * (R / (2 * L)) = R / L := by ring
  rw [he]

theorem exists_outerCutoffAnnulus_sampling_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ κ : 𝓢(E, ℂ)) (hκ : HasCompactSupport (κ : E → ℂ))
    (hκann : ∀ x ∈ tsupport (κ : E → ℂ), (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
      (D : ℝ), 0 ≤ D →
      (∀ n ≤ N, ∀ y : E, y ≠ 0 →
        ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) →
      ∀ (L R : ℝ) (hL : 1 ≤ L) (hLR : L ≤ R), R ≤ 2 * L →
        ‖schwartzTorusSample a k L ha1 hk hL (radianFourierKernel
          (schwartzPhysicalDilation a R (by linarith)
            (cutoffProfileAnnulus a R L χ κ hκ Q hQ)))‖ ≤ C * D * L ^ (-a) := by
  obtain ⟨N, C, hC, hb⟩ := exists_outerSchwartzDilation_sampling_bound a k ha ha1 hk
  let B := schwartzCutoffJetConstant (schwartzDoubleScale χ) N
  let A := homogeneousAnnulusJetConstant a κ N
  have hB : 0 ≤ B := schwartzCutoffJetConstant_nonneg _ _
  have hA : 0 ≤ A := homogeneousAnnulusJetConstant_nonneg _ _ _
  refine ⟨N, C * B * A, mul_nonneg (mul_nonneg hC hB) hA, ?_⟩
  intro Q hQ D hD hsymbol L R hL hLR hR2L
  have hLp : 0 < L := by linarith
  have hRp : 0 < R := by linarith
  have hδp : 0 < R / (2 * L) := by positivity
  have hδ1 : R / (2 * L) ≤ 1 := (div_le_one (by positivity)).mpr hR2L
  have hjet : ∀ n ≤ N, ∀ x : E, (1 + ‖x‖) ^ N *
      ‖iteratedFDeriv ℝ n (cutoffProfileAnnulus a R L χ κ hκ Q hQ) x‖ ≤ B * (A * D) := by
    intro n hn x
    rw [cutoffProfileAnnulus_outer_rescale]
    exact schwartzScaledCutoff_jet_bound (R / (2 * L)) (A * D) hδp hδ1
      (mul_nonneg hA hD) (schwartzDoubleScale χ)
      (homogeneousAnnulusPiece a R κ hκ Q hQ)
      (hκ.mul_right (f' := normalizedPhysicalProfile a R Q)) N
      (fun n hn x => homogeneousAnnulusPiece_jet_bound a R D ha hRp hD κ hκ hκann
        Q hQ N hsymbol n hn x) n hn x
  exact (hb (cutoffProfileAnnulus a R L χ κ hκ Q hQ) (B * (A * D))
    (mul_nonneg hB (mul_nonneg hA hD)) hjet L R hL hLR hR2L).trans_eq (by ring)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzProfileSampling
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothDerivative_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform expanding-torus bound for the entire cutoff profile

Only finitely many symbol derivatives are required.  The proof includes the
compact core, all inner dyadic annuli, and the final outer annulus.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

private theorem outer_annulus_decay (a L R : ℝ) (ha : 0 < a)
    (hL : 0 < L) (hR : 0 < R) (hR2 : R ≤ 2 * L) :
    L ^ (-a) ≤ 2 ^ a * R ^ (-a) := by
  have hp : (R / L) ^ a ≤ (2 : ℝ) ^ a :=
    Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hL).mpr hR2) ha.le
  have he : (R / L) ^ a * R ^ (-a) = L ^ (-a) := by
    rw [Real.div_rpow hR.le hL.le, Real.rpow_neg hR.le, Real.rpow_neg hL.le]
    field_simp
  calc
    _ = (R / L) ^ a * R ^ (-a) := he.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hR.le _)

theorem exists_cutoffProfile_sampling_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0) :
    ∃ N : ℕ, ∀ (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (D : ℝ), 0 ≤ D →
      (∀ n ≤ N, ∀ y : E, y ≠ 0 →
        ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L),
        ‖schwartzTorusSample a k L ha1 hk hL (radianFourierKernel
          (cutoffProfileSchwartz L (by linarith) χ hχ Q hQ))‖ ≤ C := by
  obtain ⟨N₁, C₁, hC₁, hb₁⟩ := exists_cutoffProfileAnnulus_sampling_bound a k ha ha1 hk
    χ homogeneousAnnulusCutoff homogeneousAnnulusCutoff_hasCompactSupport
    homogeneousAnnulusCutoff_support
  obtain ⟨N₂, C₂, hC₂, hb₂⟩ := exists_outerCutoffAnnulus_sampling_bound a k ha ha1 hk
    χ homogeneousAnnulusCutoff homogeneousAnnulusCutoff_hasCompactSupport
    homogeneousAnnulusCutoff_support
  refine ⟨max N₁ N₂, ?_⟩
  intro Q hQ D hD hsymbol
  obtain ⟨C₀, hC₀, hcore⟩ := exists_schwartzCore_sampling_bound a k ha1 hk χ
    (profileCoreSchwartz Q hQ) (profileCoreSchwartz_hasCompactSupport Q hQ)
  let B := max C₁ (2 ^ a * C₂)
  have hB : 0 ≤ B := hC₁.trans (le_max_left _ _)
  have hr : ‖(2 ^ (-a) : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hden : 0 < 1 - (2 ^ (-a) : ℝ) := by
    have := lt_of_le_of_lt (le_abs_self (2 ^ (-a) : ℝ))
      (show |(2 ^ (-a) : ℝ)| < 1 by simpa only [Real.norm_eq_abs] using hr)
    linarith
  refine ⟨C₀ + B * D / (1 - 2 ^ (-a)), add_nonneg hC₀ (by positivity), ?_⟩
  intro L hL
  have hLp : 0 < L := by linarith
  let P := physicalSchwartzTorusSamplingLinear a k L ha1 hk hL
  let ψ : ℕ → 𝓢(E, ℂ) := fun j =>
    schwartzPhysicalDilation a ((2 : ℝ) ^ j) (by positivity)
      (cutoffProfileAnnulus a ((2 : ℝ) ^ j) L χ homogeneousAnnulusCutoff
        homogeneousAnnulusCutoff_hasCompactSupport Q hQ)
  have hψ (j : ℕ) : ‖P (ψ j)‖ ≤ (B * D) * (2 ^ (-a) : ℝ) ^ j := by
    have hRp : 0 < (2 : ℝ) ^ j := by positivity
    have hR : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have he : ((2 : ℝ) ^ j) ^ (-a) = (2 ^ (-a) : ℝ) ^ j :=
      (Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
    by_cases hRL : (2 : ℝ) ^ j ≤ L
    · have h := hb₁ Q hQ D hD
        (fun n hn => hsymbol n (hn.trans (le_max_left _ _))) ((2 : ℝ) ^ j) L hR hRL
      change ‖P (ψ j)‖ ≤ C₁ * D * ((2 : ℝ) ^ j) ^ (-a) at h
      exact h.trans (by rw [he]; gcongr; exact le_max_left _ _)
    · by_cases hR2 : (2 : ℝ) ^ j ≤ 2 * L
      · have h := hb₂ Q hQ D hD
          (fun n hn => hsymbol n (hn.trans (le_max_right _ _))) L ((2 : ℝ) ^ j) hL
            (le_of_lt (lt_of_not_ge hRL)) hR2
        change ‖P (ψ j)‖ ≤ C₂ * D * L ^ (-a) at h
        calc
          _ ≤ C₂ * D * L ^ (-a) := h
          _ ≤ C₂ * D * (2 ^ a * ((2 : ℝ) ^ j) ^ (-a)) :=
            mul_le_mul_of_nonneg_left (outer_annulus_decay a L ((2 : ℝ) ^ j) ha hLp hRp hR2)
              (mul_nonneg hC₂ hD)
          _ = (2 ^ a * C₂) * D * ((2 : ℝ) ^ j) ^ (-a) := by ring
          _ ≤ B * D * ((2 : ℝ) ^ j) ^ (-a) := by gcongr; exact le_max_right _ _
          _ = _ := by rw [he]
      · have hz : ψ j = 0 := cutoffProfileAnnulus_zero_of_large_radius a ((2 : ℝ) ^ j) L
          hLp (le_of_lt (lt_of_not_ge hR2)) χ hχzero Q hQ
        rw [hz, map_zero, norm_zero]
        positivity
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (2 * L) (by norm_num : (1 : ℝ) < 2)
  have hs : ‖P (∑ j ∈ Finset.range J, ψ j)‖ ≤ B * D / (1 - 2 ^ (-a)) := by
    rw [map_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range J, ‖P (ψ j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range J, (B * D) * (2 ^ (-a) : ℝ) ^ j :=
        Finset.sum_le_sum (fun j _ => hψ j)
      _ ≤ ∑' j : ℕ, (B * D) * (2 ^ (-a) : ℝ) ^ j :=
        ((summable_geometric_of_norm_lt_one hr).mul_left (B * D)).sum_le_tsum _
          (fun j _ => by positivity)
      _ = _ := by rw [((hasSum_geometric_of_norm_lt_one hr).mul_left (B * D)).tsum_eq]; rfl
  rw [cutoffProfileSchwartz_dyadic_assembly a L hLp χ hχ hχzero Q hQ J hJ.le]
  change ‖P (_ + ∑ j ∈ Finset.range J, ψ j)‖ ≤ _
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (hcore L hL) hs)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffAnnulusUniform
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform norm bounds for every annulus of the physical cutoff profile -/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem cutoffOuterAnnulus_decay (a L R : ℝ) (ha : 0 < a)
    (hL : 0 < L) (hR : 0 < R) (hR2 : R ≤ 2 * L) :
    L ^ (-a) ≤ 2 ^ a * R ^ (-a) := by
  have hp : (R / L) ^ a ≤ (2 : ℝ) ^ a :=
    Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hL).mpr hR2) ha.le
  have he : (R / L) ^ a * R ^ (-a) = L ^ (-a) := by
    rw [Real.div_rpow hR.le hL.le, Real.rpow_neg hR.le, Real.rpow_neg hL.le]
    field_simp
  exact he.symm.trans_le (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hR.le _))

theorem exists_cutoffAnnulus_uniform_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
      (D : ℝ), 0 ≤ D →
      (∀ n ≤ N, ∀ y : E, y ≠ 0 →
        ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) →
      ∀ (L R : ℝ) (hL : 1 ≤ L) (hR : 1 ≤ R),
        ‖schwartzTorusSample a k L ha1 hk hL (radianFourierKernel
          (schwartzPhysicalDilation a R (by linarith)
            (cutoffProfileAnnulus a R L χ homogeneousAnnulusCutoff
              homogeneousAnnulusCutoff_hasCompactSupport Q hQ)))‖ ≤ C * D * R ^ (-a) := by
  obtain ⟨N₁, C₁, hC₁, hb₁⟩ := exists_cutoffProfileAnnulus_sampling_bound a k ha ha1 hk
    χ homogeneousAnnulusCutoff homogeneousAnnulusCutoff_hasCompactSupport homogeneousAnnulusCutoff_support
  obtain ⟨N₂, C₂, hC₂, hb₂⟩ := exists_outerCutoffAnnulus_sampling_bound a k ha ha1 hk
    χ homogeneousAnnulusCutoff homogeneousAnnulusCutoff_hasCompactSupport homogeneousAnnulusCutoff_support
  let C := max C₁ (2 ^ a * C₂)
  have hC : 0 ≤ C := hC₁.trans (le_max_left _ _)
  refine ⟨max N₁ N₂, C, hC, ?_⟩
  intro Q hQ D hD hsymbol L R hL hR
  by_cases hRL : R ≤ L
  · exact (hb₁ Q hQ D hD (fun n hn => hsymbol n (hn.trans (le_max_left _ _)))
      R L hR hRL).trans (by gcongr; exact le_max_left _ _)
  · by_cases hR2 : R ≤ 2 * L
    · have h := hb₂ Q hQ D hD (fun n hn => hsymbol n (hn.trans (le_max_right _ _)))
        L R hL (le_of_lt (lt_of_not_ge hRL)) hR2
      calc
        _ ≤ C₂ * D * L ^ (-a) := h
        _ ≤ C₂ * D * (2 ^ a * R ^ (-a)) := mul_le_mul_of_nonneg_left
          (cutoffOuterAnnulus_decay a L R ha (by linarith) (by linarith) hR2) (mul_nonneg hC₂ hD)
        _ = (2 ^ a * C₂) * D * R ^ (-a) := by ring
        _ ≤ C * D * R ^ (-a) := by gcongr; exact le_max_right _ _
    · rw [cutoffProfileAnnulus_zero_of_large_radius a R L (by linarith)
        (le_of_lt (lt_of_not_ge hR2)) χ hχzero Q hQ]
      change ‖(physicalSchwartzTorusSamplingLinear a k L ha1 hk hL) 0‖ ≤ _
      rw [map_zero, norm_zero]
      positivity

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffPointwiseBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSmoothDerivative_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A scale- and derivative-order independent bound for a sampled cutoff -/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "T" => UnitAddTorus (Fin 12)

theorem norm_tsum_le_of_disjoint {ι : Type*} (u : ι → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hu : ∀ i, ‖u i‖ ≤ M) (hd : ∀ i j, i ≠ j → u i = 0 ∨ u j = 0) :
    ‖∑' i, u i‖ ≤ M := by
  classical
  by_cases h : ∃ i, u i ≠ 0
  · obtain ⟨i, hi⟩ := h
    have hz (j : ι) (hji : j ≠ i) : u j = 0 := (hd j i hji).resolve_right hi
    rw [tsum_eq_single i hz]
    exact hu i
  · have hz : ∀ i, u i = 0 := by simpa only [not_exists, not_not] using h
    simpa only [hz, tsum_zero, norm_zero] using hM

theorem sampledCutoff_pointwise_bound (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (M : ℝ) (hM : 0 ≤ M)
    (hQB : ∀ y : E, ‖Q y‖ ≤ M) (x : T) :
    ‖expandingUnitTorusFunction a k L
      (schwartzTorusSample a k L ha1 hk hL (radianFourierKernel
        (cutoffProfileSchwartz L (by linarith) χ hχ Q hQ))) x‖ ≤
      SchwartzMap.seminorm ℝ 0 0 χ * M := by
  let ψ := cutoffProfileSchwartz L (by linarith : 0 < L) χ hχ Q hQ
  have hψ (y : E) (hy : 2 * L < ‖y‖) : ψ y = 0 := by
    rw [cutoffProfileSchwartz_apply, hχzero, zero_mul]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
    apply (le_inv_mul_iff₀ (by linarith : 0 < L)).mpr
    linarith
  have hb (y : E) : ‖ψ y‖ ≤ SchwartzMap.seminorm ℝ 0 0 χ * M := by
    rw [cutoffProfileSchwartz_apply, norm_mul]
    exact mul_le_mul (SchwartzMap.norm_le_seminorm ℝ χ _) (hQB y) (norm_nonneg _) (by positivity)
  obtain ⟨y, rfl⟩ := unitTorusProjection_isOpenQuotientMap.surjective x
  rw [expandingUnitTorusFunction_projection a k L ha ha1 hk hL]
  have hy : (2 * Real.pi) • y = L⁻¹ • ((2 * Real.pi * L) • y) := by
    rw [smul_smul]
    congr 1
    field_simp
  rw [hy, schwartzTorusSample_physical a k L ha ha1 hk hL]
  exact norm_tsum_le_of_disjoint _ _ (by positivity) (fun n => hb _)
    (cutoff_periodization_disjoint L (by linarith) ψ hψ _)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffProfileTailAssembly
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact tail beyond a fixed compact core of the cutoff profile -/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem cutoffProfile_core_zero (R : ℝ) (hR : 0 < R)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (y : E) (hy : R ≤ ‖y‖) :
    cutoffProfileSchwartz R hR homogeneousCoreCutoff homogeneousCoreCutoff_hasCompactSupport Q hQ y = 0 := by
  rw [cutoffProfileSchwartz_apply, homogeneousCoreCutoff_zero, zero_mul]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  exact (one_le_inv_mul₀ hR).mpr hy

theorem cutoffProfileSchwartz_tail_assembly (a L : ℝ) (hL : 0 < L)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (hχone : ∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (J M : ℕ)
    (hJM : J ≤ M) (hJ : 2 * (2 : ℝ) ^ J ≤ L) (hM : 2 * L ≤ (2 : ℝ) ^ M) :
    cutoffProfileSchwartz L hL χ hχ Q hQ -
        cutoffProfileSchwartz ((2 : ℝ) ^ J) (by positivity)
          homogeneousCoreCutoff homogeneousCoreCutoff_hasCompactSupport Q hQ =
      ∑ j ∈ Finset.Ico J M, schwartzPhysicalDilation a ((2 : ℝ) ^ j) (by positivity)
        (cutoffProfileAnnulus a ((2 : ℝ) ^ j) L χ homogeneousAnnulusCutoff
          homogeneousAnnulusCutoff_hasCompactSupport Q hQ) := by
  ext y
  simp only [sub_apply, cutoffProfileSchwartz_apply, sum_apply]
  simp_rw [cutoffProfileAnnulus_physical a ((2 : ℝ) ^ _) L (by positivity) hL]
  rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_Ico_eq_sub _ hJM,
    homogeneousAnnulusCutoff_partial_sum, homogeneousAnnulusCutoff_partial_sum]
  have hstart : homogeneousCoreCutoff (((2 : ℝ) ^ J)⁻¹ • y) * χ (L⁻¹ • y) =
      homogeneousCoreCutoff (((2 : ℝ) ^ J)⁻¹ • y) := by
    by_cases hy : (2 : ℝ) ^ J ≤ ‖y‖
    · have hz : homogeneousCoreCutoff (((2 : ℝ) ^ J)⁻¹ • y) = 0 := by
        apply homogeneousCoreCutoff_zero
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact (one_le_inv_mul₀ (by positivity : 0 < (2 : ℝ) ^ J)).mpr hy
      rw [hz, zero_mul]
    · have hz : χ (L⁻¹ • y) = 1 := by
        apply hχone
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
        apply (inv_mul_le_iff₀ hL).mpr
        linarith [lt_of_not_ge hy]
      rw [hz, mul_one]
  have hend : homogeneousCoreCutoff (((2 : ℝ) ^ M)⁻¹ • y) * χ (L⁻¹ • y) = χ (L⁻¹ • y) := by
    by_cases hy : L ≤ ‖y‖
    · have hz : χ (L⁻¹ • y) = 0 := by
        apply hχzero
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
        exact (one_le_inv_mul₀ hL).mpr hy
      rw [hz, mul_zero]
    · have hz : homogeneousCoreCutoff (((2 : ℝ) ^ M)⁻¹ • y) = 1 := by
        apply homogeneousCoreCutoff_one
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        apply (inv_mul_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ M)).mpr
        linarith [lt_of_not_ge hy]
      rw [hz, one_mul]
  calc
    χ (L⁻¹ • y) * Q y - homogeneousCoreCutoff (((2 : ℝ) ^ J)⁻¹ • y) * Q y =
        (homogeneousCoreCutoff (((2 : ℝ) ^ M)⁻¹ • y) * χ (L⁻¹ • y) -
          homogeneousCoreCutoff (((2 : ℝ) ^ J)⁻¹ • y) * χ (L⁻¹ • y)) * Q y := by
      rw [hstart, hend]
      ring
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffProfileTailBound
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingPhysicalBall_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSchwartzFilter_apply _root_.OAI.DefocusingNLS.expandingSmoothDerivative_apply _root_.OAI.DefocusingNLS.expandingSmoothHigh_apply _root_.OAI.DefocusingNLS.expandingSmoothLow_apply _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.homogeneousLocalizationCLM_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.smoothFrequencyCutoff_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Geometric decay of the actual sampled profile tail -/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem exists_cutoffProfile_tail_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (hχone : ∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
      (D : ℝ), 0 ≤ D →
      (∀ n ≤ N, ∀ y : E, y ≠ 0 →
        ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ))) →
      ∀ (J : ℕ) (L : ℝ) (hL : 1 ≤ L), 2 * (2 : ℝ) ^ J ≤ L →
        ‖schwartzTorusSample a k L ha1 hk hL (radianFourierKernel
            (cutoffProfileSchwartz L (by linarith) χ hχ Q hQ)) -
          schwartzTorusSample a k L ha1 hk hL (radianFourierKernel
            (cutoffProfileSchwartz ((2 : ℝ) ^ J) (by positivity)
              homogeneousCoreCutoff homogeneousCoreCutoff_hasCompactSupport Q hQ))‖ ≤
          C * D * (2 ^ (-a) : ℝ) ^ J := by
  obtain ⟨N, C, hC, hc⟩ := exists_cutoffAnnulus_uniform_bound a k ha ha1 hk χ hχzero
  let r : ℝ := 2 ^ (-a)
  have hr0 : 0 ≤ r := by dsimp [r] <;> positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hden : 0 < 1 - r := sub_pos.mpr hr1
  refine ⟨N, C / (1 - r), div_nonneg hC hden.le, ?_⟩
  intro Q hQ D hD hsymbol J L hL hJL
  obtain ⟨M₀, hM₀⟩ := pow_unbounded_of_one_lt (2 * L) (by norm_num : (1 : ℝ) < 2)
  let M := max J M₀
  have hJM : J ≤ M := le_max_left _ _
  have hM : 2 * L ≤ (2 : ℝ) ^ M := hM₀.le.trans
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (le_max_right J M₀))
  let P := physicalSchwartzTorusSamplingLinear a k L ha1 hk hL
  let ψ := fun j => schwartzPhysicalDilation a ((2 : ℝ) ^ j) (by positivity)
    (cutoffProfileAnnulus a ((2 : ℝ) ^ j) L χ homogeneousAnnulusCutoff
      homogeneousAnnulusCutoff_hasCompactSupport Q hQ)
  have hb (j : ℕ) : ‖P (ψ j)‖ ≤ (C * D) * r ^ j := by
    have h := hc Q hQ D hD hsymbol L ((2 : ℝ) ^ j) hL (one_le_pow₀ (by norm_num))
    have he : ((2 : ℝ) ^ j) ^ (-a) = r ^ j :=
      (Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
    simpa only [P, ψ, physicalSchwartzTorusSamplingLinear_apply, he] using h
  change ‖P _ - P _‖ ≤ _
  rw [← map_sub, cutoffProfileSchwartz_tail_assembly a L (by linarith) χ hχ hχzero hχone Q hQ J M hJM hJL hM,
    map_sum]
  calc
    _ ≤ ∑ j ∈ Finset.Ico J M, ‖P (ψ j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Ico J M, (C * D) * r ^ j := Finset.sum_le_sum (fun j _ => hb j)
    _ = (C * D) * ∑ j ∈ Finset.Ico J M, r ^ j := (Finset.mul_sum _ _ _).symm
    _ ≤ (C * D) * (r ^ J / (1 - r)) :=
      mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hr0 hr1) (mul_nonneg hC hD)
    _ = C / (1 - r) * D * (2 ^ (-a) : ℝ) ^ J := by dsimp [r] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_CutoffProfileCompactApproximation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact approximation of the actual expanding cutoff profile -/

open Filter Topology
open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem cutoffProfile_compactApproximation (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (hχone : ∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1)
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q)
    (hsymbol : ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ n ≤ N, ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ n Q y‖ ≤ D * ‖y‖ ^ (-2 * a - (n : ℝ)))
    (L : ℕ → ℝ) (hL : ∀ n, 1 ≤ L n) (hLinf : Tendsto L atTop atTop) :
    ExpandingCompactApproximation a k ha1 hk L hL (fun n =>
      schwartzTorusSample a k (L n) ha1 hk (hL n) (radianFourierKernel
        (cutoffProfileSchwartz (L n) (by linarith [hL n]) χ hχ Q hQ))) := by
  obtain ⟨N, C, hC, hc⟩ := exists_cutoffProfile_tail_bound a k ha ha1 hk χ hχ hχzero hχone
  obtain ⟨D, hD, hd⟩ := hsymbol N
  have hr0 : 0 ≤ (2 ^ (-a) : ℝ) := by positivity
  have hr1 : (2 ^ (-a) : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ht : Tendsto (fun J : ℕ => C * D * (2 ^ (-a) : ℝ) ^ J) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (C * D)
  intro δ hδ
  obtain ⟨J, hJ⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  refine ⟨(2 : ℝ) ^ J,
    cutoffProfileSchwartz ((2 : ℝ) ^ J) (by positivity)
      homogeneousCoreCutoff homogeneousCoreCutoff_hasCompactSupport Q hQ, ?_, ?_⟩
  · intro y hy
    exact cutoffProfile_core_zero _ _ Q hQ y hy.le
  · filter_upwards [hLinf.eventually (eventually_ge_atTop (2 * (2 : ℝ) ^ J))] with n hn
    exact (hc Q hQ D hD hd J (L n) (hL n) hn).trans_lt hJ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_FiniteGeneratorNoJordan
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exclusion of length-two Jordan chains makes the eigenspaces span. -/

namespace DefocusingNLS

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem generator_maxGenEigenspace_eq (G : Module.End ℂ V)
    (hJ : ∀ (lam : ℂ) (v w : V), w ≠ 0 → G w=lam • w → G v ≠ lam • v+w)
    (lam : ℂ) : G.maxGenEigenspace lam=G.eigenspace lam := by
  apply le_antisymm
  · intro x hx
    obtain ⟨k,hk⟩ := (Module.End.mem_maxGenEigenspace G lam x).mp hx
    have hpow : ∀ (k : ℕ) (x : V), ((G-lam • (1 : Module.End ℂ V))^k) x=0 → (G-lam • (1 : Module.End ℂ V)) x=0 := by
      intro k
      induction k with
      | zero =>
          intro x hx
          simpa only [pow_zero,Module.End.one_apply,map_zero] using congrArg (fun y : V => (G-lam • (1 : Module.End ℂ V)) y) hx
      | succ k ih =>
          intro x hx
          have hh : (G-lam • (1 : Module.End ℂ V)) ((G-lam • (1 : Module.End ℂ V)) x)=0 := by
            apply ih
            simpa only [pow_succ,Module.End.mul_apply] using hx
          by_contra hn
          have he : G ((G-lam • (1 : Module.End ℂ V)) x)=lam • ((G-lam • (1 : Module.End ℂ V)) x) := by
            simpa only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
              sub_eq_zero] using hh
          apply hJ lam x ((G-lam • (1 : Module.End ℂ V)) x) hn he
          simp only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply]
          abel
    rw [Module.End.mem_eigenspace_iff]
    simpa only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
      sub_eq_zero] using hpow k x hk
  · exact G.eigenspace_le_maxGenEigenspace

theorem generator_eigenspaces_span [FiniteDimensional ℂ V] (G : Module.End ℂ V)
    (hJ : ∀ (lam : ℂ) (v w : V), w ≠ 0 → G w=lam • w → G v ≠ lam • v+w) :
    (⨆ lam : ℂ, G.eigenspace lam)=⊤ := by
  simpa only [generator_maxGenEigenspace_eq G hJ] using G.iSup_maxGenEigenspace_eq_top

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorPressureIdentity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact weighted pressure in terms of the outgoing canonical amplitude. -/

namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_exterior_pressure (n : ℕ) (z : ProfileMatchingBall)
    (r : ℝ) (hr : innerBoundaryRadius < r) :
    let m := n+radialInnerShootingThreshold
    let Z := radialExteriorCanonical (radialShootingNu m z) m (radialShootingM z)
      (Real.log innerBoundaryRadius)
    r^2*(‖radialMatchedProfile n z r‖^(2*m)/radialShootingA n)=
      2*(m : ℝ)*‖(Z (Real.log r)).1‖^(2*m) := by
  intro m Z
  have hrp : 0 < r := lt_trans (by linarith [innerBoundaryRadius_bounds.1]) hr
  have hmp : 0 < m := radialShootingInner_power_pos n (profileMatchingParameter z)
  have hν : radialShootingNu m z=
      -1/(m : ℂ)+2*Complex.I*(radialShootingB (profileMatchingParameter z) : ℂ) := by
    unfold radialShootingNu radialShootingQ
    ring
  have he : ‖radialMatchedProfile n z r‖^(2*m)=
      (1/r^2)*‖(Z (Real.log r)).1‖^(2*m) := by
    simp only [radialMatchedProfile,ite_eq_right hr.not_ge,radialShootingExteriorProfile,
      radialPhysicalExterior,norm_mul,mul_pow]
    rw [hν,radialPhysicalFactor_norm_power m hmp _ r hrp]
    simp only [Z,hν,m]
  rw [he]
  unfold radialShootingA
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmp.ne'
  change r^2*((1/r^2)*‖(Z (Real.log r)).1‖^(2*m)/(1/(2*(m : ℝ))))=_
  field_simp [hrp.ne',hm0]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedSymbol
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Full physical symbol bounds and homogeneous-space membership for the matched profile. -/

open Set Filter
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radialMatchedCartesian_homogeneous (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (k : ℝ)
    (ha : 0 < radialShootingA n) (ha1 : radialShootingA n < 1) (hk : 8 < k) :
    ∃ q : HomogeneousY (radialShootingA n) k, ∀ y : E,
      homogeneousPhysicalCLM (radialShootingA n) k ha ha1 hk q y = radialMatchedCartesian n z y := by
  apply exists_homogeneous_of_symbol_decay_at_infinity _ k ha ha1 hk _
    (radialMatchedCartesian_contDiff n z hX hz)
  intro j
  obtain ⟨D,_hD,hb⟩ := radialMatchedCartesian_symbol n z hX hz j
  exact ⟨D,hb⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedProfileBounds
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The constructed profile supplies the concrete uniform cutoff and residual bounds. -/

open Set
open scoped ContDiff SchwartzMap
namespace DefocusingNLS
open ProfileCertificate

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radialMatchedCartesian_global_symbol (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ j (radialMatchedCartesian n z) y‖ ≤
        D*‖y‖^(-2*radialShootingA n-(j : ℝ)) := by
  obtain ⟨D,hD,hb⟩ := radialMatchedCartesian_symbol n z hX hz j
  have hQ := radialMatchedCartesian_contDiff n z hX hz
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    ((hQ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : (j : ℕ∞ω) ≤ ∞)).continuous_iteratedFDeriv'.continuousOn)
  refine ⟨max C D,hD.trans (le_max_right _ _),?_⟩
  intro y hy
  by_cases hlarge : 1 ≤ ‖y‖
  · exact (hb y hlarge).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · have hsmall : ‖y‖ ≤ 1 := (lt_of_not_ge hlarge).le
    have hcore : ‖iteratedFDeriv ℝ j (radialMatchedCartesian n z) y‖ ≤ max C D :=
      (hC y (by simpa only [Metric.mem_closedBall,dist_zero_right] using hsmall)).trans
        (le_max_left _ _)
    have hneg : -2*radialShootingA n-(j : ℝ) ≤ 0 := by
      have ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      linarith
    have hp : 1 ≤ ‖y‖^(-2*radialShootingA n-(j : ℝ)) := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hy) hsmall hneg
    exact hcore.trans (le_mul_of_one_le_right (hD.trans (le_max_right _ _)) hp)

theorem radialMatchedCartesian_finite_symbol (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j ≤ N, ∀ y : E, y ≠ 0 →
      ‖iteratedFDeriv ℝ j (radialMatchedCartesian n z) y‖ ≤
        D*‖y‖^(-2*radialShootingA n-(j : ℝ)) := by
  choose D hD hb using radialMatchedCartesian_global_symbol n z hX hz
  refine ⟨∑ j ∈ Finset.range (N+1), D j,Finset.sum_nonneg (fun j _ => hD j),?_⟩
  intro j hj y hy
  exact (hb j y hy).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun i _ => hD i) (Finset.mem_range.mpr (by omega)))
    (Real.rpow_nonneg (norm_nonneg _) _))

theorem radialMatchedCutoff_sampling_bound (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (k : ℝ) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y=0) :
    let ha1 := (radialShootingA_bounds n (profileMatchingParameter z)).2
    let hQ := radialMatchedCartesian_contDiff n z hX hz
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L),
      ‖schwartzTorusSample (radialShootingA n) k L ha1 hk hL (radianFourierKernel
        (cutoffProfileSchwartz L (by linarith) χ hχ (radialMatchedCartesian n z) hQ))‖ ≤ C := by
  intro ha1 hQ
  have ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
  obtain ⟨N,hN⟩ := exists_cutoffProfile_sampling_bound (radialShootingA n) k ha ha1 hk χ hχ hχzero
  obtain ⟨D,hD,hb⟩ := radialMatchedCartesian_finite_symbol n z hX hz N
  exact hN _ hQ D hD hb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedCutoffCompact
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Compact coefficient approximation for the constructed matched profile -/

open Filter Topology
open scoped SchwartzMap ContDiff

namespace DefocusingNLS
open ProfileCertificate

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radialMatchedCutoff_compactApproximation (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0) (k : ℝ) (hk : 8 < k)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0)
    (hχone : ∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1)
    (L : ℕ → ℝ) (hL : ∀ j, 1 ≤ L j) (hLinf : Tendsto L atTop atTop) :
    let ha1 := (radialShootingA_bounds n (profileMatchingParameter z)).2
    let hQ := radialMatchedCartesian_contDiff n z hX hz
    ExpandingCompactApproximation (radialShootingA n) k ha1 hk L hL (fun j =>
      schwartzTorusSample (radialShootingA n) k (L j) ha1 hk (hL j) (radianFourierKernel
        (cutoffProfileSchwartz (L j) (by linarith [hL j]) χ hχ (radialMatchedCartesian n z) hQ))) := by
  intro ha1 hQ
  exact cutoffProfile_compactApproximation (radialShootingA n) k
    (radialShootingA_bounds n (profileMatchingParameter z)).1 ha1 hk χ hχ hχzero hχone
    (radialMatchedCartesian n z) hQ (radialMatchedCartesian_finite_symbol n z hX hz) L hL hLinf

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedCutoffPointwise
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The matched profile has one cutoff amplitude bound for every Sobolev order -/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS
open ProfileCertificate

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "T" => UnitAddTorus (Fin 12)

theorem radialMatchedCartesian_bounded (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : E, ‖radialMatchedCartesian n z y‖ ≤ M := by
  obtain ⟨M, hM, hb⟩ := radialMatchedEvenProfile_bounded n z hX hz
  refine ⟨M, hM, fun y => ?_⟩
  have he : radialMatchedEvenProfile n z ‖y‖ = radialMatchedCartesian n z y := by
    rw [radialMatchedEvenProfile_nonneg n z _ (norm_nonneg y)]
    rfl
  simpa only [he] using hb ‖y‖

theorem radialMatchedCutoff_pointwise_bound (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
      (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z = 0)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (hχzero : ∀ y : E, 1 ≤ ‖y‖ → χ y = 0) (m : ℕ) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ (k : ℝ) (hk : 8 < k) (L : ℝ) (hL : 1 ≤ L) (x : T),
      ‖expandingUnitTorusFunction (radialShootingA n) k L
        (schwartzTorusSample (radialShootingA n) k L
          (radialShootingA_bounds n (profileMatchingParameter z)).2 hk hL
          (radianFourierKernel (cutoffProfileSchwartz L (by linarith) χ hχ
            (radialMatchedCartesian n z) (radialMatchedCartesian_contDiff n z hX hz)))) x‖ ^ (2 * m) ≤ P := by
  obtain ⟨M, hM, hMb⟩ := radialMatchedCartesian_bounded n z hX hz
  refine ⟨(SchwartzMap.seminorm ℝ 0 0 χ * M) ^ (2 * m), by positivity, ?_⟩
  intro k hk L hL x
  apply pow_le_pow_left₀ (norm_nonneg _) _ (2 * m)
  exact sampledCutoff_pointwise_bound (radialShootingA n) k L
    (radialShootingA_bounds n (profileMatchingParameter z)).1
    (radialShootingA_bounds n (profileMatchingParameter z)).2 hk hL χ hχ hχzero
    (radialMatchedCartesian n z) (radialMatchedCartesian_contDiff n z hX hz) M hM hMb x

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedInnerAmplitude
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Inner pressure bounds and endpoint data for the actual matched amplitude. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedAmplitude_eq_inner (n : ℕ) (z : ProfileMatchingBall) (r : ℝ)
    (hr : r ∈ Icc 0 innerBoundaryRadius) :
    ‖radialMatchedProfile n z r‖=radialShootingInnerAmplitude n (profileMatchingParameter z) r := by
  rw [radialMatchedProfile,ite_eq_left hr.2]
  exact radialShootingInner_norm n (profileMatchingParameter z) r hr

theorem radialMatchedAmplitude_inner_bounds (n : ℕ) (z : ProfileMatchingBall)
    (r : ℝ) (hr : r ∈ Icc 0 innerBoundaryRadius) :
    ‖radialMatchedProfile n z r‖ ∈ Icc (999/1000 : ℝ) 1 ∧
      ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold)) ≤ (1/2 : ℝ) := by
  rw [radialMatchedAmplitude_eq_inner n z r hr]
  have hi := (radialShootingInnerAmplitude_spec n (profileMatchingParameter z)).2.2.2.2.1 r
    (by simpa only [radialShootingInnerData_R] using hr)
  rw [radialShootingInnerData_p] at hi
  simp only [Nat.add_sub_cancel] at hi
  refine ⟨⟨?_,hi.1.2⟩,hi.2⟩
  have hl := (radialShootingInnerData n (profileMatchingParameter z)).lo_lower
  linarith [hi.1.1]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformAnnulus
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Fixed upper and lower annulus bounds for the full compact outgoing family. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialShooting_uniform_annulus :
    ∃ κ ρ : ℝ, 0 < κ ∧ ρ < 1 ∧ ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      ∀ t : ℝ, Real.log innerBoundaryRadius ≤ t →
        κ ≤ ‖(radialExteriorCanonical (radialShootingNu n z) n (radialShootingM z)
          (Real.log innerBoundaryRadius) t).1‖ ∧
        ‖(radialExteriorCanonical (radialShootingNu n z) n (radialShootingM z)
          (Real.log innerBoundaryRadius) t).1‖ ≤ ρ := by
  classical
  by_contra h
  let ε : ℕ → ℝ := fun k => 1/((k : ℝ)+1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε] <;> positivity
  have hf (k N : ℕ) : ∃ n, N ≤ n ∧ ∃ z : ProfileMatchingBall, ∃ t : ℝ,
      Real.log innerBoundaryRadius ≤ t ∧
      ¬ (ε k ≤ ‖(radialExteriorCanonical (radialShootingNu n z) n (radialShootingM z)
          (Real.log innerBoundaryRadius) t).1‖ ∧
        ‖(radialExteriorCanonical (radialShootingNu n z) n (radialShootingM z)
          (Real.log innerBoundaryRadius) t).1‖ ≤ 1-ε k) := by
    by_contra hh
    apply h
    refine ⟨ε k,1-ε k,hε k,by linarith [hε k],eventually_atTop.mpr ⟨N,?_⟩⟩
    intro n hn z t ht
    by_contra hb
    exact hh ⟨n,hn,z,t,ht,hb⟩
  choose f hf z t ht hbad using hf
  let a : ℕ → ℕ := Nat.rec 0 (fun i b => f i b+1)
  let s : ℕ → ℕ := fun i => f i (a i)
  have hs : StrictMono s := strictMono_nat_of_lt_succ (fun i => by
    have hh := hf (i+1) (a (i+1))
    change f i (a i) < f (i+1) (a (i+1))
    have ha : a (i+1)=f i (a i)+1 := rfl
    exact (show f i (a i) < a (i+1) by rw [ha]; omega).trans_le hh)
  obtain ⟨z₀,σ,hσ,hz⟩ := CompactSpace.tendsto_subseq (fun i => z i (a i))
  have hν := radialShootingNu_subsequence_tendsto (s ∘ σ) (hs.comp hσ)
    (fun i => z (σ i) (a (σ i))) z₀ hz
  have hm := continuous_radialShootingM.continuousAt.tendsto.comp hz
  obtain ⟨δ,ρ,hδ,hδm,hsmall,hρ,hupper,hlower⟩ := radialShooting_free_annulus z₀
  have hconv := (radialExteriorCanonical_H_limit_subsequence (s ∘ σ) (hs.comp hσ)
    (fun i => radialShootingNu (s (σ i)) (z (σ i) (a (σ i))))
    (fun i => radialShootingM (z (σ i) (a (σ i))))
    (radialShootingQ z₀) (radialShootingM z₀) (by simp [radialShootingQ])
    hν hm δ ρ (Real.log innerBoundaryRadius) hδ hδm hsmall hρ hupper hlower).2
  have hεlim : Tendsto (fun i => ε (σ i)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
  have he1 := hεlim.eventually (gt_mem_nhds (show (0 : ℝ)<δ/2 by positivity))
  have he2 := hεlim.eventually (gt_mem_nhds (show (0 : ℝ)<1-ρ by linarith))
  have hu := (Metric.tendstoUniformlyOn_iff.mp hconv) (δ/2) (by positivity)
  obtain ⟨i,hi1,hi2,hiu⟩ := (he1.and (he2.and hu)).exists
  let ti := t (σ i) (a (σ i))
  let F := radialExteriorCanonical (radialShootingNu (s (σ i)) (z (σ i) (a (σ i))))
    (s (σ i)) (radialShootingM (z (σ i) (a (σ i)))) (Real.log innerBoundaryRadius) ti
  let F₀ := radialFreeSlowJet (radialShootingQ z₀) (radialShootingM z₀) ti
  have hti : Real.log innerBoundaryRadius ≤ ti := ht (σ i) (a (σ i))
  have hdist : dist F₀ F < δ/2 := hiu ti hti
  have hnorm : |‖F₀.1‖-‖F.1‖| ≤ dist F₀ F := by
    calc
      _ ≤ ‖F₀.1-F.1‖ := abs_norm_sub_norm_le _ _
      _ ≤ ‖F₀-F‖ := norm_fst_le (F₀-F)
      _ = dist F₀ F := (dist_eq_norm _ _).symm
  have hu0 := hupper ti hti
  have hl0 := hlower ti hti
  have hn := abs_le.mp hnorm
  apply hbad (σ i) (a (σ i))
  change ε (σ i) ≤ ‖F.1‖ ∧ ‖F.1‖ ≤ 1-ε (σ i)
  change ‖F₀.1‖+2*δ ≤ ρ at hu0
  change δ < ‖F₀.1‖ at hl0
  constructor <;> linarith [hn.1,hn.2]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialUniformExteriorPressure
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual exterior pressure is uniformly small after multiplication by r². -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatched_exterior_pressure_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall, ∀ r : ℝ, innerBoundaryRadius < r →
      r^2*(‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold))/
        radialShootingA n) < ε := by
  obtain ⟨κ,ρ,_hκ,hρ,hann⟩ := radialShooting_uniform_annulus
  let q := max ρ 0
  have hq : 0 ≤ q := le_max_right _ _
  have hq1 : q < 1 := max_lt hρ (by norm_num)
  have hq2 : q^2 < 1 := by nlinarith
  let N := fun n : ℕ => n+radialInnerShootingThreshold
  have hN : StrictMono N := fun _ _ hij => Nat.add_lt_add_right hij _
  have hdecay : Tendsto (fun n => 2*((N n : ℝ)*(q^2)^(N n))) atTop (nhds 0) := by
    simpa only [mul_zero,Function.comp_def] using
      ((tendsto_self_mul_const_pow_of_lt_one (sq_nonneg q) hq2).comp
        hN.tendsto_atTop).const_mul 2
  filter_upwards [hN.tendsto_atTop.eventually hann,
    hdecay.eventually (gt_mem_nhds hε)] with n hn he z r hr
  let Z := radialExteriorCanonical (radialShootingNu (N n) z) (N n) (radialShootingM z)
    (Real.log innerBoundaryRadius)
  have hrp : 0 < r := lt_trans (by linarith [innerBoundaryRadius_bounds.1]) hr
  have hF : ‖(Z (Real.log r)).1‖ ≤ q :=
    (hn z (Real.log r) (Real.log_le_log
      (by linarith [innerBoundaryRadius_bounds.1]) hr.le)).2.trans (le_max_left _ _)
  rw [radialMatched_exterior_pressure n z r hr]
  calc
    _ ≤ 2*(N n : ℝ)*q^(2*N n) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hF _) (by positivity)
    _ = 2*((N n : ℝ)*(q^2)^(N n)) := by rw [pow_mul]; ring
    _ < ε := he

theorem radialMatched_global_pressure_bound :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall, ∀ r : ℝ, 0 ≤ r →
      ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold)) ≤ 1 := by
  filter_upwards [radialMatched_exterior_pressure_small 1 (by norm_num)] with n hn z r hr
  by_cases hi : r ≤ innerBoundaryRadius
  · exact ((radialMatchedAmplitude_inner_bounds n z r ⟨hr,hi⟩).2).trans (by norm_num)
  · have hrb : innerBoundaryRadius < r := lt_of_not_ge hi
    have hb := hn z r hrb
    have ha := radialShootingA_bounds n (profileMatchingParameter z)
    have hq : 0 ≤ ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold))/
        radialShootingA n := div_nonneg (by positivity) ha.1.le
    have hr2 : 1 ≤ r^2 := by nlinarith [innerBoundaryRadius_bounds.1]
    have hq1 : ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold))/
        radialShootingA n < 1 := by nlinarith
    exact ((div_lt_one ha.1).mp hq1).le.trans ha.2.le

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedPrescribedGenerator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The matched symmetry generator at every sufficiently coercive order -/

open Filter Topology
open scoped NNReal

namespace DefocusingNLS
open ProfileCertificate

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem radialMatched_symmetry_generator_of_gap (hRou : RectangleRouche) :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
        (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius)) →
      (hz : radialMatchingMap n z = 0) → ∀ (N : ℕ)
      (hk : 8 < ((N + 1 : ℕ) : ℝ)),
      let a := radialShootingA n
      let ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
      let ha1 := (radialShootingA_bounds n (profileMatchingParameter z)).2
      let b := radialShootingB (profileMatchingParameter z)
      let m := n + radialInnerShootingThreshold
      ∀ q : HomogeneousY a ((N + 1 : ℕ) : ℝ),
      (∀ x : E, homogeneousPhysicalCLM a ((N + 1 : ℕ) : ℝ) ha ha1 hk q x =
        radialMatchedCartesian n z x) →
      0 < ((N + 1 : ℕ) : ℝ) + 2 * a - 6 - 2 * (2 * (m : ℝ) + 1) →
      HasSymmetryContourGenerator
        (homogeneousComplexLinearizedStep a b ((N + 1 : ℕ) : ℝ) ha ha1 hk m q) := by
  filter_upwards [radialMatched_global_pressure_bound,
    radialMatched_contour_spectral_stability hRou] with n hpressure hs
  intro z hX hz N hk a ha ha1 b m q hq hgap
  have hm : 1 ≤ m := radialShootingInner_power_pos n (profileMatchingParameter z)
  have hsucc : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hQB (x : E) : ‖homogeneousPhysicalCLM a ((N + 1 : ℕ) : ℝ) ha ha1 hk q x‖ ^
      (2 * (m - 1 + 1)) ≤ 1 := by
    rw [hsucc, hq]
    exact hpressure z ‖x‖ (norm_nonneg x)
  have hg : 0 < ((N + 1 : ℕ) : ℝ) + 2 * a - 6 -
      2 * ((2 * ((m - 1 + 1 : ℕ) : ℝ) + 1) * 1) := by
    simpa only [hsucc, mul_one] using hgap
  have hgen := homogeneousLinearized_finite_generator_of_gap a b N ha ha1 hk
    (m - 1) q 1 zero_le_one hQB hg
  rw [hsucc] at hgen
  obtain ⟨P, hP, hfin, hcomm, hdecay, G, hG, hgapG⟩ := hgen
  obtain ⟨hspec, hJordan⟩ := hs z hX hz (N + 1) ha ha1 hk q hq P hcomm hfin G hG
  have hJ : ∀ (lam : ℂ) (v w : P.range), w ≠ 0 → G w = lam • w → G v ≠ lam • v + w := by
    intro lam v w hw he
    exact hJordan lam v w hw he (hgapG lam w hw he).le
  let : FiniteDimensional ℂ P.range := hfin
  refine ⟨P, hP, hfin, hcomm, hdecay, G, hG, ?_, ?_⟩
  · intro lam w hw he
    exact hspec lam w hw he (hgapG lam w hw he).le
  · exact generator_eigenspaces_span G.toLinearMap hJ

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedCommonOrder
attribute [-simp] _root_.OAI.DefocusingNLS.cutoffProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingCoordinates_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingPerturbationReaction_zero _root_.OAI.DefocusingNLS.expandingProfileEndpoint_apply _root_.OAI.DefocusingNLS.expandingProfileOperator_apply _root_.OAI.DefocusingNLS.expandingProfileTrajectory_zero _root_.OAI.DefocusingNLS.expandingSpacetimePath_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTimeWeight_zero _root_.OAI.DefocusingNLS.expandingToSobolev_apply _root_.OAI.DefocusingNLS.homogeneousComplexEmbed_apply _root_.OAI.DefocusingNLS.homogeneousComplexImag_embed _root_.OAI.DefocusingNLS.homogeneousComplexReal_embed _root_.OAI.DefocusingNLS.physicalSchwartzCoefficient_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingCLM_apply _root_.OAI.DefocusingNLS.sampledPhysicalFrame_apply _root_.OAI.DefocusingNLS.sobolevPhase_apply _root_.OAI.DefocusingNLS.sobolevPhase_inv_apply _root_.OAI.DefocusingNLS.sobolevToExpanding_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # One Sobolev order for the spectral and expanding-torus energy estimates -/

open Filter Topology
open scoped SchwartzMap ContDiff

namespace DefocusingNLS
open ProfileCertificate

local notation "E" => EuclideanSpace ℝ (Fin 12)
local notation "Radius" => {L : ℝ // 1 ≤ L}

theorem radialMatched_exists_common_order_oai (hRou : RectangleRouche) :
    ∀ᶠ n in atTop, ∀ z : ProfileMatchingBall,
      (hX : HasRadialExterior (radialShootingNu (n + radialInnerShootingThreshold) z)
        (n + radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius)) →
      (hz : radialMatchingMap n z = 0) →
      ∀ (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ)),
      (∀ y : E, 1 ≤ ‖y‖ → χ y = 0) → (∀ y : E, ‖y‖ ≤ 1 / 2 → χ y = 1) →
      ∃ N : ℕ, ∃ hk10 : 10 < ((N + 1 : ℕ) : ℝ),
        let hk : 8 < ((N + 1 : ℕ) : ℝ) := lt_trans (by norm_num) hk10
        let a := radialShootingA n
        let ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
        let ha1 := (radialShootingA_bounds n (profileMatchingParameter z)).2
        let b := radialShootingB (profileMatchingParameter z)
        let m := n + radialInnerShootingThreshold
        let qt : Radius → FourierL2 := fun L => schwartzTorusSample a (N + 1 : ℕ) L.1
          ha1 hk L.2 (radianFourierKernel (cutoffProfileSchwartz L.1 (by linarith [L.2])
            χ hχ (radialMatchedCartesian n z) (radialMatchedCartesian_contDiff n z hX hz)))
        ∃ q : HomogeneousY a ((N + 1 : ℕ) : ℝ),
          (∀ x : E, homogeneousPhysicalCLM a ((N + 1 : ℕ) : ℝ) ha ha1 hk q x =
            radialMatchedCartesian n z x) ∧
          HasSymmetryContourGenerator
            (homogeneousComplexLinearizedStep a b ((N + 1 : ℕ) : ℝ) ha ha1 hk m q) ∧
          (∃ Q : ℝ, 0 ≤ Q ∧ ∀ L, ‖qt L‖ ≤ Q) ∧
          ∃ c : ℝ, 0 < c ∧ ∃ R : ℕ, ∃ C : ℝ, 0 ≤ C ∧
            ∀ (L : Radius), (R : ℝ) ≤ L.1 → ∀ f : FourierL2,
              -a * ‖expandingLowEnergy a (N + 1 : ℕ) L.1 L.2 f‖ ^ 2 +
                (6 - 2 * a - (N + 1 : ℕ)) * ‖expandingHighEnergy a (N + 1 : ℕ) L.1 L.2 f‖ ^ 2 +
                2 * inner ℝ f (expandingLinearizedPotential a (N + 1 : ℕ) L.1 ha ha1 hk L.2 m (qt L) f) ≤
              -c * ‖f‖ ^ 2 + C * ‖expandingPhysicalBall a (N + 1 : ℕ) L.1 R ha ha1 hk L.2 f‖ ^ 2 := by
  filter_upwards [radialMatched_symmetry_generator_of_gap hRou] with n hgen
  intro z hX hz χ hχ hχzero hχone
  let a := radialShootingA n
  have ha := (radialShootingA_bounds n (profileMatchingParameter z)).1
  have ha1 := (radialShootingA_bounds n (profileMatchingParameter z)).2
  let m := n + radialInnerShootingThreshold
  have hm : 0 < m := radialShootingInner_power_pos n (profileMatchingParameter z)
  obtain ⟨P, hP, hPb⟩ := radialMatchedCutoff_pointwise_bound n z hX hz χ hχ hχzero m
  let D := 2 * (m : ℝ) + 1
  have hD : 0 ≤ D := by dsimp [D] <;> positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max 10 (6 - 2 * a + 2 * (D * max P 1)))
  have hk10 : 10 < ((N + 1 : ℕ) : ℝ) := by
    have h := (le_max_left (10 : ℝ) _).trans_lt hN
    exact h.trans (by exact_mod_cast Nat.lt_succ_self N)
  have hk : 8 < ((N + 1 : ℕ) : ℝ) := lt_trans (by norm_num) hk10
  have hlarge : 6 - 2 * a + 2 * (D * max P 1) < ((N + 1 : ℕ) : ℝ) :=
    ((le_max_right (10 : ℝ) _).trans_lt hN).trans (by exact_mod_cast Nat.lt_succ_self N)
  have hgap : 0 < ((N + 1 : ℕ) : ℝ) + 2 * a - 6 - 2 * (D * P) := by
    have h := mul_le_mul_of_nonneg_left (le_max_left P 1) hD
    linarith
  have hgap1 : 0 < ((N + 1 : ℕ) : ℝ) + 2 * a - 6 - 2 * D := by
    have h := mul_le_mul_of_nonneg_left (le_max_right P 1) hD
    linarith
  let qt : Radius → FourierL2 := fun L => schwartzTorusSample a (N + 1 : ℕ) L.1
    ha1 hk L.2 (radianFourierKernel (cutoffProfileSchwartz L.1 (by linarith [L.2])
      χ hχ (radialMatchedCartesian n z) (radialMatchedCartesian_contDiff n z hX hz)))
  obtain ⟨q, hq⟩ := radialMatchedCartesian_homogeneous n z hX hz
    ((N + 1 : ℕ) : ℝ) ha ha1 hk
  have hg := hgen z hX hz N hk q hq hgap1
  obtain ⟨Q, hQ, hQb⟩ := radialMatchedCutoff_sampling_bound n z hX hz (N + 1 : ℕ) hk χ hχ hχzero
  have hcompact (L : ℕ → Radius) (hL : Tendsto (fun j => (L j).1) atTop atTop) :
      ExpandingCompactApproximation a (N + 1 : ℕ) ha1 hk
        (fun j => (L j).1) (fun j => (L j).2) (fun j => qt (L j)) :=
    radialMatchedCutoff_compactApproximation n z hX hz (N + 1 : ℕ) hk χ hχ hχzero hχone
      (fun j => (L j).1) (fun j => (L j).2) hL
  obtain ⟨c, hc, R, C, hC, hb⟩ := exists_expandingEnergy_observation a Q N ha ha1 hk hQ qt
    (fun L => hQb L.1 L.2) hcompact m hm P hP (fun L x => hPb _ hk L.1 L.2 x) hgap
  exact ⟨N, hk10, q, hq, hg, ⟨Q, hQ, fun L => hQb L.1 L.2⟩, c, hc, R, C, hC, hb⟩

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.radialMatched_exists_common_order_oai := @OAI.DefocusingNLS.radialMatched_exists_common_order_oai
