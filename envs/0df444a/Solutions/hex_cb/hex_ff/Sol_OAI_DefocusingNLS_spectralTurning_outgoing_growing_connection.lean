-- Prove2me | solution 1 for OAI.DefocusingNLS.spectralTurning_outgoing_growing_connection
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:32:13.910744+00:00
-- url     : https://prove2.me/submissions/b9e9068f-3434-41f7-bc4b-0cde34eb3e3a

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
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
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RealDeriv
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
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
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
import Mathlib.Analysis.Real.Sqrt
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
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Module.Determinant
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
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.IntermediateValue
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
import Definitions.hex_2b.hex_11.Def_OAIQ533NLSB001
import Definitions.hex_8f.hex_d0.Def_OAIQ533NLSB002

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_GaussianFourier
attribute [-instance] _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralLocalizationGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Monotonicity and the uniformly oscillatory remote region of the actual
Liouville frequency.  These are the geometric inputs to outgoing transfer. -/

open Set
namespace DefocusingNLS

theorem homogeneousSpectralLocalizationFrequency_hasDerivAt
    (h b eta omega r : ℝ) (hr : 0 < r) :
    HasDerivAt (homogeneousSpectralLocalizationFrequency h b eta omega)
      (r / 8 + 2 * (eta + 99 / 4) / r^3) r := by
  have hs := ((hasDerivAt_id r).pow 2).div_const 16
  have hi := (((hasDerivAt_id r).pow 2).inv (pow_ne_zero 2 hr.ne')).const_mul
    (eta + 99 / 4)
  refine ((((hs.add_const b).sub_const (h * omega)).sub hi).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    simp only [homogeneousSpectralLocalizationFrequency, div_eq_mul_inv,
      Pi.sub_apply, Pi.pow_apply, Pi.inv_apply, id_eq]
  · simp only [Pi.pow_apply, id_eq]
    field_simp [hr.ne']
    ring

theorem homogeneousSpectralLocalizationFrequency_strictMono
    (h b eta omega : ℝ) (heta : 0 ≤ eta) :
    StrictMonoOn (homogeneousSpectralLocalizationFrequency h b eta omega) (Ioi 0) := by
  have hd := homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro r hr
    exact (hd r hr).continuousAt.continuousWithinAt
  · intro r hr
    have hr0 : 0 < r := by simpa only [interior_Ioi, mem_Ioi] using hr
    rw [(hd r hr0).deriv]
    positivity

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousSpectralLocalizationWKB
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact residual of the scalar WKB logarithmic derivative.  The same
identity covers both exponential and oscillatory outer intervals. -/

namespace DefocusingNLS

theorem homogeneousSpectralWKBLog_identity (chi p v w : ℂ) (hp : p ≠ 0) :
    (chi * v - w / (2 * p) + v^2 / (2 * p^2)) +
        homogeneousSpectralWKBLog chi p v ^ 2 =
      chi^2 * p^2 + homogeneousSpectralWKBResidual p v w := by
  dsimp only [homogeneousSpectralWKBLog, homogeneousSpectralWKBResidual]
  field_simp [hp]
  ring

theorem homogeneousSpectralWKBLog_hasDerivAt
    (chi : ℂ) (p v : ℝ → ℂ) (w : ℂ) (r : ℝ)
    (hp0 : p r ≠ 0) (hp : HasDerivAt p (v r) r) (hv : HasDerivAt v w r) :
    HasDerivAt (fun t => homogeneousSpectralWKBLog chi (p t) (v t))
      (chi * v r - w / (2 * p r) + (v r)^2 / (2 * (p r)^2)) r := by
  have hd := (hp.const_mul chi).sub ((hv.div hp hp0).div_const 2)
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    change chi*p t-v t/(2*p t)=chi*p t-(v t/p t)/2
    ring
  · field_simp [hp0]
    ring

theorem homogeneousSpectralWKB_acceleration
    (chi : ℂ) (p v U : ℝ → ℂ) (w : ℂ) (r : ℝ)
    (hp0 : p r ≠ 0) (hp : HasDerivAt p (v r) r) (hv : HasDerivAt v w r)
    (hU : HasDerivAt U (homogeneousSpectralWKBLog chi (p r) (v r) * U r) r) :
    HasDerivAt (fun t => homogeneousSpectralWKBLog chi (p t) (v t) * U t)
      ((chi^2 * (p r)^2 + homogeneousSpectralWKBResidual (p r) (v r) w) * U r) r := by
  have hd := (homogeneousSpectralWKBLog_hasDerivAt chi p v w r hp0 hp hv).mul hU
  apply hd.congr_deriv
  have he := homogeneousSpectralWKBLog_identity chi (p r) (v r) w hp0
  linear_combination he * U r

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralIntegralGronwall
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The variable-coefficient integral estimate needed for the WKB residual.
Only its integral, rather than its supremum times the interval length, enters. -/

open Set MeasureTheory
namespace DefocusingNLS

private theorem primitive_deriv (a b : ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) (r : ℝ) (hr : r ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ t in a..s, f t) (f r) r := by
  have hi : IntervalIntegrable f volume a r := ContinuousOn.intervalIntegrable_of_Icc hr.1.le
    (hf.mono (Icc_subset_Icc le_rfl hr.2.le))
  exact intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf.mono Ioo_subset_Icc_self) r hr)
    (hf.continuousAt (Icc_mem_nhds hr.1 hr.2))

private theorem primitive_continuous (a b : ℝ) (hab : a≤ b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun s => ∫ t in a..s, f t) (Icc a b) := by
  have hi : IntervalIntegrable f volume a b := ContinuousOn.intervalIntegrable_of_Icc hab hf
  have hc := intervalIntegral.continuousOn_primitive_interval' hi (show a ∈ uIcc a b from left_mem_uIcc)
  rwa [uIcc_of_le hab] at hc

theorem spectral_integral_gronwall (a b A : ℝ) (hab : a≤ b) (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hg0 : ∀ r ∈ Icc a b, 0≤ g r)
    (hbound : ∀ r ∈ Icc a b, f r≤ A+∫ t in a..r, g t*f t) :
    ∀ r ∈ Icc a b, f r≤ A*Real.exp (∫ t in a..r, g t) := by
  let P := fun r => ∫ t in a..r, g t
  let F := fun r => A+∫ t in a..r, g t*f t
  let Z := fun r => Real.exp (-P r)*F r
  have hPc : ContinuousOn P (Icc a b) := primitive_continuous a b hab g hg
  have hFc : ContinuousOn F (Icc a b) := continuousOn_const.add
    (primitive_continuous a b hab _ (hg.mul hf))
  have hZc : ContinuousOn Z (Icc a b) :=
    (Real.continuous_exp.comp_continuousOn hPc.neg).mul hFc
  have hZD (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivAt Z (Real.exp (-P r)*g r*(f r-F r)) r := by
    have hp := primitive_deriv a b g hg r hr
    have hF := (primitive_deriv a b _ (hg.mul hf) r hr).const_add A
    apply (hp.neg.exp.mul hF).congr_deriv
    dsimp only [F,P,Pi.neg_apply,Pi.mul_apply]
    ring
  have hanti : AntitoneOn Z (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hZc
    · intro r hr
      have hr' : r ∈ Ioo a b := by simpa only [interior_Icc] using hr
      exact (hZD r hr').differentiableAt.differentiableWithinAt
    · intro r hr
      have hr' : r ∈ Ioo a b := by simpa only [interior_Icc] using hr
      rw [(hZD r hr').deriv]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Real.exp_pos _).le (hg0 r ⟨hr'.1.le,hr'.2.le⟩))
        (sub_nonpos.mpr (hbound r ⟨hr'.1.le,hr'.2.le⟩))
  intro r hr
  have hz := hanti ⟨le_rfl,hab⟩ hr hr.1
  have hza : Z a=A := by simp only [Z,P,F,intervalIntegral.integral_same,neg_zero,Real.exp_zero,add_zero,one_mul]
  rw [hza] at hz
  have hmul : F r≤ A*Real.exp (P r) := by
    have hh := mul_le_mul_of_nonneg_left hz (Real.exp_pos (P r)).le
    have he : Real.exp (P r)*Real.exp (-P r)=1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    change Real.exp (P r)*(Real.exp (-P r)*F r)≤ Real.exp (P r)*A at hh
    rw [← mul_assoc,he,one_mul] at hh
    simpa only [mul_comm] using hh
  exact (hbound r hr).trans hmul

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralActionGronwall
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Remove the same-channel action before applying Gronwall. This keeps the
integral of the WKB residual, rather than the length of the whole shell. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectral_action_gronwall (a b A : ℝ) (hab : a≤ b) (X g H : ℝ → ℝ)
    (hX : ContinuousOn X (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hH : ContinuousOn H (Icc a b)) (hg0 : ∀ r ∈ Icc a b, 0≤ g r)
    (hbound : ∀ r ∈ Icc a b,
      X r≤ A*Real.exp (H r)+∫ t in a..r, g t*Real.exp (H r-H t)*X t) :
    ∀ r ∈ Icc a b, X r≤ A*Real.exp (H r+∫ t in a..r, g t) := by
  let Y := fun r => Real.exp (-H r)*X r
  have hY : ContinuousOn Y (Icc a b) :=
    (Real.continuous_exp.comp_continuousOn hH.neg).mul hX
  have hprod (r t : ℝ) :
      Real.exp (-H r)*(g t*Real.exp (H r-H t)*X t)=g t*Y t := by
    have he : Real.exp (-H r)*Real.exp (H r-H t)=Real.exp (-H t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp only [Y]
    calc
      _ = g t*(Real.exp (-H r)*Real.exp (H r-H t))*X t := by ring
      _ = _ := by rw [he]; ring
  have hYbound (r : ℝ) (hr : r ∈ Icc a b) : Y r≤ A+∫ t in a..r, g t*Y t := by
    have hb := mul_le_mul_of_nonneg_left (hbound r hr) (Real.exp_pos (-H r)).le
    have he : Real.exp (-H r)*Real.exp (H r)=1 := by
      rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
    change Y r≤ _ at hb
    calc
      Y r ≤ Real.exp (-H r)*(A*Real.exp (H r)+∫ t in a..r, g t*Real.exp (H r-H t)*X t) := hb
      _ = A+∫ t in a..r, g t*Y t := by
        rw [mul_add,← mul_assoc, mul_comm (Real.exp (-H r)) A,mul_assoc,he,mul_one,
          ← intervalIntegral.integral_const_mul]
        congr 1
        exact intervalIntegral.integral_congr (fun t _ => hprod r t)
  intro r hr
  have hh := spectral_integral_gronwall a b A hab Y g hY hg hg0 hYbound r hr
  have hm := mul_le_mul_of_nonneg_left hh (Real.exp_pos (H r)).le
  have he : Real.exp (H r)*Real.exp (-H r)=1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  change Real.exp (H r)*(Real.exp (-H r)*X r)≤ _ at hm
  rw [← mul_assoc,he,one_mul] at hm
  calc
    X r ≤ Real.exp (H r)*(A*Real.exp (∫ t in a..r, g t)) := hm
    _ = _ := by rw [← mul_assoc,mul_comm (Real.exp (H r)) A,mul_assoc,← Real.exp_add]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarGreen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar Dirichlet/outgoing Green formula used on the high-frequency shell.
The sign of its diagonal jump is recorded explicitly. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalarWronskian_hasDerivAt
    (D U : ℝ → ℂ × ℂ) (V : ℂ) (r : ℝ)
    (hD : HasDerivAt D (spectralScalarField V (D r)) r)
    (hU : HasDerivAt U (spectralScalarField V (U r)) r) :
    HasDerivAt (fun t => spectralScalarWronskian (D t) (U t)) 0 r := by
  have hD₁ : HasDerivAt (fun t => (D t).1) (D r).2 r :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hD
  have hD₂ : HasDerivAt (fun t => (D t).2) (-V*(D r).1) r :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hD
  have hU₁ : HasDerivAt (fun t => (U t).1) (U r).2 r :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hU
  have hU₂ : HasDerivAt (fun t => (U t).2) (-V*(U r).1) r :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hU
  have h := (hD₁.mul hU₂).sub (hD₂.mul hU₁)
  apply h.congr_deriv
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarFlux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar flux is conserved by the limiting real Airy equation.
Its derivative for a complex coefficient is computed exactly. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalarFlux_hasDerivAt (q : ℝ → ℂ × ℂ) (V : ℂ) (r : ℝ)
    (hq : HasDerivAt q (spectralScalarField V (q r)) r) :
    HasDerivAt (fun t => spectralScalarFlux (q t)) (-V.im*Complex.normSq (q r).1) r := by
  have h1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hq
  have h2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hq
  apply (Complex.imCLM.hasFDerivAt.comp_hasDerivAt r (h1.star.mul h2)).congr_deriv
  change (star (q r).2*(q r).2+star (q r).1*(-V*(q r).1)).im= -V.im*Complex.normSq (q r).1
  simp only [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  ring

theorem spectralScalarFlux_const (a b : ℝ) (q : ℝ → ℂ × ℂ) (V : ℝ → ℝ)
    (hq : ContinuousOn q (Icc a b))
    (hD : ∀ t ∈ Ioo a b, HasDerivAt q (spectralScalarField (V t) (q t)) t)
    (r : ℝ) (hr : r ∈ Icc a b) : spectralScalarFlux (q r)=spectralScalarFlux (q a) := by
  have hc : ContinuousOn (fun t => spectralScalarFlux (q t)) (Icc a b) :=
    Complex.continuous_im.comp_continuousOn (hq.fst.star.mul hq.snd)
  have hd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (fun s => spectralScalarFlux (q s)) 0 t := by
    simpa only [Complex.ofReal_im,neg_zero,zero_mul] using
      spectralScalarFlux_hasDerivAt q (V t) t (hD t ht)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
    (hc.mono (Icc_subset_Icc le_rfl hr.2))
    (fun t ht => hd t ⟨ht.1,ht.2.trans_le hr.2⟩)
    (continuous_const.intervalIntegrable a r)
  rw [intervalIntegral.integral_zero] at hh
  exact sub_eq_zero.mp hh.symm

theorem spectralScalarFlux_ne_zero_value (q : ℂ × ℂ) (hJ : spectralScalarFlux q≠0) : q.1≠0 := by
  intro hz
  apply hJ
  simp only [spectralScalarFlux,hz,star_zero,zero_mul,Complex.zero_im]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarModulus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact real identities behind the forbidden-side Airy growth argument. -/

namespace DefocusingNLS

theorem spectralScalarFlux_identity (q : ℂ × ℂ) :
    spectralScalarMass q*Complex.normSq q.2=
      (spectralScalarMomentum q)^2+(spectralScalarFlux q)^2 := by
  dsimp only [spectralScalarMass,spectralScalarMomentum,spectralScalarFlux]
  simp only [Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.normSq_apply]
  ring

theorem spectralScalarMass_hasDerivAt (q : ℝ → ℂ × ℂ) (V : ℂ) (r : ℝ)
    (hq : HasDerivAt q (spectralScalarField V (q r)) r) :
    HasDerivAt (fun t => spectralScalarMass (q t)) (2*spectralScalarMomentum (q r)) r := by
  have h1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hq
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (h1.star.mul h1)
  have heq : (fun t => (star (q t).1*(q t).1).re)=(fun t => spectralScalarMass (q t)) := by
    funext t
    dsimp only [spectralScalarMass]
    simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
    ring
  change HasDerivAt (fun t => (star (q t).1*(q t).1).re) _ r at hh
  rw [heq] at hh
  apply hh.congr_deriv
  change (star (q r).2*(q r).1+star (q r).1*(q r).2).re=2*spectralScalarMomentum (q r)
  simp only [spectralScalarMomentum,Complex.add_re,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

theorem spectralScalarMomentum_hasDerivAt (q : ℝ → ℂ × ℂ) (V : ℂ) (r : ℝ)
    (hq : HasDerivAt q (spectralScalarField V (q r)) r) :
    HasDerivAt (fun t => spectralScalarMomentum (q t))
      (Complex.normSq (q r).2-V.re*spectralScalarMass (q r)) r := by
  have h1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hq
  have h2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hq
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (h1.star.mul h2)).congr_deriv
  change (star (q r).2*(q r).2+star (q r).1*(-V*(q r).1)).re=
    Complex.normSq (q r).2-V.re*spectralScalarMass (q r)
  simp only [spectralScalarMass,Complex.add_re,Complex.mul_re,Complex.mul_im,
    Complex.neg_re,Complex.neg_im,Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralAiryMomentum
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Nonzero flux forces the forbidden-side Airy momentum to become positive. -/

open Set
namespace DefocusingNLS

theorem spectralAiry_momentum_lower (q : ℂ × ℂ) (t : ℝ) (ht : 1≤t) :
    2*|spectralScalarFlux q|≤Complex.normSq q.2+t*spectralScalarMass q := by
  let Q := spectralScalarMass q
  let D := Complex.normSq q.2
  let P := spectralScalarMomentum q
  let J := spectralScalarFlux q
  have hQ : 0≤Q := Complex.normSq_nonneg _
  have hD : 0≤D := Complex.normSq_nonneg _
  have hrel : Q*D=P^2+J^2 := spectralScalarFlux_identity q
  have hsum : 2*|J|≤Q+D := by
    nlinarith [sq_nonneg (Q-D),sq_nonneg P,sq_abs J,abs_nonneg J]
  change 2*|J|≤D+t*Q
  nlinarith

theorem spectralAiry_eventually_positive_momentum
    (q : ℝ → ℂ × ℂ) (T : ℝ) (hT : 1≤T)
    (hq : ContinuousOn q (Ici T))
    (hD : ∀ t, T≤t → HasDerivAt q (spectralScalarField (-(t : ℂ)) (q t)) t)
    (hJ : spectralScalarFlux (q T)≠0) :
    ∃ S : ℝ, T≤S ∧ ∀ t, S≤t → 0 < spectralScalarMomentum (q t) := by
  let P := fun t => spectralScalarMomentum (q t)
  let c := 2*|spectralScalarFlux (q T)|
  have hc : 0 < c := mul_pos (by norm_num) (abs_pos.mpr hJ)
  have hflux (t : ℝ) (ht : T≤t) : spectralScalarFlux (q t)=spectralScalarFlux (q T) :=
    spectralScalarFlux_const T t q (fun x => -x)
      (hq.mono (fun _ hx => hx.1))
      (fun x hx => by simpa only [Complex.ofReal_neg] using hD x hx.1.le) t ⟨ht,le_rfl⟩
  have hPc : ContinuousOn P (Ici T) :=
    Complex.continuous_re.comp_continuousOn (hq.fst.star.mul hq.snd)
  have hPd (t : ℝ) (ht : T≤t) :
      HasDerivAt P (Complex.normSq (q t).2+t*spectralScalarMass (q t)) t := by
    simpa only [Complex.neg_re,Complex.ofReal_re,neg_mul,sub_neg_eq_add] using
      spectralScalarMomentum_hasDerivAt q (-(t : ℂ)) t (hD t ht)
  have hlower (x y : ℝ) (hx : T≤x) (hy : T≤y) (hxy : x≤y) :
      c*(y-x)≤P y-P x := by
    apply (convex_Ici T).mul_sub_le_image_sub_of_le_deriv hPc
      (fun t ht => (hPd t (le_of_lt (by simpa only [interior_Ici,mem_Ioi] using ht))).differentiableAt.differentiableWithinAt)
      _ x hx y hy hxy
    intro t ht
    have htt : T≤t := (by simpa only [interior_Ici,mem_Ioi] using ht : T<t).le
    rw [(hPd t htt).deriv]
    have hb := spectralAiry_momentum_lower (q t) t (hT.trans htt)
    rwa [hflux t htt] at hb
  let S := T+(|P T|+1)/c
  have hST : T≤S := by
    have hp : 0≤(|P T|+1)/c := by positivity
    dsimp only [S]
    linarith
  have he : c*(S-T)=|P T|+1 := by dsimp only [S]; field_simp; ring
  have hPS : 0<P S := by
    have hh := hlower T S le_rfl hST hST
    rw [he] at hh
    linarith [neg_abs_le (P T)]
  refine ⟨S,hST,?_⟩
  intro t ht
  have hb := hlower S t hST (hST.trans ht) ht
  have hnonneg := mul_nonneg hc.le (sub_nonneg.mpr ht)
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralAiryMass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A positive lower bound for the Airy mass after the momentum turns positive. -/

open Set
namespace DefocusingNLS

theorem spectralScalarMass_pos (q : ℂ × ℂ) (hJ : spectralScalarFlux q≠0) :
    0 < spectralScalarMass q := by
  rw [spectralScalarMass,Complex.normSq_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr (spectralScalarFlux_ne_zero_value q hJ))

theorem spectralAiry_eventual_mass_bound
    (q : ℝ → ℂ × ℂ) (T : ℝ) (hT : 1≤T)
    (hq : ContinuousOn q (Ici T))
    (hD : ∀ t, T≤t → HasDerivAt q (spectralScalarField (-(t : ℂ)) (q t)) t)
    (hJ : spectralScalarFlux (q T)≠0) :
    ∃ S : ℝ, T≤S ∧ 0 < spectralScalarMass (q S) ∧
      ∀ t, S≤t → 0 < spectralScalarMomentum (q t) ∧ spectralScalarMass (q S)≤ spectralScalarMass (q t) := by
  obtain ⟨S,hTS,hP⟩ := spectralAiry_eventually_positive_momentum q T hT hq hD hJ
  have hJs : spectralScalarFlux (q S)≠0 := by
    rw [spectralScalarFlux_const T S q (fun x => -x) (hq.mono (fun _ hx => hx.1))
      (fun x hx => by simpa only [Complex.ofReal_neg] using hD x hx.1.le) S ⟨hTS,le_rfl⟩]
    exact hJ
  refine ⟨S,hTS,spectralScalarMass_pos (q S) hJs,?_⟩
  have hc : ContinuousOn (fun t => spectralScalarMass (q t)) (Ici S) := by
    have hh := ((hq.mono (Ici_subset_Ici.mpr hTS)).fst.norm.pow 2)
    change ContinuousOn (fun t => ‖(q t).1‖^2) (Ici S) at hh
    simpa only [spectralScalarMass,Complex.normSq_eq_norm_sq] using hh
  have hm : MonotoneOn (fun t => spectralScalarMass (q t)) (Ici S) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici S) hc
    · intro t ht
      have htS : S<t := by simpa only [interior_Ici,mem_Ioi] using ht
      exact (spectralScalarMass_hasDerivAt q (-(t : ℂ)) t (hD t (hTS.trans htS.le))).differentiableAt.differentiableWithinAt
    · intro t ht
      have htS : S<t := by simpa only [interior_Ici,mem_Ioi] using ht
      rw [(spectralScalarMass_hasDerivAt q (-(t : ℂ)) t (hD t (hTS.trans htS.le))).deriv]
      exact mul_nonneg (by norm_num) (hP t htS.le).le
  intro t ht
  exact ⟨hP t ht,hm (by simp only [mem_Ici,le_refl]) (by simpa only [mem_Ici] using ht) ht⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralAiryRiccati
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The logarithmic modulus slope of a nonzero-flux Airy solution satisfies
an exact scalar Riccati equation. -/

namespace DefocusingNLS

private theorem slope_algebra (P Q D J s t : ℝ) (hQ : Q≠0) (hs : s≠0)
    (hst : s^2=t) (hrel : Q*D=P^2+J^2) :
    ((D+t*Q)*(s*Q)-P*((2*s)⁻¹*Q+s*(2*P)))/(s*Q)^2=
      s*(1-(P/(s*Q))^2)-(P/(s*Q))/(2*t)+J^2/(s*Q^2) := by
  rw [← hst]
  field_simp
  linear_combination 2*s^2*hrel

theorem spectralAirySlope_hasDerivAt (q : ℝ → ℂ × ℂ) (t : ℝ) (ht : 0<t)
    (hq : HasDerivAt q (spectralScalarField (-(t : ℂ)) (q t)) t)
    (hQ : spectralScalarMass (q t)≠0) :
    HasDerivAt (spectralAirySlope q)
      (Real.sqrt t*(1-(spectralAirySlope q t)^2)-spectralAirySlope q t/(2*t)+
        (spectralScalarFlux (q t))^2/(Real.sqrt t*(spectralScalarMass (q t))^2)) t := by
  have hs : Real.sqrt t≠0 := (Real.sqrt_pos.mpr ht).ne'
  have hP : HasDerivAt (fun s => spectralScalarMomentum (q s))
      (Complex.normSq (q t).2+t*spectralScalarMass (q t)) t := by
    simpa only [Complex.neg_re,Complex.ofReal_re,neg_mul,sub_neg_eq_add] using
      spectralScalarMomentum_hasDerivAt q (-(t : ℂ)) t hq
  have hM := spectralScalarMass_hasDerivAt q (-(t : ℂ)) t hq
  have hden := (Real.hasDerivAt_sqrt ht.ne').mul hM
  have hd := hP.div hden (mul_ne_zero hs hQ)
  apply hd.congr_deriv
  simpa only [Pi.mul_apply,spectralAirySlope,one_div] using
    slope_algebra _ _ _ _ _ _ hQ hs (Real.sq_sqrt ht.le) (spectralScalarFlux_identity (q t))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarBarrier
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Entry into, and preservation of, a strict scalar differential barrier.
This is used for the Airy logarithmic slope. -/

open Set
namespace DefocusingNLS

theorem spectralScalar_eventually_below (f D : ℝ → ℝ) (T B c : ℝ) (hc : 0 < c)
    (hf : ContinuousOn f (Ici T)) (hD : ∀ t, T≤t → HasDerivAt f (D t) t)
    (hpush : ∀ t, T≤t → B≤f t → D t≤ -c) :
    ∃ S : ℝ, T≤S ∧ ∀ t, S≤t → f t≤B := by
  have hex : ∃ S : ℝ, T≤S ∧ f S≤B := by
    by_contra hn
    have hgt (t : ℝ) (ht : T≤t) : B<f t := by
      by_contra h
      exact hn ⟨t,ht,le_of_not_gt h⟩
    let S := T+(f T-B+1)/c
    have hST : T≤S := by
      have hp : 0≤(f T-B+1)/c := div_nonneg (by linarith [hgt T le_rfl]) hc.le
      dsimp only [S]
      linarith
    have hcont : ContinuousOn f (Icc T S) := hf.mono (fun _ ht => ht.1)
    have hd : DifferentiableOn ℝ f (interior (Icc T S)) := by
      intro t ht
      have ht' : t ∈ Ioo T S := by simpa only [interior_Icc] using ht
      exact (hD t ht'.1.le).differentiableAt.differentiableWithinAt
    have hb : ∀ t ∈ interior (Icc T S), deriv f t≤ -c := by
      intro t ht
      have ht' : t ∈ Ioo T S := by simpa only [interior_Icc] using ht
      rw [(hD t ht'.1.le).deriv]
      exact hpush t ht'.1.le (hgt t ht'.1.le).le
    have hh := (convex_Icc T S).image_sub_le_mul_sub_of_deriv_le hcont hd hb
      T ⟨le_rfl,hST⟩ S ⟨hST,le_rfl⟩ hST
    have he : c*(S-T)=f T-B+1 := by dsimp only [S]; field_simp <;> ring
    have := hgt S hST
    nlinarith
  obtain ⟨S,hST,hSB⟩ := hex
  refine ⟨S,hST,?_⟩
  intro t hSt
  have hh := image_le_of_deriv_right_lt_deriv_boundary (a := S) (b := t)
    (hf.mono (fun _ ht => hST.trans ht.1))
    (fun x hx => (hD x (hST.trans hx.1)).hasDerivWithinAt)
    (B := fun _ => B) (B' := fun _ => 0) hSB (fun x => hasDerivAt_const x B) (by
      intro x hx he
      have hd := hpush x (hST.trans hx.1) he.ge
      linarith)
  exact hh ⟨hSt,le_rfl⟩

theorem spectralScalar_eventually_above (f D : ℝ → ℝ) (T B c : ℝ) (hc : 0 < c)
    (hf : ContinuousOn f (Ici T)) (hD : ∀ t, T≤t → HasDerivAt f (D t) t)
    (hpush : ∀ t, T≤t → f t≤B → c≤D t) :
    ∃ S : ℝ, T≤S ∧ ∀ t, S≤t → B≤f t := by
  obtain ⟨S,hS,hbound⟩ := spectralScalar_eventually_below (fun t => -f t) (fun t => -D t)
    T (-B) c hc hf.neg (fun t ht => (hD t ht).neg) (by
      intro t ht hfB
      have h := hpush t ht (by linarith)
      linarith)
  exact ⟨S,hS,fun t ht => by have := hbound t ht; linarith⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRiccatiBarriers
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Quantitative inward inequalities for the forbidden-side normalized slope. -/

namespace DefocusingNLS

theorem spectralRiccati_upper (z t e eps : ℝ) (ht : 1≤t) (heps : 0<eps)
    (hz : 1+eps≤z) (he : e≤eps/2*Real.sqrt t) :
    Real.sqrt t*(1-z^2)-z/(2*t)+e≤ -eps/2 := by
  have ht0 : 0<t := by linarith
  have hs : 1≤Real.sqrt t := by
    have hh := Real.sq_sqrt ht0.le
    have hn := Real.sqrt_nonneg t
    nlinarith
  have hz0 : 0≤z := by linarith
  have hsq : 1-z^2≤ -eps := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg t)
  have hdiv : 0≤z/(2*t) := by positivity
  have hlow := mul_le_mul_of_nonneg_left hs heps.le
  nlinarith

theorem spectralRiccati_lower (z t e eps : ℝ) (ht : 1≤t) (heps : 0<eps)
    (hz0 : 0≤z) (hz : z≤1-eps) (he : 0≤e) (hsmall : 1≤eps*t) :
    eps/2≤Real.sqrt t*(1-z^2)-z/(2*t)+e := by
  have ht0 : 0<t := by linarith
  have hs : 1≤Real.sqrt t := by
    have hh := Real.sq_sqrt ht0.le
    have hn := Real.sqrt_nonneg t
    nlinarith
  have hsq : eps≤1-z^2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg t)
  have hdiv : z/(2*t)≤eps/2 := (div_le_iff₀ (by positivity : 0<2*t)).mpr (by nlinarith)
  have hlow := mul_le_mul_of_nonneg_left hs heps.le
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRiccatiLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The normalized forbidden-side logarithmic slope tends to one when its
flux error is bounded by a constant times the inverse square root. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralRiccati_tendsto_one (z D e : ℝ → ℝ) (T C : ℝ)
    (hT : 1≤T) (hz : ContinuousOn z (Ici T))
    (hD : ∀ t, T≤t → HasDerivAt z (D t) t)
    (hz0 : ∀ t, T≤t → 0≤z t)
    (he0 : ∀ t, T≤t → 0≤e t)
    (heC : ∀ t, T≤t → e t≤C/Real.sqrt t)
    (hform : ∀ t, T≤t → D t=Real.sqrt t*(1-(z t)^2)-z t/(2*t)+e t) :
    Tendsto z atTop (𝓝 1) := by
  have htrap (eps : ℝ) (heps : 0<eps) :
      ∃ S : ℝ, ∀ t, S≤t → 1-eps≤z t ∧ z t≤1+eps := by
    let U := max T (max (2*C/eps) (1/eps))
    have hTU : T≤U := le_max_left _ _
    have hU₁ : 2*C/eps≤U := (le_max_left _ _).trans (le_max_right _ _)
    have hU₂ : 1/eps≤U := (le_max_right _ _).trans (le_max_right _ _)
    have hzc : ContinuousOn z (Ici U) := hz.mono (Ici_subset_Ici.mpr hTU)
    have hDz : ∀ t, U≤t → HasDerivAt z (D t) t := fun t ht => hD t (hTU.trans ht)
    have hup (t : ℝ) (ht : U≤t) (hzt : 1+eps≤z t) : D t≤ -(eps/2) := by
      have hTt := hTU.trans ht
      have htt : 1≤t := hT.trans hTt
      have hs : 0<Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
      have hrel : 2*C≤t*eps := (div_le_iff₀ heps).mp (hU₁.trans ht)
      have he : e t≤eps/2*Real.sqrt t := by
        apply (heC t hTt).trans
        apply (div_le_iff₀ hs).mpr
        calc
          C ≤ eps/2*t := by nlinarith
          _ = eps/2*Real.sqrt t*Real.sqrt t := by
            rw [mul_assoc,← pow_two,Real.sq_sqrt (by linarith : 0≤t)]
      rw [hform t hTt]
      simpa only [neg_div] using spectralRiccati_upper (z t) t (e t) eps htt heps hzt he
    have hlo (t : ℝ) (ht : U≤t) (hzt : z t≤1-eps) : eps/2≤D t := by
      have hTt := hTU.trans ht
      have hsmall : 1≤t*eps := (div_le_iff₀ heps).mp (hU₂.trans ht)
      rw [hform t hTt]
      exact spectralRiccati_lower (z t) t (e t) eps (hT.trans hTt) heps
        (hz0 t hTt) hzt (he0 t hTt) (by nlinarith)
    obtain ⟨S₁,_,hS₁⟩ := spectralScalar_eventually_below z D U (1+eps) (eps/2)
      (half_pos heps) hzc hDz hup
    obtain ⟨S₂,_,hS₂⟩ := spectralScalar_eventually_above z D U (1-eps) (eps/2)
      (half_pos heps) hzc hDz hlo
    exact ⟨max S₁ S₂,fun t ht => ⟨hS₂ t ((le_max_right _ _).trans ht),hS₁ t ((le_max_left _ _).trans ht)⟩⟩
  rw [Metric.tendsto_nhds]
  intro eps heps
  obtain ⟨S,hS⟩ := htrap (eps/2) (half_pos heps)
  filter_upwards [eventually_ge_atTop S] with t ht
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hS t ht]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralAirySlopeLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The real logarithmic slope of every nonzero-flux forbidden-side Airy
solution tends to the growing slope. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralAirySlope_tendsto_one
    (q : ℝ → ℂ × ℂ) (T : ℝ) (hT : 1≤T)
    (hq : ContinuousOn q (Ici T))
    (hD : ∀ t, T≤t → HasDerivAt q (spectralScalarField (-(t : ℂ)) (q t)) t)
    (hJ : spectralScalarFlux (q T)≠0) :
    Tendsto (spectralAirySlope q) atTop (𝓝 1) := by
  obtain ⟨S,hTS,hm,hbound⟩ := spectralAiry_eventual_mass_bound q T hT hq hD hJ
  let Q := fun t => spectralScalarMass (q t)
  let P := fun t => spectralScalarMomentum (q t)
  let J := spectralScalarFlux (q T)
  let e := fun t => J^2/(Real.sqrt t*(Q t)^2)
  let D := fun t => Real.sqrt t*(1-(spectralAirySlope q t)^2)-spectralAirySlope q t/(2*t)+e t
  have hS : 1≤S := hT.trans hTS
  have hmass (t : ℝ) (ht : S≤t) : 0<Q t := hm.trans_le (hbound t ht).2
  have hsqrt (t : ℝ) (ht : S≤t) : 0<Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
  have hflux (t : ℝ) (ht : S≤t) : spectralScalarFlux (q t)=J :=
    spectralScalarFlux_const T t q (fun x => -x) (hq.mono (fun _ hx => hx.1))
      (fun x hx => by simpa only [Complex.ofReal_neg] using hD x hx.1.le) t ⟨hTS.trans ht,le_rfl⟩
  have hqS : ContinuousOn q (Ici S) := hq.mono (Ici_subset_Ici.mpr hTS)
  have hQc : ContinuousOn Q (Ici S) := by
    have hh := hqS.fst.norm.pow 2
    change ContinuousOn (fun t => ‖(q t).1‖^2) (Ici S) at hh
    simpa only [Q,spectralScalarMass,Complex.normSq_eq_norm_sq] using hh
  have hPc : ContinuousOn P (Ici S) := Complex.continuous_re.comp_continuousOn (hqS.fst.star.mul hqS.snd)
  have hsc : ContinuousOn (spectralAirySlope q) (Ici S) :=
    hPc.div (Real.continuous_sqrt.continuousOn.mul hQc)
      (fun t ht => mul_ne_zero (hsqrt t ht).ne' (hmass t ht).ne')
  have hd (t : ℝ) (ht : S≤t) : HasDerivAt (spectralAirySlope q) (D t) t := by
    have hh := spectralAirySlope_hasDerivAt q t (by linarith) (hD t (hTS.trans ht)) (hmass t ht).ne'
    simpa only [hflux t ht] using hh
  have he0 (t : ℝ) (ht : S≤t) : 0≤e t := by
    dsimp only [e]
    exact div_nonneg (sq_nonneg J) (mul_nonneg (hsqrt t ht).le (sq_nonneg _))
  have heC (t : ℝ) (ht : S≤t) : e t≤(J^2/(Q S)^2)/Real.sqrt t := by
    have hs0 := hsqrt t ht
    have hQt := hmass t ht
    have hQs : 0<Q S := hm
    have hQQ : (Q S)^2≤(Q t)^2 := pow_le_pow_left₀ hQs.le (hbound t ht).2 2
    calc
      e t ≤ J^2/(Real.sqrt t*(Q S)^2) := by
        dsimp only [e]
        exact div_le_div_of_nonneg_left (sq_nonneg J) (by positivity) (mul_le_mul_of_nonneg_left hQQ hs0.le)
      _ = _ := by ring
  exact spectralRiccati_tendsto_one (spectralAirySlope q) D e S (J^2/(Q S)^2) hS hsc hd
    (fun t ht => div_nonneg (hbound t ht).1.le (mul_nonneg (hsqrt t ht).le (hmass t ht).le))
    he0 heC (fun _ _ => rfl)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarRatio
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Resolve the normalized complex logarithmic derivative into momentum and flux. -/

namespace DefocusingNLS

theorem spectralScalarRatio_components (q : ℂ × ℂ) (s : ℝ) (hs : s≠0)
    (hq : q.1≠0) :
    q.2/((s : ℂ)*q.1)=
      ((spectralScalarMomentum q/(s*spectralScalarMass q) : ℝ) : ℂ)+
        Complex.I*((spectralScalarFlux q/(s*spectralScalarMass q) : ℝ) : ℂ) := by
  have hsC : (s : ℂ)≠0 := Complex.ofReal_ne_zero.mpr hs
  have hQ : spectralScalarMass q≠0 := by
    dsimp only [spectralScalarMass]
    exact mt Complex.normSq_eq_zero.mp hq
  have hQC : (spectralScalarMass q : ℂ)≠0 := Complex.ofReal_ne_zero.mpr hQ
  have hprod : (spectralScalarMass q : ℂ)=q.1*star q.1 := by
    exact (Complex.mul_conj q.1).symm
  have hnum : ((spectralScalarMomentum q : ℝ) : ℂ)+Complex.I*((spectralScalarFlux q : ℝ) : ℂ)=
      star q.1*q.2 := by
    dsimp only [spectralScalarMomentum,spectralScalarFlux]
    simpa only [mul_comm Complex.I] using Complex.re_add_im (star q.1*q.2)
  calc
    _ = (((spectralScalarMomentum q : ℝ) : ℂ)+Complex.I*((spectralScalarFlux q : ℝ) : ℂ))/
        ((s : ℂ)*(spectralScalarMass q : ℂ)) := by
      apply (div_eq_div_iff (mul_ne_zero hsC hq) (mul_ne_zero hsC hQC)).mpr
      rw [hprod,hnum]
      ring
    _ = _ := by push_cast <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralAiryComplexSlope
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The full complex logarithmic slope has the growing Airy limit.
Nonzero conserved flux rules out zeros and the decaying alternative. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralAiry_complex_slope_tendsto
    (q : ℝ → ℂ × ℂ) (T : ℝ) (hT : 1≤T)
    (hq : ContinuousOn q (Ici T))
    (hD : ∀ t, T≤t → HasDerivAt q (spectralScalarField (-(t : ℂ)) (q t)) t)
    (hJ : spectralScalarFlux (q T)≠0) :
    Tendsto (fun t => (q t).2/((Real.sqrt t : ℂ)*(q t).1)) atTop (𝓝 1) := by
  obtain ⟨S,hTS,hm,hbound⟩ := spectralAiry_eventual_mass_bound q T hT hq hD hJ
  let J := spectralScalarFlux (q T)
  let m := spectralScalarMass (q S)
  let eta := fun t => spectralScalarFlux (q t)/(Real.sqrt t*spectralScalarMass (q t))
  have hflux (t : ℝ) (ht : S≤t) : spectralScalarFlux (q t)=J :=
    spectralScalarFlux_const T t q (fun x => -x) (hq.mono (fun _ hx => hx.1))
      (fun x hx => by simpa only [Complex.ofReal_neg] using hD x hx.1.le) t ⟨hTS.trans ht,le_rfl⟩
  have hinv : Tendsto (fun t : ℝ => (Real.sqrt t)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_inv,Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp
        (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0))
  have hrate : Tendsto (fun t : ℝ => (|J|/m)*(Real.sqrt t)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hinv.const_mul (|J|/m)
  have heta : Tendsto eta atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hrate
    filter_upwards [eventually_ge_atTop S] with t ht
    have htp : 0<t := lt_of_lt_of_le (by linarith [hT,hTS] : 0<S) ht
    have hs : 0<Real.sqrt t := Real.sqrt_pos.mpr htp
    have hmass : 0 < spectralScalarMass (q t) := hm.trans_le (hbound t ht).2
    change ‖spectralScalarFlux (q t)/(Real.sqrt t*spectralScalarMass (q t))‖≤_
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos hs hmass),hflux t ht]
    calc
      _ ≤ |J|/(Real.sqrt t*m) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hs hm)
          (mul_le_mul_of_nonneg_left (hbound t ht).2 hs.le)
      _ = _ := by ring
  have hz := spectralAirySlope_tendsto_one q T hT hq hD hJ
  have hzc : Tendsto (fun t => (spectralAirySlope q t : ℂ)) atTop (𝓝 1) := by
    exact (Complex.continuous_ofReal.tendsto 1).comp hz
  have hec : Tendsto (fun t => (eta t : ℂ)) atTop (𝓝 0) := by
    exact (Complex.continuous_ofReal.tendsto 0).comp heta
  have hsum : Tendsto (fun t => (spectralAirySlope q t : ℂ)+Complex.I*(eta t : ℂ)) atTop (𝓝 1) := by
    simpa only [mul_zero,add_zero] using hzc.add (hec.const_mul Complex.I)
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop S] with t ht
  have htp : 0<t := lt_of_lt_of_le (by linarith [hT,hTS] : 0<S) ht
  have hqt : (q t).1≠0 := spectralScalarFlux_ne_zero_value (q t) (by rw [hflux t ht]; exact hJ)
  exact (spectralScalarRatio_components (q t) (Real.sqrt t) (Real.sqrt_pos.mpr htp).ne' hqt).symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralShellNorm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scaled value/derivative norm in the fixed-shell transfer estimate.
Here `k` is the square root of the regularized frequency magnitude. -/

namespace DefocusingNLS

theorem spectralShellNorm_nonneg (k : ℝ) (hk : 0≤ k) (u : ℂ × ℂ) :
    0≤ spectralShellNorm k u := by
  exact add_nonneg (mul_nonneg hk (norm_nonneg _))
    (mul_nonneg (inv_nonneg.mpr hk) (norm_nonneg _))

theorem spectralShellNorm_smul (k : ℝ) (c : ℂ) (u : ℂ × ℂ) :
    spectralShellNorm k (c • u)=‖c‖*spectralShellNorm k u := by
  simp only [spectralShellNorm,Prod.smul_fst,Prod.smul_snd,norm_smul]
  ring

theorem spectralShellNorm_add_le (k : ℝ) (hk : 0≤ k) (u v : ℂ × ℂ) :
    spectralShellNorm k (u+v)≤ spectralShellNorm k u+spectralShellNorm k v := by
  dsimp only [spectralShellNorm,Prod.fst_add,Prod.snd_add]
  calc
    _ ≤ k*(‖u.1‖+‖v.1‖)+k⁻¹*(‖u.2‖+‖v.2‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_add_le _ _) hk)
        (mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hk))
    _ = _ := by ring

theorem spectralShellNorm_value (k : ℝ) (hk : 0<k) (u : ℂ × ℂ) :
    ‖u.1‖ ≤ spectralShellNorm k u/k := by
  apply (le_div_iff₀ hk).mpr
  dsimp only [spectralShellNorm]
  nlinarith [mul_nonneg (inv_nonneg.mpr hk.le) (norm_nonneg u.2)]

theorem spectralShellNorm_slope (k : ℝ) (hk : 0<k) (u : ℂ × ℂ) :
    ‖u.2‖ ≤ k*spectralShellNorm k u := by
  dsimp only [spectralShellNorm]
  have he : k*k⁻¹=1 := mul_inv_cancel₀ hk.ne'
  rw [mul_add,← mul_assoc k k⁻¹,he,one_mul]
  exact le_add_of_nonneg_left (by positivity)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralShellGreenBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two action factors in the scalar Green kernel stay in their own channel.
No comparison between the actions of distinct channels is needed. -/

namespace DefocusingNLS

private theorem action_ratio (C c k H A B : ℝ)
    (hc : c≠0) (hk : k≠0) :
    (C*Real.exp A/k)/(c*Real.exp H)*(C*Real.exp (H-B))=
      C^2/(c*k)*Real.exp (A-B) := by
  have he : Real.exp A*Real.exp (H-B)=Real.exp H*Real.exp (A-B) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  field_simp
  linear_combination C^2*he

theorem spectralShellNorm_green_factor (kr kt C c HR Hr Ht : ℝ)
    (hkr : 0≤ kr) (hkt : 0<kt) (hC : 0≤ C) (hc : 0 < c)
    (D U : ℂ × ℂ) (W : ℂ)
    (hD : spectralShellNorm kr D≤ C*Real.exp (HR-Hr))
    (hU : spectralShellNorm kt U≤ C*Real.exp Ht)
    (hW : c*Real.exp HR≤‖W‖) :
    spectralShellNorm kr ((U.1/W) • D)≤ C^2/(c*kt)*Real.exp (Ht-Hr) := by
  have hw : 0<‖W‖ := lt_of_lt_of_le (mul_pos hc (Real.exp_pos _)) hW
  have hD0 := spectralShellNorm_nonneg kr hkr D
  have hU0 := spectralShellNorm_nonneg kt hkt.le U
  have hv := spectralShellNorm_value kt hkt U
  rw [spectralShellNorm_smul,norm_div]
  calc
    _ ≤ (spectralShellNorm kt U/kt)/‖W‖*spectralShellNorm kr D := by
      gcongr
    _ ≤ (C*Real.exp Ht/kt)/(c*Real.exp HR)*(C*Real.exp (HR-Hr)) := by
      gcongr
    _ = _ := action_ratio C c kt HR Ht Hr hc.ne' hkt.ne'

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarTransferKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The initial-value transfer kernel of an approximate scalar frame.
Its exponential factor involves only the difference of the same channel's action. -/

namespace DefocusingNLS

theorem spectralShellNorm_neg (k : ℝ) (u : ℂ × ℂ) :
    spectralShellNorm k (-u)=spectralShellNorm k u := by
  simp only [spectralShellNorm,Prod.fst_neg,Prod.snd_neg,norm_neg]

theorem spectralShellNorm_sub_le (k : ℝ) (hk : 0≤ k) (u v : ℂ × ℂ) :
    spectralShellNorm k (u-v)≤ spectralShellNorm k u+spectralShellNorm k v := by
  simpa only [sub_eq_add_neg,spectralShellNorm_neg] using spectralShellNorm_add_le k hk u (-v)

theorem spectralScalarTransferKernel_bound
    (D U : ℝ → ℂ × ℂ) (W : ℂ) (kr kt C c Hr Ht r t : ℝ)
    (hkr : 0≤ kr) (hkt : 0<kt) (hC : 0≤ C) (hc : 0 < c) (hW : c≤‖W‖)
    (hDr : spectralShellNorm kr (D r)≤ C*Real.exp Hr)
    (hDt : spectralShellNorm kt (D t)≤ C*Real.exp Ht)
    (hUr : spectralShellNorm kr (U r)≤ C*Real.exp (-Hr))
    (hUt : spectralShellNorm kt (U t)≤ C*Real.exp (-Ht)) :
    spectralShellNorm kr (spectralScalarTransferKernel D U W r t)≤
      (2*C^2/(c*kt))*Real.exp |Hr-Ht| := by
  have hW0 : c*Real.exp 0≤‖W‖ := by simpa only [Real.exp_zero,mul_one] using hW
  have hfirst := spectralShellNorm_green_factor kr kt C c 0 Hr Ht hkr hkt hC hc
    (U r) (D t) W (by simpa only [zero_sub] using hUr) hDt hW0
  have hsecond := spectralShellNorm_green_factor kr kt C c 0 (-Hr) (-Ht) hkr hkt hC hc
    (D r) (U t) W (by simpa only [zero_sub,neg_neg] using hDr) hUt hW0
  have hc0 : 0≤ C^2/(c*kt) := by positivity
  have h1 : Ht-Hr≤|Hr-Ht| := by simpa only [abs_sub_comm] using le_abs_self (Ht-Hr)
  have h2 : -Ht- -Hr≤|Hr-Ht| := by linarith [le_abs_self (Hr-Ht)]
  calc
    _ ≤ spectralShellNorm kr (((D t).1/W) • U r)+
        spectralShellNorm kr (((U t).1/W) • D r) := spectralShellNorm_sub_le kr hkr _ _
    _ ≤ C^2/(c*kt)*Real.exp (Ht-Hr)+C^2/(c*kt)*Real.exp (-Ht- -Hr) :=
      add_le_add hfirst hsecond
    _ ≤ C^2/(c*kt)*Real.exp |Hr-Ht|+C^2/(c*kt)*Real.exp |Hr-Ht| :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hc0)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hc0)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarInitialBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The homogeneous term in variation of constants is controlled in the same
weighted norm as the forcing kernel. -/

namespace DefocusingNLS

theorem spectralScalarWronskian_shell_bound (k : ℝ) (hk : 0<k) (u v : ℂ × ℂ) :
    ‖spectralScalarWronskian u v‖≤ spectralShellNorm k u*spectralShellNorm k v := by
  have he : spectralShellNorm k u*spectralShellNorm k v=
      k^2*‖u.1‖*‖v.1‖+‖u.1‖*‖v.2‖+‖u.2‖*‖v.1‖+
        k⁻¹^2*‖u.2‖*‖v.2‖ := by
    dsimp only [spectralShellNorm]
    field_simp
    ring
  have hb : ‖spectralScalarWronskian u v‖≤‖u.1‖*‖v.2‖+‖u.2‖*‖v.1‖ := by
    simpa only [spectralScalarWronskian,norm_mul] using norm_sub_le (u.1*v.2) (u.2*v.1)
  rw [he]
  have h₁ : 0≤k^2*‖u.1‖*‖v.1‖ := by positivity
  have h₂ : 0≤k⁻¹^2*‖u.2‖*‖v.2‖ := by positivity
  linarith

theorem spectralScalarInitialTerm_bound
    (D U : ℝ → ℂ × ℂ) (W : ℂ) (q : ℂ × ℂ)
    (kr kt C c Hr Ht r t : ℝ)
    (hkr : 0≤ kr) (hkt : 0<kt) (hC : 0≤ C) (hc : 0 < c) (hW : c≤‖W‖)
    (hDr : spectralShellNorm kr (D r)≤ C*Real.exp Hr)
    (hDt : spectralShellNorm kt (D t)≤ C*Real.exp Ht)
    (hUr : spectralShellNorm kr (U r)≤ C*Real.exp (-Hr))
    (hUt : spectralShellNorm kt (U t)≤ C*Real.exp (-Ht)) :
    spectralShellNorm kr ((spectralScalarWronskian q (U t)/W) • D r+
      (spectralScalarWronskian (D t) q/W) • U r)≤
      (2*C^2/c)*Real.exp |Hr-Ht| * spectralShellNorm kt q := by
  have hW0 : 0<‖W‖ := hc.trans_le hW
  have hn := spectralShellNorm_nonneg kt hkt.le q
  have hd0 := spectralShellNorm_nonneg kr hkr (D r)
  have hu0 := spectralShellNorm_nonneg kr hkr (U r)
  have hU0 := spectralShellNorm_nonneg kt hkt.le (U t)
  have hD0 := spectralShellNorm_nonneg kt hkt.le (D t)
  have hexp1 : Hr-Ht≤|Hr-Ht| := le_abs_self _
  have hexp2 : Ht-Hr≤|Hr-Ht| := by simpa only [abs_sub_comm] using le_abs_self (Ht-Hr)
  have hfirst : (spectralShellNorm kt q*spectralShellNorm kt (U t))/‖W‖*
      spectralShellNorm kr (D r)≤ C^2/c*Real.exp (Hr-Ht)*spectralShellNorm kt q := by
    calc
      _ ≤ (spectralShellNorm kt q*(C*Real.exp (-Ht)))/c*(C*Real.exp Hr) := by gcongr
      _ = _ := by rw [Real.exp_sub,Real.exp_neg]; field_simp
  have hsecond : (spectralShellNorm kt (D t)*spectralShellNorm kt q)/‖W‖*
      spectralShellNorm kr (U r)≤ C^2/c*Real.exp (Ht-Hr)*spectralShellNorm kt q := by
    calc
      _ ≤ ((C*Real.exp Ht)*spectralShellNorm kt q)/c*(C*Real.exp (-Hr)) := by gcongr
      _ = _ := by rw [Real.exp_sub,Real.exp_neg]; field_simp
  calc
    _ ≤ spectralShellNorm kr ((spectralScalarWronskian q (U t)/W) • D r)+
        spectralShellNorm kr ((spectralScalarWronskian (D t) q/W) • U r) :=
      spectralShellNorm_add_le kr hkr _ _
    _ = ‖spectralScalarWronskian q (U t)‖/‖W‖*spectralShellNorm kr (D r)+
        ‖spectralScalarWronskian (D t) q‖/‖W‖*spectralShellNorm kr (U r) := by
      rw [spectralShellNorm_smul,spectralShellNorm_smul,norm_div,norm_div]
    _ ≤ (spectralShellNorm kt q*spectralShellNorm kt (U t))/‖W‖*spectralShellNorm kr (D r)+
        (spectralShellNorm kt (D t)*spectralShellNorm kt q)/‖W‖*spectralShellNorm kr (U r) := by
      gcongr
      · exact spectralScalarWronskian_shell_bound kt hkt _ _
      · exact spectralScalarWronskian_shell_bound kt hkt _ _
    _ ≤ C^2/c*Real.exp (Hr-Ht)*spectralShellNorm kt q+
        C^2/c*Real.exp (Ht-Hr)*spectralShellNorm kt q := add_le_add hfirst hsecond
    _ ≤ C^2/c*Real.exp |Hr-Ht| * spectralShellNorm kt q+
        C^2/c*Real.exp |Hr-Ht| * spectralShellNorm kt q := by gcongr
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGrowingProjection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A relative growing-coefficient margin follows from a slope near the
positive real branch. The bound is independent of the observation point. -/

namespace DefocusingNLS

theorem spectralGrowingCoefficient_margin (k delta : ℝ) (hk : 0<k) (hdelta : 0≤delta)
    (u : ℂ × ℂ)
    (hnear : ‖u.2-((k^2 : ℝ) : ℂ)*u.1‖≤(k^2/2)*‖u.1‖) :
    (1/4 : ℝ)*spectralShellNorm k u≤‖spectralGrowingCoefficient k delta u‖ := by
  let e := u.2-((k^2 : ℝ) : ℂ)*u.1
  let v := u.2+((k^2+delta : ℝ) : ℂ)*u.1
  have hlow : (2*k^2+delta)*‖u.1‖≤‖v‖+‖e‖ := by
    have he : ((2*k^2+delta : ℝ) : ℂ)*u.1=v-e := by
      dsimp only [v,e]
      push_cast
      ring
    have hh := norm_sub_le v e
    rw [← he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hh
    exact hh
  have hhi : ‖u.2‖≤‖e‖+k^2*‖u.1‖ := by
    have he : u.2=e+((k^2 : ℝ) : ℂ)*u.1 := by dsimp only [e] <;> ring
    have hh := norm_add_le e (((k^2 : ℝ) : ℂ)*u.1)
    rw [← he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg k)] at hh
    exact hh
  have hc : ‖spectralGrowingCoefficient k delta u‖=‖v‖/(2*k) := by
    dsimp only [spectralGrowingCoefficient,v]
    rw [norm_div,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk]
  rw [hc]
  apply (le_div_iff₀ (by positivity : 0<2*k)).mpr
  have hN : k*spectralShellNorm k u=k^2*‖u.1‖+‖u.2‖ := by
    dsimp only [spectralShellNorm]
    field_simp
  have hδ : 0≤delta*‖u.1‖ := mul_nonneg hdelta (norm_nonneg _)
  have hpos : 0≤k^2*‖u.1‖ := by positivity
  change ‖e‖≤k^2/2*‖u.1‖ at hnear
  nlinarith [hN]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralAiryGrowingMargin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The growing coefficient occupies a fixed fraction of the normalized Airy
Cauchy data at every sufficiently late observation point. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralAiry_eventual_growing_margin
    (q : ℝ → ℂ × ℂ) (T : ℝ) (hT : 1≤T)
    (hq : ContinuousOn q (Ici T))
    (hD : ∀ t, T≤t → HasDerivAt q (spectralScalarField (-(t : ℂ)) (q t)) t)
    (hJ : spectralScalarFlux (q T)≠0) :
    ∀ᶠ t : ℝ in atTop,
      (1/4 : ℝ)*spectralShellNorm (Real.sqrt (Real.sqrt t)) (q t)≤
        ‖spectralGrowingCoefficient (Real.sqrt (Real.sqrt t)) (1/(4*t)) (q t)‖ := by
  have hl := spectralAiry_complex_slope_tendsto q T hT hq hD hJ
  have hn := tendsto_iff_norm_sub_tendsto_zero.mp hl
  filter_upwards [eventually_ge_atTop T,
    hn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1/2))] with t ht hnear
  have ht0 : 0<t := by linarith
  have hs : 0<Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hk : 0<Real.sqrt (Real.sqrt t) := Real.sqrt_pos.mpr hs
  have hJt : spectralScalarFlux (q t)≠0 := by
    rw [spectralScalarFlux_const T t q (fun x => -x) (hq.mono (fun _ hx => hx.1))
      (fun x hx => by simpa only [Complex.ofReal_neg] using hD x hx.1.le) t ⟨ht,le_rfl⟩]
    exact hJ
  have hqt := spectralScalarFlux_ne_zero_value (q t) hJt
  have hsC : (Real.sqrt t : ℂ)≠0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have he : (q t).2-(Real.sqrt t : ℂ)*(q t).1=
      ((q t).2/((Real.sqrt t : ℂ)*(q t).1)-1)*((Real.sqrt t : ℂ)*(q t).1) := by
    field_simp
  have hb : ‖(q t).2-(Real.sqrt t : ℂ)*(q t).1‖≤(Real.sqrt t/2)*‖(q t).1‖ := by
    rw [he,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    calc
      _ ≤ (1/2 : ℝ)*(Real.sqrt t*‖(q t).1‖) :=
        mul_le_mul_of_nonneg_right hnear.le (mul_nonneg hs.le (norm_nonneg _))
      _ = _ := by ring
  apply spectralGrowingCoefficient_margin _ _ hk (by positivity) (q t)
  simpa only [Real.sq_sqrt hs.le] using hb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarGreenRepresentation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Mixed endpoint variation of constants. Every actual scalar solution is
recovered from its left outgoing coefficient, right Dirichlet coefficient,
and the Green integral, without a separate uniqueness assumption. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalarWronskian_forced
    (D U : ℝ → ℂ × ℂ) (V f g : ℂ) (r : ℝ)
    (hD : HasDerivAt D (spectralScalarField V (D r)+(0,f)) r)
    (hU : HasDerivAt U (spectralScalarField V (U r)+(0,g)) r) :
    HasDerivAt (fun t => spectralScalarWronskian (D t) (U t))
      ((D r).1*g-f*(U r).1) r := by
  have hD₁ := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hD
  have hD₂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hD
  have hU₁ := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hU
  have hU₂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hU
  apply ((hD₁.mul hU₂).sub (hD₂.mul hU₁)).congr_deriv
  dsimp only [spectralScalarField,ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd',Function.comp_apply,Prod.fst_add,Prod.snd_add]
  ring

theorem spectralScalarWronskian_decomposition (D U q : ℂ × ℂ) (W : ℂ)
    (hW : W≠0) (hdet : spectralScalarWronskian D U=W) :
    (spectralScalarWronskian q U/W) • D +
      (spectralScalarWronskian D q/W) • U=q := by
  have he : D.1*U.2-D.2*U.1=W := hdet
  apply Prod.ext
  · dsimp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul,spectralScalarWronskian]
    field_simp
    linear_combination q.1*he
  · dsimp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,spectralScalarWronskian]
    field_simp
    linear_combination q.2*he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralShellIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Integration in the scaled value/derivative norm on a finite interval. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralShellNorm_integral_le (a b k : ℝ) (hab : a≤ b) (hk : 0≤ k)
    (F : ℝ → ℂ × ℂ) (hF : ContinuousOn F (Icc a b)) :
    spectralShellNorm k (∫ t in a..b, F t)≤∫ t in a..b, spectralShellNorm k (F t) := by
  have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab hF
  have hif := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab hF.fst.norm
  have hig := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab hF.snd.norm
  have hf := (ContinuousLinearMap.fst ℝ ℂ ℂ).intervalIntegral_comp_comm hi
  have hg := (ContinuousLinearMap.snd ℝ ℂ ℂ).intervalIntegral_comp_comm hi
  change (∫ t in a..b, (F t).1)=(∫ t in a..b, F t).1 at hf
  change (∫ t in a..b, (F t).2)=(∫ t in a..b, F t).2 at hg
  dsimp only [spectralShellNorm]
  rw [← hf,← hg,intervalIntegral.integral_add (hif.const_mul k) (hig.const_mul k⁻¹),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hab) hk)
    (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm hab) (inv_nonneg.mpr hk))

theorem spectralShellNorm_integral_bound (a b k : ℝ) (hab : a≤ b) (hk : 0≤ k)
    (F : ℝ → ℂ × ℂ) (B : ℝ → ℝ)
    (hF : ContinuousOn F (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hbound : ∀ t ∈ Icc a b, spectralShellNorm k (F t)≤ B t) :
    spectralShellNorm k (∫ t in a..b, F t)≤∫ t in a..b, B t := by
  apply (spectralShellNorm_integral_le a b k hab hk F hF).trans
  have hN : ContinuousOn (fun t => spectralShellNorm k (F t)) (Icc a b) :=
    (continuousOn_const.mul hF.fst.norm).add (continuousOn_const.mul hF.snd.norm)
  exact intervalIntegral.integral_mono_on hab
    (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab hN)
    (ContinuousOn.intervalIntegrable_of_Icc (μ := volume) hab hB) hbound

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarDuhamel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Initial-value variation of constants on a closed shell. The frame and the
solution need differential equations only in the interior. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalarDuhamel_representation
    (R E : ℝ) (D U q : ℝ → ℂ × ℂ) (V f : ℝ → ℂ) (W : ℂ)
    (hDc : ContinuousOn D (Icc R E)) (hUc : ContinuousOn U (Icc R E))
    (hqc : ContinuousOn q (Icc R E)) (hfc : ContinuousOn f (Icc R E))
    (hW : W≠0) (hdet : ∀ t ∈ Icc R E, spectralScalarWronskian (D t) (U t)=W)
    (hD : ∀ t ∈ Ioo R E, HasDerivAt D (spectralScalarField (V t) (D t)) t)
    (hU : ∀ t ∈ Ioo R E, HasDerivAt U (spectralScalarField (V t) (U t)) t)
    (hq : ∀ t ∈ Ioo R E, HasDerivAt q (spectralScalarField (V t) (q t)+(0,f t)) t)
    (r : ℝ) (hr : r ∈ Icc R E) :
    q r=(spectralScalarWronskian (q R) (U R)/W) • D r +
      (spectralScalarWronskian (D R) (q R)/W) • U r +
      spectralScalarDuhamelIntegral R D U W f r := by
  let A := fun t => spectralScalarWronskian (D t) (q t)/W
  let B := fun t => spectralScalarWronskian (q t) (U t)/W
  have hAc : ContinuousOn A (Icc R E) := by dsimp only [A,spectralScalarWronskian]; fun_prop
  have hBc : ContinuousOn B (Icc R E) := by dsimp only [B,spectralScalarWronskian]; fun_prop
  have hAD (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt A ((D t).1*f t/W) t := by
    have hd : HasDerivAt D (spectralScalarField (V t) (D t)+(0,0)) t := by
      simpa only [Prod.mk_zero_zero,add_zero] using hD t ht
    simpa only [zero_mul,sub_zero] using
      (spectralScalarWronskian_forced D q (V t) 0 (f t) t hd (hq t ht)).div_const W
  have hBD (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt B (-((U t).1*f t/W)) t := by
    have hu : HasDerivAt U (spectralScalarField (V t) (U t)+(0,0)) t := by
      simpa only [Prod.mk_zero_zero,add_zero] using hU t ht
    apply ((spectralScalarWronskian_forced q U (V t) (f t) 0 t (hq t ht) hu).div_const W).congr_deriv
    ring
  have hs : Icc R r ⊆ Icc R E := Icc_subset_Icc le_rfl hr.2
  have hiA := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 (hAc.mono hs)
    (fun t ht => hAD t ⟨ht.1,ht.2.trans_le hr.2⟩)
    (ContinuousOn.intervalIntegrable_of_Icc hr.1 (((hDc.fst.mul hfc).div_const W).mono hs))
  have hiB := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 (hBc.mono hs)
    (fun t ht => hBD t ⟨ht.1,ht.2.trans_le hr.2⟩)
    (ContinuousOn.intervalIntegrable_of_Icc hr.1 ((((hUc.fst.mul hfc).div_const W).neg).mono hs))
  rw [intervalIntegral.integral_neg] at hiB
  have ha : A r=A R+∫ t in R..r, (D t).1*f t/W := by linear_combination -hiA
  have hb : B r=B R-∫ t in R..r, (U t).1*f t/W := by linear_combination -hiB
  have he := spectralScalarWronskian_decomposition (D r) (U r) (q r) W hW (hdet r hr)
  change B r • D r+A r • U r=q r at he
  rw [ha,hb] at he
  rw [← he]
  dsimp only [A,B,spectralScalarDuhamelIntegral]
  module

theorem spectralScalarDuhamelIntegral_eq_integral
    (R r : ℝ) (hr : R≤ r) (D U : ℝ → ℂ × ℂ) (W : ℂ) (f : ℝ → ℂ)
    (hD : ContinuousOn D (Icc R r)) (hU : ContinuousOn U (Icc R r))
    (hf : ContinuousOn f (Icc R r)) :
    spectralScalarDuhamelIntegral R D U W f r=
      ∫ t in R..r, (f t) • spectralScalarTransferKernel D U W r t := by
  have hA : IntervalIntegrable (fun t => ((D t).1*f t/W) • U r) volume R r :=
    ContinuousOn.intervalIntegrable_of_Icc hr (((hD.fst.mul hf).div_const W).smul continuousOn_const)
  have hB : IntervalIntegrable (fun t => ((U t).1*f t/W) • D r) volume R r :=
    ContinuousOn.intervalIntegrable_of_Icc hr (((hU.fst.mul hf).div_const W).smul continuousOn_const)
  have he (t : ℝ) : (f t) • spectralScalarTransferKernel D U W r t=
      ((D t).1*f t/W) • U r-((U t).1*f t/W) • D r := by
    dsimp only [spectralScalarTransferKernel]
    rw [smul_sub,smul_smul,smul_smul]
    congr 1 <;> congr 1 <;> ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub hA hB,intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralDuhamelEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A weighted estimate for the actual Duhamel integral, with its same-channel
exponential factor retained for the subsequent Gronwall step. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalarDuhamelIntegral_bound (R r kr : ℝ) (hr : R≤ r) (hk : 0≤ kr)
    (D U : ℝ → ℂ × ℂ) (W : ℂ) (f : ℝ → ℂ) (B : ℝ → ℝ)
    (hD : ContinuousOn D (Icc R r)) (hU : ContinuousOn U (Icc R r))
    (hf : ContinuousOn f (Icc R r)) (hB : ContinuousOn B (Icc R r))
    (hbound : ∀ t ∈ Icc R r, spectralShellNorm kr (spectralScalarTransferKernel D U W r t)≤ B t) :
    spectralShellNorm kr (spectralScalarDuhamelIntegral R D U W f r)≤
      ∫ t in R..r, B t*‖f t‖ := by
  rw [spectralScalarDuhamelIntegral_eq_integral R r hr D U W f hD hU hf]
  have hK : ContinuousOn (fun t => spectralScalarTransferKernel D U W r t) (Icc R r) :=
    ((hD.fst.div_const W).smul continuousOn_const).sub
      ((hU.fst.div_const W).smul continuousOn_const)
  apply spectralShellNorm_integral_bound R r kr hr hk _ _ (hf.smul hK) (hB.mul hf.norm)
  intro t ht
  change spectralShellNorm kr ((f t) • spectralScalarTransferKernel D U W r t)≤ B t*‖f t‖
  rw [spectralShellNorm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)

theorem spectralScalarDuhamelIntegral_residual_bound
    (R r A : ℝ) (hr : R≤ r) (hA : 0≤ A)
    (D U q : ℝ → ℂ × ℂ) (W : ℂ) (e : ℝ → ℂ) (k H : ℝ → ℝ)
    (hD : ContinuousOn D (Icc R r)) (hU : ContinuousOn U (Icc R r))
    (hq : ContinuousOn q (Icc R r)) (he : ContinuousOn e (Icc R r))
    (hk : ContinuousOn k (Icc R r)) (hH : ContinuousOn H (Icc R r))
    (hk0 : ∀ t ∈ Icc R r, 0<k t)
    (hbound : ∀ t ∈ Icc R r,
      spectralShellNorm (k r) (spectralScalarTransferKernel D U W r t)≤
        A/k t*Real.exp (H r-H t)) :
    spectralShellNorm (k r) (spectralScalarDuhamelIntegral R D U W (fun t => e t*(q t).1) r)≤
      ∫ t in R..r, (A*‖e t‖/(k t)^2)*Real.exp (H r-H t)*spectralShellNorm (k t) (q t) := by
  have hkc : ContinuousOn (fun t => A/k t*Real.exp (H r-H t)) (Icc R r) :=
    (continuousOn_const.div hk (fun t ht => (hk0 t ht).ne')).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.sub hH))
  have hb := spectralScalarDuhamelIntegral_bound R r (k r) hr (hk0 r ⟨hr,le_rfl⟩).le
    D U W (fun t => e t*(q t).1) _ hD hU (he.mul hq.fst) hkc hbound
  apply hb.trans
  have hN : ContinuousOn (fun t => spectralShellNorm (k t) (q t)) (Icc R r) :=
    (hk.mul hq.fst.norm).add (hk.inv₀ (fun t ht => (hk0 t ht).ne') |>.mul hq.snd.norm)
  have hright : ContinuousOn
      (fun t => (A*‖e t‖/(k t)^2)*Real.exp (H r-H t)*spectralShellNorm (k t) (q t)) (Icc R r) :=
    (((continuousOn_const.mul he.norm).div (hk.pow 2) (fun t ht => pow_ne_zero _ (hk0 t ht).ne')).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.sub hH))).mul hN
  apply intervalIntegral.integral_mono_on hr
    (ContinuousOn.intervalIntegrable_of_Icc hr (hkc.mul (he.mul hq.fst).norm))
    (ContinuousOn.intervalIntegrable_of_Icc hr hright)
  intro t ht
  dsimp only [Pi.mul_apply]
  have hkt := hk0 t ht
  rw [norm_mul]
  calc
    _ ≤ (A/k t*Real.exp (H r-H t))*(‖e t‖*(spectralShellNorm (k t) (q t)/k t)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left (spectralShellNorm_value (k t) (hk0 t ht) (q t)) (norm_nonneg _)
    _ = _ := by field_simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPerturbedTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A true solution is bounded by an explicitly constructed approximate frame.
The loss is the exponential of the integral of its scaled residual. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectral_perturbed_transfer
    (R E C c : ℝ) (hRE : R≤ E) (hC : 0≤ C) (hc : 0 < c)
    (D U q : ℝ → ℂ × ℂ) (V e : ℝ → ℂ) (W : ℂ) (k H : ℝ → ℝ)
    (hDc : ContinuousOn D (Icc R E)) (hUc : ContinuousOn U (Icc R E))
    (hqc : ContinuousOn q (Icc R E)) (hec : ContinuousOn e (Icc R E))
    (hkc : ContinuousOn k (Icc R E)) (hHc : ContinuousOn H (Icc R E))
    (hk : ∀ t ∈ Icc R E, 0<k t) (hH : MonotoneOn H (Icc R E))
    (hW : c≤‖W‖) (hdet : ∀ t ∈ Icc R E, spectralScalarWronskian (D t) (U t)=W)
    (hD : ∀ t ∈ Ioo R E, HasDerivAt D (spectralScalarField (V t) (D t)) t)
    (hU : ∀ t ∈ Ioo R E, HasDerivAt U (spectralScalarField (V t) (U t)) t)
    (hq : ∀ t ∈ Ioo R E, HasDerivAt q
      (spectralScalarField (V t) (q t)+(0,e t*(q t).1)) t)
    (hDb : ∀ t ∈ Icc R E, spectralShellNorm (k t) (D t)≤ C*Real.exp (H t))
    (hUb : ∀ t ∈ Icc R E, spectralShellNorm (k t) (U t)≤ C*Real.exp (-H t)) :
    ∀ r ∈ Icc R E, spectralShellNorm (k r) (q r)≤
      (2*C^2/c)*spectralShellNorm (k R) (q R)*
        Real.exp (H r-H R+∫ t in R..r, (2*C^2/c)*‖e t‖/(k t)^2) := by
  let A := 2*C^2/c
  let X := fun r => spectralShellNorm (k r) (q r)
  let g := fun r => A*‖e r‖/(k r)^2
  have hA : 0≤ A := by dsimp only [A] <;> positivity
  have hX : ContinuousOn X (Icc R E) :=
    (hkc.mul hqc.fst.norm).add ((hkc.inv₀ (fun t ht => (hk t ht).ne')).mul hqc.snd.norm)
  have hg : ContinuousOn g (Icc R E) :=
    (continuousOn_const.mul hec.norm).div (hkc.pow 2) (fun t ht => pow_ne_zero _ (hk t ht).ne')
  have hg0 (t : ℝ) (ht : t ∈ Icc R E) : 0≤ g t := by dsimp only [g] <;> positivity
  have hW0 : W≠0 := norm_pos_iff.mp (hc.trans_le hW)
  have hRI : R ∈ Icc R E := ⟨le_rfl,hRE⟩
  have hbound (r : ℝ) (hr : r ∈ Icc R E) :
      X r≤ (A*X R)*Real.exp (H r-H R)+
        ∫ t in R..r, g t*Real.exp ((H r-H R)-(H t-H R))*X t := by
    have hs : Icc R r ⊆ Icc R E := Icc_subset_Icc le_rfl hr.2
    have hi := spectralScalarInitialTerm_bound D U W (q R)
      (k r) (k R) C c (H r) (H R) r R (hk r hr).le (hk R hRI) hC hc hW
      (hDb r hr) (hDb R hRI) (hUb r hr) (hUb R hRI)
    rw [abs_of_nonneg (sub_nonneg.mpr (hH hRI hr hr.1))] at hi
    have hker (t : ℝ) (ht : t ∈ Icc R r) :
        spectralShellNorm (k r) (spectralScalarTransferKernel D U W r t)≤
          A/k t*Real.exp (H r-H t) := by
      have hh := spectralScalarTransferKernel_bound D U W (k r) (k t) C c (H r) (H t)
        r t (hk r hr).le (hk t (hs ht)) hC hc hW
        (hDb r hr) (hDb t (hs ht)) (hUb r hr) (hUb t (hs ht))
      rw [abs_of_nonneg (sub_nonneg.mpr (hH (hs ht) hr ht.2))] at hh
      convert hh using 1
      all_goals try with_reducible_and_instances rfl
      dsimp only [A]
      ring
    have hd := spectralScalarDuhamelIntegral_residual_bound R r A hr.1 hA D U q W e k H
      (hDc.mono hs) (hUc.mono hs) (hqc.mono hs) (hec.mono hs)
      (hkc.mono hs) (hHc.mono hs) (fun t ht => hk t (hs ht)) hker
    have heq := spectralScalarDuhamel_representation R E D U q V
      (fun t => e t*(q t).1) W hDc hUc hqc (hec.mul hqc.fst) hW0 hdet hD hU hq r hr
    calc
      X r ≤ spectralShellNorm (k r)
          ((spectralScalarWronskian (q R) (U R)/W) • D r+
            (spectralScalarWronskian (D R) (q R)/W) • U r)+
          spectralShellNorm (k r) (spectralScalarDuhamelIntegral R D U W (fun t => e t*(q t).1) r) := by
        change spectralShellNorm (k r) (q r)≤ _
        rw [heq]
        exact spectralShellNorm_add_le (k r) (hk r hr).le _ _
      _ ≤ _ := by
        have hdelta (t : ℝ) : (H r-H R)-(H t-H R)=H r-H t := by ring
        simpa only [A,g,X,hdelta,mul_assoc,mul_left_comm,mul_comm] using add_le_add hi hd
  exact spectral_action_gronwall R E (A*X R) hRE X g (fun r => H r-H R)
    hX hg (hHc.sub continuousOn_const) hg0 hbound

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarFiniteExistence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Existence of the scalar comparison solutions on every compact interval,
using the weighted Picard construction. -/

open Set
namespace DefocusingNLS

theorem spectralScalarField_lipschitz (V : ℂ) (u v : ℂ × ℂ) :
    ‖spectralScalarField V u-spectralScalarField V v‖≤(1+‖V‖)*‖u-v‖ := by
  have hfst : ‖u.1-v.1‖≤‖u-v‖ := norm_fst_le (u-v)
  have hsnd : ‖u.2-v.2‖≤‖u-v‖ := norm_snd_le (u-v)
  have he : -V*u.1- -V*v.1= -V*(u.1-v.1) := by ring
  change max ‖u.2-v.2‖ ‖-V*u.1- -V*v.1‖≤_
  rw [he,norm_mul,norm_neg]
  apply max_le
  · nlinarith [mul_nonneg (norm_nonneg V) (norm_nonneg (u-v))]
  · have hh := mul_le_mul_of_nonneg_left hfst (norm_nonneg V)
    nlinarith [norm_nonneg (u-v)]

theorem spectralScalar_finite_exists (a b B : ℝ) (hab : a≤b) (hB : 0≤B)
    (V : ℝ → ℂ) (hV : Continuous V) (hbound : ∀ r ∈ Icc a b, ‖V r‖≤B)
    (x : ℂ × ℂ) :
    ∃ q : ℝ → ℂ × ℂ, Continuous q ∧ q a=x ∧
      ∀ r ∈ Icc a b, HasDerivAt q (spectralScalarField (V r) (q r)) r := by
  have hT : 0≤b-a := sub_nonneg.mpr hab
  have hF (t : Icc (0 : ℝ) (b-a)) (u v : ℂ × ℂ) :
      ‖spectralScalarFiniteField a (b-a) V hV (t,u)-spectralScalarFiniteField a (b-a) V hV (t,v)‖≤
        (1+B)*‖u-v‖ := by
    apply (spectralScalarField_lipschitz (V (a+t)) u v).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have ht : a+(t : ℝ) ∈ Icc a b := by constructor <;> linarith [t.2.1,t.2.2]
    linarith [hbound _ ht]
  obtain ⟨z,hz,hz0,hzd⟩ := exists_radial_finite_solution (b-a) hT
    (spectralScalarFiniteField a (b-a) V hV) (1+B) (by positivity) hF x
  refine ⟨fun r => z (r-a),hz.comp (continuous_id.sub continuous_const),?_,?_⟩
  · simpa only [sub_self] using hz0
  · intro r hr
    have ht : r-a ∈ Icc (0 : ℝ) (b-a) := by constructor <;> linarith [hr.1,hr.2]
    have hd := (hzd (r-a) ht).scomp r ((hasDerivAt_id r).sub_const a)
    simp only [Function.comp_def,one_smul,id_eq] at hd
    change HasDerivAt (fun t => z (t-a)) (spectralScalarField (V (a+(r-a))) (z (r-a))) r at hd
    simpa only [show a+(r-a)=r by ring] using hd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarLocalExistence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Scalar comparison solutions need only local coefficient continuity on the
interval under consideration. The coefficient is extended by clamping. -/

open Set
namespace DefocusingNLS

theorem spectralScalar_local_exists (a b : ℝ) (hab : a≤ b)
    (V : ℝ → ℂ) (hV : ContinuousOn V (Icc a b)) (x : ℂ × ℂ) :
    ∃ q : ℝ → ℂ × ℂ, Continuous q ∧ q a=x ∧
      ∀ r ∈ Icc a b, HasDerivAt q (spectralScalarField (V r) (q r)) r := by
  let W := fun r : ℝ => V (projIcc a b hab r)
  have hW : Continuous W := hV.domRestrict.comp continuous_projIcc
  have hWeq (r : ℝ) (hr : r ∈ Icc a b) : W r=V r := by
    simp only [W,projIcc_of_mem _ hr]
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  have hbound (r : ℝ) (hr : r ∈ Icc a b) : ‖W r‖≤ max B 0 := by
    rw [hWeq r hr]
    exact (hB r hr).trans (le_max_left _ _)
  obtain ⟨q,hq,hqa,hqd⟩ := spectralScalar_finite_exists a b (max B 0) hab
    (le_max_right _ _) W hW hbound x
  refine ⟨q,hq,hqa,?_⟩
  intro r hr
  simpa only [hWeq r hr] using hqd r hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarReverseTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Wronskian duality turns a forward bound for all scalar solutions into a
reverse bound. The comparison basis is constructed, not assumed. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalarWronskian_eq (a b : ℝ) (hab : a≤ b) (V : ℝ → ℂ)
    (D U : ℝ → ℂ × ℂ) (hD : ContinuousOn D (Icc a b)) (hU : ContinuousOn U (Icc a b))
    (hDD : ∀ t ∈ Ioo a b, HasDerivAt D (spectralScalarField (V t) (D t)) t)
    (hUD : ∀ t ∈ Ioo a b, HasDerivAt U (spectralScalarField (V t) (U t)) t) :
    spectralScalarWronskian (D b) (U b)=spectralScalarWronskian (D a) (U a) := by
  have hc : ContinuousOn (fun t => spectralScalarWronskian (D t) (U t)) (Icc a b) :=
    (hD.fst.mul hU.snd).sub (hD.snd.mul hU.fst)
  have hd (t : ℝ) (ht : t ∈ Ioo a b) := spectralScalarWronskian_hasDerivAt D U (V t) t
    (hDD t ht) (hUD t ht)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd
    (intervalIntegrable_const (c := (0 : ℂ)))
  simpa only [intervalIntegral.integral_zero,sub_eq_zero] using he.symm

theorem spectralScalarWronskian_coordinate_norm (k : ℝ) (hk : 0<k) (u : ℂ × ℂ) :
    spectralShellNorm k u=
      ‖spectralScalarWronskian u (0,(k : ℂ))‖+
      ‖spectralScalarWronskian ((k⁻¹ : ℂ),0) u‖ := by
  simp only [spectralShellNorm,spectralScalarWronskian,mul_zero,zero_mul,sub_zero,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,norm_inv]
  ring

theorem spectralScalar_reverse_transfer (a b ka kb C : ℝ) (hab : a≤ b)
    (hka : 0<ka) (hkb : 0<kb) (V : ℝ → ℂ) (hV : ContinuousOn V (Icc a b))
    (hforward : ∀ u : ℝ → ℂ × ℂ, ContinuousOn u (Icc a b) →
      (∀ t ∈ Ioo a b, HasDerivAt u (spectralScalarField (V t) (u t)) t) →
      spectralShellNorm kb (u b)≤ C*spectralShellNorm ka (u a))
    (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc a b))
    (hqD : ∀ t ∈ Ioo a b, HasDerivAt q (spectralScalarField (V t) (q t)) t) :
    spectralShellNorm ka (q a)≤(2*C)*spectralShellNorm kb (q b) := by
  obtain ⟨D,hD,hDa,hDD⟩ := spectralScalar_local_exists a b hab V hV ((ka⁻¹ : ℂ),0)
  obtain ⟨U,hU,hUa,hUD⟩ := spectralScalar_local_exists a b hab V hV (0,(ka : ℂ))
  have hDD' (t : ℝ) (ht : t ∈ Ioo a b) := hDD t ⟨ht.1.le,ht.2.le⟩
  have hUD' (t : ℝ) (ht : t ∈ Ioo a b) := hUD t ⟨ht.1.le,ht.2.le⟩
  have hDnorm : spectralShellNorm ka (D a)=1 := by
    rw [hDa]
    simp only [spectralShellNorm,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hka,
      norm_zero,mul_zero,add_zero,mul_inv_cancel₀ hka.ne']
  have hUnorm : spectralShellNorm ka (U a)=1 := by
    rw [hUa]
    simp only [spectralShellNorm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hka,
      norm_zero,mul_zero,zero_add,inv_mul_cancel₀ hka.ne']
  have hDb : spectralShellNorm kb (D b)≤ C := by simpa only [hDnorm,mul_one] using hforward D hD.continuousOn hDD'
  have hUb : spectralShellNorm kb (U b)≤ C := by simpa only [hUnorm,mul_one] using hforward U hU.continuousOn hUD'
  have hWqU := spectralScalarWronskian_eq a b hab V q U hq hU.continuousOn hqD hUD'
  have hWDq := spectralScalarWronskian_eq a b hab V D q hD.continuousOn hq hDD' hqD
  have hNq : 0≤ spectralShellNorm kb (q b) := spectralShellNorm_nonneg kb hkb.le _
  calc
    _ = ‖spectralScalarWronskian (q a) (U a)‖+‖spectralScalarWronskian (D a) (q a)‖ := by
      rw [hUa,hDa]
      exact spectralScalarWronskian_coordinate_norm ka hka (q a)
    _ = ‖spectralScalarWronskian (q b) (U b)‖+‖spectralScalarWronskian (D b) (q b)‖ := by rw [hWqU,hWDq]
    _ ≤ spectralShellNorm kb (q b)*spectralShellNorm kb (U b)+
        spectralShellNorm kb (D b)*spectralShellNorm kb (q b) :=
      add_le_add (spectralScalarWronskian_shell_bound kb hkb _ _)
        (spectralScalarWronskian_shell_bound kb hkb _ _)
    _ ≤ spectralShellNorm kb (q b)*C+C*spectralShellNorm kb (q b) :=
      add_le_add (mul_le_mul_of_nonneg_left hUb hNq) (mul_le_mul_of_nonneg_right hDb hNq)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralBoundedFrameTerminal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A bounded approximate oscillatory frame controls true solutions from their
terminal data. The bound uses the integrated residual, uniformly over every
subinterval. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectral_bounded_frame_terminal_bound
    (R E C c J : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (D U q : ℝ → ℂ × ℂ) (V e : ℝ → ℂ) (W : ℂ) (k : ℝ → ℝ)
    (hDc : ContinuousOn D (Icc R E)) (hUc : ContinuousOn U (Icc R E))
    (hqc : ContinuousOn q (Icc R E)) (hVc : ContinuousOn V (Icc R E))
    (hec : ContinuousOn e (Icc R E)) (hkc : ContinuousOn k (Icc R E))
    (hk : ∀ t ∈ Icc R E, 0 < k t) (hW : c ≤ ‖W‖)
    (hdet : ∀ t ∈ Icc R E, spectralScalarWronskian (D t) (U t) = W)
    (hD : ∀ t ∈ Ioo R E, HasDerivAt D (spectralScalarField (V t) (D t)) t)
    (hU : ∀ t ∈ Ioo R E, HasDerivAt U (spectralScalarField (V t) (U t)) t)
    (hq : ∀ t ∈ Ioo R E, HasDerivAt q
      (spectralScalarField (V t) (q t)+(0,e t*(q t).1)) t)
    (hDb : ∀ t ∈ Icc R E, spectralShellNorm (k t) (D t) ≤ C)
    (hUb : ∀ t ∈ Icc R E, spectralShellNorm (k t) (U t) ≤ C)
    (hJ : (∫ t in R..E, ‖e t‖/(k t)^2) ≤ J) :
    ∀ r ∈ Icc R E, spectralShellNorm (k r) (q r) ≤
      (2*(2*C^2/c)*Real.exp ((2*C^2/c)*J))*spectralShellNorm (k E) (q E) := by
  let A := 2*C^2/c
  have hA : 0 ≤ A := by dsimp only [A] <;> positivity
  intro r hr
  have hsub : Icc r E ⊆ Icc R E := Icc_subset_Icc hr.1 le_rfl
  have hRE : R ≤ E := hr.1.trans hr.2
  have hE : E ∈ Icc R E := ⟨hRE,le_rfl⟩
  have hg : ContinuousOn (fun t => ‖e t‖/(k t)^2) (Icc R E) :=
    hec.norm.div (hkc.pow 2) (fun t ht => pow_ne_zero _ (hk t ht).ne')
  have hi : (∫ t in r..E, ‖e t‖/(k t)^2) ≤ J := by
    apply le_trans _ hJ
    exact intervalIntegral.integral_mono_interval hr.1 hr.2 le_rfl
      (Filter.Eventually.of_forall (fun t => by positivity))
      (ContinuousOn.intervalIntegrable_of_Icc hRE hg)
  have hforward (u : ℝ → ℂ × ℂ) (huc : ContinuousOn u (Icc r E))
      (hu : ∀ t ∈ Ioo r E, HasDerivAt u (spectralScalarField (V t-e t) (u t)) t) :
      spectralShellNorm (k E) (u E) ≤
        (A*Real.exp (A*J))*spectralShellNorm (k r) (u r) := by
    have hu' (t : ℝ) (ht : t ∈ Ioo r E) : HasDerivAt u
        (spectralScalarField (V t) (u t)+(0,e t*(u t).1)) t := by
      apply (hu t ht).congr_deriv
      apply Prod.ext
      · simp only [spectralScalarField,Prod.fst_add,add_zero]
      · dsimp only [spectralScalarField,Prod.snd_add]
        ring
    have ht := spectral_perturbed_transfer r E C c hr.2 hC hc D U u V e W k
      (fun _ => 0) (hDc.mono hsub) (hUc.mono hsub) huc (hec.mono hsub)
      (hkc.mono hsub) continuousOn_const (fun t ht => hk t (hsub ht))
      (fun _ _ _ _ _ => le_rfl) hW (fun t ht => hdet t (hsub ht))
      (fun t ht => hD t ⟨hr.1.trans_lt ht.1,ht.2⟩)
      (fun t ht => hU t ⟨hr.1.trans_lt ht.1,ht.2⟩) hu'
      (fun t ht => by simpa only [Real.exp_zero,mul_one] using hDb t (hsub ht))
      (fun t ht => by simpa only [neg_zero,Real.exp_zero,mul_one] using hUb t (hsub ht))
      E ⟨hr.2,le_rfl⟩
    have hI : (∫ t in r..E, (2*C^2/c)*‖e t‖/(k t)^2) ≤ A*J := by
      simp only [mul_div_assoc,intervalIntegral.integral_const_mul]
      simpa only [A,mul_div_assoc] using mul_le_mul_of_nonneg_left hi hA
    calc
      _ ≤ A*spectralShellNorm (k r) (u r)*
          Real.exp (∫ t in r..E, (2*C^2/c)*‖e t‖/(k t)^2) := by
        simpa only [A,zero_sub,neg_zero,add_zero,zero_add] using ht
      _ ≤ A*spectralShellNorm (k r) (u r)*Real.exp (A*J) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hI)
          (mul_nonneg hA (spectralShellNorm_nonneg (k r) (hk r hr).le _))
      _ = _ := by ring
  have hq' (t : ℝ) (ht : t ∈ Ioo r E) :
      HasDerivAt q (spectralScalarField (V t-e t) (q t)) t := by
    apply (hq t ⟨hr.1.trans_lt ht.1,ht.2⟩).congr_deriv
    apply Prod.ext
    · simp only [spectralScalarField,Prod.fst_add,add_zero]
    · dsimp only [spectralScalarField,Prod.snd_add]
      ring
  have hrev := spectralScalar_reverse_transfer r E (k r) (k E) (A*Real.exp (A*J))
    hr.2 (hk r hr) (hk E hE) (fun t => V t-e t) ((hVc.sub hec).mono hsub)
    hforward q (hqc.mono hsub) hq'
  simpa only [A,mul_assoc] using hrev

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarTerminalDuhamel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Variation of constants from the right endpoint. This keeps the prescribed
outgoing data explicit in the oscillatory WKB comparison. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalarTransferKernel_integral (a b r : ℝ) (hab : a ≤ b)
    (D U : ℝ → ℂ × ℂ) (W : ℂ) (f : ℝ → ℂ)
    (hD : ContinuousOn D (Icc a b)) (hU : ContinuousOn U (Icc a b))
    (hf : ContinuousOn f (Icc a b)) :
    (∫ t in a..b, (f t) • spectralScalarTransferKernel D U W r t) =
      (∫ t in a..b, (D t).1*f t/W) • U r -
        (∫ t in a..b, (U t).1*f t/W) • D r := by
  have hA : IntervalIntegrable (fun t => ((D t).1*f t/W) • U r) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (((hD.fst.mul hf).div_const W).smul continuousOn_const)
  have hB : IntervalIntegrable (fun t => ((U t).1*f t/W) • D r) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (((hU.fst.mul hf).div_const W).smul continuousOn_const)
  have he (t : ℝ) : (f t) • spectralScalarTransferKernel D U W r t =
      ((D t).1*f t/W) • U r - ((U t).1*f t/W) • D r := by
    dsimp only [spectralScalarTransferKernel]
    rw [smul_sub,smul_smul,smul_smul]
    congr 1 <;> congr 1 <;> ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub hA hB,intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const]

theorem spectralScalar_terminal_representation
    (R E : ℝ) (D U q : ℝ → ℂ × ℂ) (V f : ℝ → ℂ) (W : ℂ)
    (hDc : ContinuousOn D (Icc R E)) (hUc : ContinuousOn U (Icc R E))
    (hqc : ContinuousOn q (Icc R E)) (hfc : ContinuousOn f (Icc R E))
    (hW : W ≠ 0) (hdet : ∀ t ∈ Icc R E, spectralScalarWronskian (D t) (U t) = W)
    (hD : ∀ t ∈ Ioo R E, HasDerivAt D (spectralScalarField (V t) (D t)) t)
    (hU : ∀ t ∈ Ioo R E, HasDerivAt U (spectralScalarField (V t) (U t)) t)
    (hq : ∀ t ∈ Ioo R E, HasDerivAt q (spectralScalarField (V t) (q t)+(0,f t)) t)
    (r : ℝ) (hr : r ∈ Icc R E) :
    q r = (spectralScalarWronskian (q E) (U E)/W) • D r +
      (spectralScalarWronskian (D E) (q E)/W) • U r -
      ∫ t in r..E, (f t) • spectralScalarTransferKernel D U W r t := by
  let A := fun t => spectralScalarWronskian (D t) (q t)/W
  let B := fun t => spectralScalarWronskian (q t) (U t)/W
  have hAc : ContinuousOn A (Icc R E) := by dsimp only [A,spectralScalarWronskian]; fun_prop
  have hBc : ContinuousOn B (Icc R E) := by dsimp only [B,spectralScalarWronskian]; fun_prop
  have hAD (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt A ((D t).1*f t/W) t := by
    have hd : HasDerivAt D (spectralScalarField (V t) (D t)+(0,0)) t := by
      simpa only [Prod.mk_zero_zero,add_zero] using hD t ht
    simpa only [zero_mul,sub_zero] using
      (spectralScalarWronskian_forced D q (V t) 0 (f t) t hd (hq t ht)).div_const W
  have hBD (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt B (-((U t).1*f t/W)) t := by
    have hu : HasDerivAt U (spectralScalarField (V t) (U t)+(0,0)) t := by
      simpa only [Prod.mk_zero_zero,add_zero] using hU t ht
    apply ((spectralScalarWronskian_forced q U (V t) (f t) 0 t (hq t ht) hu).div_const W).congr_deriv
    ring
  have hs : Icc r E ⊆ Icc R E := Icc_subset_Icc hr.1 le_rfl
  have hiA := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2 (hAc.mono hs)
    (fun t ht => hAD t ⟨hr.1.trans_lt ht.1,ht.2⟩)
    (ContinuousOn.intervalIntegrable_of_Icc hr.2 (((hDc.fst.mul hfc).div_const W).mono hs))
  have hiB := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2 (hBc.mono hs)
    (fun t ht => hBD t ⟨hr.1.trans_lt ht.1,ht.2⟩)
    (ContinuousOn.intervalIntegrable_of_Icc hr.2 ((((hUc.fst.mul hfc).div_const W).neg).mono hs))
  rw [intervalIntegral.integral_neg] at hiB
  have ha : A r = A E - ∫ t in r..E, (D t).1*f t/W := by linear_combination hiA
  have hb : B r = B E + ∫ t in r..E, (U t).1*f t/W := by linear_combination hiB
  have he := spectralScalarWronskian_decomposition (D r) (U r) (q r) W hW (hdet r hr)
  change B r • D r + A r • U r = q r at he
  rw [ha,hb] at he
  rw [spectralScalarTransferKernel_integral r E r hr.2 D U W f
    (hDc.mono hs) (hUc.mono hs) (hfc.mono hs),← he]
  dsimp only [A,B]
  module

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTerminalResidualBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A terminal comparison error is controlled by the integral of the scaled
residual and a bound for the true Cauchy data. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralScalar_terminal_residual_bound
    (R E kr A B : ℝ) (hRE : R ≤ E) (hkr : 0 ≤ kr) (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (D U q : ℝ → ℂ × ℂ) (W : ℂ) (e : ℝ → ℂ) (k : ℝ → ℝ)
    (hD : ContinuousOn D (Icc R E)) (hU : ContinuousOn U (Icc R E))
    (hq : ContinuousOn q (Icc R E)) (he : ContinuousOn e (Icc R E))
    (hk : ContinuousOn k (Icc R E)) (hk0 : ∀ t ∈ Icc R E, 0 < k t)
    (hkernel : ∀ t ∈ Icc R E,
      spectralShellNorm kr (spectralScalarTransferKernel D U W R t) ≤ A/k t)
    (hqbound : ∀ t ∈ Icc R E, spectralShellNorm (k t) (q t) ≤ B) :
    spectralShellNorm kr
      (∫ t in R..E, (e t*(q t).1) • spectralScalarTransferKernel D U W R t) ≤
      A*B*(∫ t in R..E, ‖e t‖/(k t)^2) := by
  have hK : ContinuousOn (fun t => spectralScalarTransferKernel D U W R t) (Icc R E) :=
    ((hD.fst.div_const W).smul continuousOn_const).sub
      ((hU.fst.div_const W).smul continuousOn_const)
  have hg : ContinuousOn (fun t => A*B*(‖e t‖/(k t)^2)) (Icc R E) :=
    continuousOn_const.mul (he.norm.div (hk.pow 2) (fun t ht => pow_ne_zero _ (hk0 t ht).ne'))
  have hval (t : ℝ) (ht : t ∈ Icc R E) : ‖(q t).1‖ ≤ B/k t :=
    (spectralShellNorm_value (k t) (hk0 t ht) (q t)).trans
      (div_le_div_of_nonneg_right (hqbound t ht) (hk0 t ht).le)
  have hb := spectralShellNorm_integral_bound R E kr hRE hkr
    (fun t => (e t*(q t).1) • spectralScalarTransferKernel D U W R t)
    (fun t => A*B*(‖e t‖/(k t)^2)) ((he.mul hq.fst).smul hK) hg (by
      intro t ht
      have hkt := hk0 t ht
      rw [spectralShellNorm_smul,norm_mul]
      calc
        _ = ‖e t‖*(‖(q t).1‖*spectralShellNorm kr (spectralScalarTransferKernel D U W R t)) := by ring
        _ ≤ ‖e t‖*((B/k t)*(A/k t)) := mul_le_mul_of_nonneg_left
          (mul_le_mul (hval t ht) (hkernel t ht)
            (spectralShellNorm_nonneg kr hkr _) (by positivity)) (norm_nonneg _)
        _ = A*B*(‖e t‖/(k t)^2) := by ring)
  rw [intervalIntegral.integral_const_mul] at hb
  exact hb

theorem spectralScalar_terminal_comparison_error
    (R E A B : ℝ) (hRE : R ≤ E) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (D U q : ℝ → ℂ × ℂ) (V e : ℝ → ℂ) (W : ℂ) (k : ℝ → ℝ)
    (hDc : ContinuousOn D (Icc R E)) (hUc : ContinuousOn U (Icc R E))
    (hqc : ContinuousOn q (Icc R E)) (hec : ContinuousOn e (Icc R E))
    (hkc : ContinuousOn k (Icc R E)) (hk : ∀ t ∈ Icc R E, 0 < k t)
    (hW : W ≠ 0) (hdet : ∀ t ∈ Icc R E, spectralScalarWronskian (D t) (U t) = W)
    (hD : ∀ t ∈ Ioo R E, HasDerivAt D (spectralScalarField (V t) (D t)) t)
    (hU : ∀ t ∈ Ioo R E, HasDerivAt U (spectralScalarField (V t) (U t)) t)
    (hq : ∀ t ∈ Ioo R E, HasDerivAt q
      (spectralScalarField (V t) (q t)+(0,e t*(q t).1)) t)
    (hkernel : ∀ t ∈ Icc R E,
      spectralShellNorm (k R) (spectralScalarTransferKernel D U W R t) ≤ A/k t)
    (hqbound : ∀ t ∈ Icc R E, spectralShellNorm (k t) (q t) ≤ B) :
    spectralShellNorm (k R)
      (q R - ((spectralScalarWronskian (q E) (U E)/W) • D R +
        (spectralScalarWronskian (D E) (q E)/W) • U R)) ≤
      A*B*(∫ t in R..E, ‖e t‖/(k t)^2) := by
  have hrep := spectralScalar_terminal_representation R E D U q V
    (fun t => e t*(q t).1) W hDc hUc hqc (hec.mul hqc.fst) hW hdet hD hU hq R ⟨le_rfl,hRE⟩
  have herr : q R - ((spectralScalarWronskian (q E) (U E)/W) • D R +
      (spectralScalarWronskian (D E) (q E)/W) • U R) =
      -(∫ t in R..E, (e t*(q t).1) • spectralScalarTransferKernel D U W R t) := by
    rw [hrep]
    abel
  rw [herr,spectralShellNorm_neg]
  exact spectralScalar_terminal_residual_bound R E (k R) A B hRE
    (hk R ⟨le_rfl,hRE⟩).le hA hB D U q W e k hDc hUc hqc hec hkc hk hkernel hqbound

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralBoundedFrameError
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Quantitative terminal transfer error for a bounded oscillatory frame.
The factor multiplying the terminal data tends to zero with the integrated
residual. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectral_bounded_frame_terminal_error
    (R E C c J : ℝ) (hRE : R ≤ E) (hC : 0 ≤ C) (hc : 0 < c)
    (D U q : ℝ → ℂ × ℂ) (V e : ℝ → ℂ) (W : ℂ) (k : ℝ → ℝ)
    (hDc : ContinuousOn D (Icc R E)) (hUc : ContinuousOn U (Icc R E))
    (hqc : ContinuousOn q (Icc R E)) (hVc : ContinuousOn V (Icc R E))
    (hec : ContinuousOn e (Icc R E)) (hkc : ContinuousOn k (Icc R E))
    (hk : ∀ t ∈ Icc R E, 0 < k t) (hW : c ≤ ‖W‖)
    (hdet : ∀ t ∈ Icc R E, spectralScalarWronskian (D t) (U t) = W)
    (hD : ∀ t ∈ Ioo R E, HasDerivAt D (spectralScalarField (V t) (D t)) t)
    (hU : ∀ t ∈ Ioo R E, HasDerivAt U (spectralScalarField (V t) (U t)) t)
    (hq : ∀ t ∈ Ioo R E, HasDerivAt q
      (spectralScalarField (V t) (q t)+(0,e t*(q t).1)) t)
    (hDb : ∀ t ∈ Icc R E, spectralShellNorm (k t) (D t) ≤ C)
    (hUb : ∀ t ∈ Icc R E, spectralShellNorm (k t) (U t) ≤ C)
    (hJ : (∫ t in R..E, ‖e t‖/(k t)^2) ≤ J) :
    spectralShellNorm (k R)
      (q R - ((spectralScalarWronskian (q E) (U E)/W) • D R +
        (spectralScalarWronskian (D E) (q E)/W) • U R)) ≤
      (2*(2*C^2/c)^2*Real.exp ((2*C^2/c)*J)*J)*spectralShellNorm (k E) (q E) := by
  let A := 2*C^2/c
  let B := (2*A*Real.exp (A*J))*spectralShellNorm (k E) (q E)
  have hA : 0 ≤ A := by dsimp only [A] <;> positivity
  have hB : 0 ≤ B := mul_nonneg (by positivity)
    (spectralShellNorm_nonneg (k E) (hk E ⟨hRE,le_rfl⟩).le _)
  have hqbound := spectral_bounded_frame_terminal_bound R E C c J hC hc D U q V e W k
    hDc hUc hqc hVc hec hkc hk hW hdet hD hU hq hDb hUb hJ
  have hkernel (t : ℝ) (ht : t ∈ Icc R E) :
      spectralShellNorm (k R) (spectralScalarTransferKernel D U W R t) ≤ A/k t := by
    have hh := spectralScalarTransferKernel_bound D U W (k R) (k t) C c 0 0 R t
      (hk R ⟨le_rfl,hRE⟩).le (hk t ht) hC hc hW
      (by simpa only [Real.exp_zero,mul_one] using hDb R ⟨le_rfl,hRE⟩)
      (by simpa only [Real.exp_zero,mul_one] using hDb t ht)
      (by simpa only [neg_zero,Real.exp_zero,mul_one] using hUb R ⟨le_rfl,hRE⟩)
      (by simpa only [neg_zero,Real.exp_zero,mul_one] using hUb t ht)
    simpa only [A,sub_self,abs_zero,Real.exp_zero,mul_one,div_div] using hh
  have hb := spectralScalar_terminal_comparison_error R E A B hRE hA hB D U q V e W k
    hDc hUc hqc hec hkc hk (norm_pos_iff.mp (hc.trans_le hW)) hdet hD hU hq hkernel hqbound
  calc
    _ ≤ A*B*(∫ t in R..E, ‖e t‖/(k t)^2) := hb
    _ ≤ A*B*J := mul_le_mul_of_nonneg_left hJ (mul_nonneg hA hB)
    _ = _ := by dsimp only [A,B] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! An explicit WKB frame with constant Wronskian, for the scalar transfer
on either side of the turning interval. -/

namespace DefocusingNLS

theorem spectralWKBValue_product (a S : ℂ) :
    spectralWKBValue a S*spectralWKBValue a (-S)=a^2 := by
  dsimp only [spectralWKBValue]
  calc
    _ = a^2*(Complex.exp S*Complex.exp (-S)) := by ring
    _ = a^2 := by rw [← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]

theorem spectralWKBState_wronskian (chi p v a S : ℂ) (ha : p*a^2=1) :
    spectralScalarWronskian (spectralWKBState chi p v a S)
      (spectralWKBState (-chi) p v a (-S))= -2*chi := by
  have hp := spectralWKBValue_product a S
  calc
    _ = -2*chi*p*(spectralWKBValue a S*spectralWKBValue a (-S)) := by
      dsimp only [spectralScalarWronskian,spectralWKBState,homogeneousSpectralWKBLog]
      ring
    _ = -2*chi := by rw [hp]; linear_combination -2*chi*ha

theorem spectralWKBValue_hasDerivAt
    (chi : ℂ) (p v a S : ℝ → ℂ) (r : ℝ)
    (ha : HasDerivAt a (-(v r/(2*p r))*a r) r)
    (hS : HasDerivAt S (chi*p r) r) :
    HasDerivAt (fun t => spectralWKBValue (a t) (S t))
      (homogeneousSpectralWKBLog chi (p r) (v r)*spectralWKBValue (a r) (S r)) r := by
  apply (ha.mul hS.cexp).congr_deriv
  dsimp only [homogeneousSpectralWKBLog,spectralWKBValue]
  ring

theorem spectralWKBState_hasDerivAt
    (chi : ℂ) (p v a S : ℝ → ℂ) (w : ℂ) (r : ℝ)
    (hp0 : p r≠0) (hp : HasDerivAt p (v r) r) (hv : HasDerivAt v w r)
    (ha : HasDerivAt a (-(v r/(2*p r))*a r) r)
    (hS : HasDerivAt S (chi*p r) r) :
    HasDerivAt (fun t => spectralWKBState chi (p t) (v t) (a t) (S t))
      ((spectralWKBState chi (p r) (v r) (a r) (S r)).2,
        (chi^2*(p r)^2+homogeneousSpectralWKBResidual (p r) (v r) w)*
          (spectralWKBState chi (p r) (v r) (a r) (S r)).1) r := by
  have hz := spectralWKBValue_hasDerivAt chi p v a S r ha hS
  exact hz.prodMk (homogeneousSpectralWKB_acceleration chi p v
    (fun t => spectralWKBValue (a t) (S t)) w r hp0 hp hv hz)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBAmplitude
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Construct the WKB amplitude by an actual scalar integral. Its normalization
is propagated by differentiation; no choice of a logarithm branch is needed. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralShellPrimitive_hasDerivAt (R E : ℝ) (f : ℝ → ℂ)
    (hf : ContinuousOn f (Icc R E)) (r : ℝ) (hr : r ∈ Ioo R E) :
    HasDerivAt (fun s => ∫ t in R..s, f t) (f r) r := by
  have hi : IntervalIntegrable f volume R r := ContinuousOn.intervalIntegrable_of_Icc hr.1.le
    (hf.mono (Icc_subset_Icc le_rfl hr.2.le))
  have hc : ContinuousAt f r := hf.continuousAt (Icc_mem_nhds hr.1 hr.2)
  have hm : StronglyMeasurableAtFilter f (nhds r) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (hf.mono Ioo_subset_Icc_self) r hr
  exact intervalIntegral.integral_hasDerivAt_right hi hm hc

theorem spectralWKBAmplitude_initial (R : ℝ) (a₀ : ℂ) (p v : ℝ → ℂ) :
    spectralWKBAmplitude R a₀ p v R=a₀ := by
  simp only [spectralWKBAmplitude,intervalIntegral.integral_same,Complex.exp_zero,mul_one]

theorem spectralWKBAmplitude_continuousOn (R E : ℝ) (hRE : R≤ E)
    (a₀ : ℂ) (p v : ℝ → ℂ) (hp : ContinuousOn p (Icc R E))
    (hv : ContinuousOn v (Icc R E)) (hp0 : ∀ r ∈ Icc R E, p r≠0) :
    ContinuousOn (spectralWKBAmplitude R a₀ p v) (Icc R E) := by
  have hq : ContinuousOn (fun t => -(v t/(2*p t))) (Icc R E) :=
    (hv.div (continuousOn_const.mul hp) (fun t ht => mul_ne_zero (by norm_num) (hp0 t ht))).neg
  have hi : IntervalIntegrable (fun t => -(v t/(2*p t))) volume R E :=
    ContinuousOn.intervalIntegrable_of_Icc hRE hq
  have hc := intervalIntegral.continuousOn_primitive_interval' hi (show R ∈ uIcc R E from left_mem_uIcc)
  rw [uIcc_of_le hRE] at hc
  exact continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn hc)

theorem spectralWKBAmplitude_hasDerivAt (R E : ℝ)
    (a₀ : ℂ) (p v : ℝ → ℂ) (hp : ContinuousOn p (Icc R E))
    (hv : ContinuousOn v (Icc R E)) (hp0 : ∀ r ∈ Icc R E, p r≠0)
    (r : ℝ) (hr : r ∈ Ioo R E) :
    HasDerivAt (spectralWKBAmplitude R a₀ p v)
      (-(v r/(2*p r))*spectralWKBAmplitude R a₀ p v r) r := by
  have hq : ContinuousOn (fun t => -(v t/(2*p t))) (Icc R E) :=
    (hv.div (continuousOn_const.mul hp) (fun t ht => mul_ne_zero (by norm_num) (hp0 t ht))).neg
  have hd := (spectralShellPrimitive_hasDerivAt R E _ hq r hr).cexp.const_mul a₀
  apply hd.congr_deriv
  dsimp only [spectralWKBAmplitude]
  ring

theorem spectralWKBAmplitude_normalization (R E : ℝ) (hRE : R≤ E)
    (a₀ : ℂ) (p v : ℝ → ℂ) (hp : ContinuousOn p (Icc R E))
    (hv : ContinuousOn v (Icc R E)) (hp0 : ∀ r ∈ Icc R E, p r≠0)
    (hpD : ∀ r ∈ Ioo R E, HasDerivAt p (v r) r) (ha₀ : p R*a₀^2=1)
    (r : ℝ) (hr : r ∈ Icc R E) :
    p r*(spectralWKBAmplitude R a₀ p v r)^2=1 := by
  have hac := spectralWKBAmplitude_continuousOn R E hRE a₀ p v hp hv hp0
  have hprod : ContinuousOn (fun t => p t*(spectralWKBAmplitude R a₀ p v t)^2) (Icc R E) := hp.mul (hac.pow 2)
  have hd (t : ℝ) (ht : t ∈ Ioo R E) :
      HasDerivAt (fun s => p s*(spectralWKBAmplitude R a₀ p v s)^2) 0 t := by
    apply ((hpD t ht).mul ((spectralWKBAmplitude_hasDerivAt R E a₀ p v hp hv hp0 t ht).pow 2)).congr_deriv
    simp only [Pi.pow_apply]
    field_simp [hp0 t ⟨ht.1.le,ht.2.le⟩]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
    (hprod.mono (Icc_subset_Icc le_rfl hr.2))
    (fun t ht => hd t ⟨ht.1,ht.2.trans_le hr.2⟩)
    (continuous_const.intervalIntegrable R r)
  rw [intervalIntegral.integral_zero,spectralWKBAmplitude_initial,ha₀] at hi
  exact sub_eq_zero.mp hi.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBSquareRoot
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A continuously chosen square root on the positive-real-part region,
with its derivative in the rational form needed by the WKB residual. -/

open Set
namespace DefocusingNLS

theorem spectralComplexSqrt_sq (z : ℂ) : (Complex.sqrt z)^2=z :=
  Complex.cpow_nat_inv_pow z (by decide : (2 : ℕ)≠0)

theorem spectralComplexSqrt_ne_zero (z : ℂ) (hz : z≠0) : Complex.sqrt z≠0 := by
  intro he
  have hh := spectralComplexSqrt_sq z
  rw [he,zero_pow (by decide : 2≠0)] at hh
  exact hz hh.symm

theorem spectralComplexSqrt_hasDerivAt (Z : ℝ → ℂ) (d : ℂ) (r : ℝ)
    (hZ : HasDerivAt Z d r) (hRe : 0<(Z r).re) :
    HasDerivAt (fun t => Complex.sqrt (Z t)) (d/(2*Complex.sqrt (Z r))) r := by
  have hslit : Z r ∈ Complex.slitPlane := Or.inl hRe
  have hp := ((Complex.differentiableAt_sqrt hslit).restrictScalars ℝ).comp r hZ.differentiableAt
  have hpd := hp.hasDerivAt
  have hsq := hpd.pow 2
  have heq : (fun t => (Complex.sqrt (Z t))^2)=Z := funext (fun t => spectralComplexSqrt_sq (Z t))
  change HasDerivAt (fun t => (Complex.sqrt (Z t))^2) _ r at hsq
  rw [heq] at hsq
  have he := hsq.unique hZ
  have hz : Z r≠0 := by intro hz; rw [hz] at hRe; norm_num at hRe
  have hp0 := spectralComplexSqrt_ne_zero (Z r) hz
  apply hpd.congr_deriv
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Function.comp_apply] at he
  apply (eq_div_iff (mul_ne_zero (by norm_num) hp0)).mpr
  simpa only [mul_comm,mul_left_comm,mul_assoc] using he

theorem spectralComplexSqrt_norm_sq (z : ℂ) : ‖Complex.sqrt z‖^2=‖z‖ := by
  simpa only [norm_pow] using congrArg norm (spectralComplexSqrt_sq z)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBConstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar WKB frame is constructed from integrals, including its
normalization. Its constant Wronskian and differential equation are derived. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKBInitialAmplitude_normalization (z : ℂ) (hz : z≠0) :
    z*(spectralWKBInitialAmplitude z)^2=1 := by
  have hs := spectralComplexSqrt_ne_zero z hz
  have he := spectralComplexSqrt_sq z
  dsimp only [spectralWKBInitialAmplitude]
  field_simp
  exact he.symm

theorem spectralWKBPhase_continuousOn (R E : ℝ) (hRE : R≤ E) (chi : ℂ)
    (p : ℝ → ℂ) (hp : ContinuousOn p (Icc R E)) :
    ContinuousOn (spectralWKBPhase R chi p) (Icc R E) := by
  have hi : IntervalIntegrable p volume R E := ContinuousOn.intervalIntegrable_of_Icc hRE hp
  have hc := intervalIntegral.continuousOn_primitive_interval' hi (show R ∈ uIcc R E from left_mem_uIcc)
  rw [uIcc_of_le hRE] at hc
  exact continuousOn_const.mul hc

theorem spectralWKBPhase_hasDerivAt (R E : ℝ) (chi : ℂ)
    (p : ℝ → ℂ) (hp : ContinuousOn p (Icc R E)) (r : ℝ) (hr : r ∈ Ioo R E) :
    HasDerivAt (spectralWKBPhase R chi p) (chi*p r) r :=
  (spectralShellPrimitive_hasDerivAt R E p hp r hr).const_mul chi

theorem spectralWKBFrame_continuousOn (R E : ℝ) (hRE : R≤ E) (chi : ℂ)
    (p v : ℝ → ℂ) (hp : ContinuousOn p (Icc R E))
    (hv : ContinuousOn v (Icc R E)) (hp0 : ∀ r ∈ Icc R E, p r≠0) :
    ContinuousOn (spectralWKBFrame R chi p v) (Icc R E) := by
  have ha := spectralWKBAmplitude_continuousOn R E hRE
    (spectralWKBInitialAmplitude (p R)) p v hp hv hp0
  have hS := spectralWKBPhase_continuousOn R E hRE chi p hp
  have hL : ContinuousOn (fun r => homogeneousSpectralWKBLog chi (p r) (v r)) (Icc R E) :=
    (continuousOn_const.mul hp).sub (hv.div (continuousOn_const.mul hp)
      (fun r hr => mul_ne_zero (by norm_num) (hp0 r hr)))
  have hz := ha.mul (Complex.continuous_exp.comp_continuousOn hS)
  exact hz.prodMk (hL.mul hz)

theorem spectralWKBFrame_wronskian (R E : ℝ) (hRE : R≤ E) (chi : ℂ)
    (p v : ℝ → ℂ) (hp : ContinuousOn p (Icc R E))
    (hv : ContinuousOn v (Icc R E)) (hp0 : ∀ r ∈ Icc R E, p r≠0)
    (hpD : ∀ r ∈ Ioo R E, HasDerivAt p (v r) r)
    (r : ℝ) (hr : r ∈ Icc R E) :
    spectralScalarWronskian (spectralWKBFrame R chi p v r)
      (spectralWKBFrame R (-chi) p v r)= -2*chi := by
  have ha := spectralWKBAmplitude_normalization R E hRE
    (spectralWKBInitialAmplitude (p R)) p v hp hv hp0 hpD
    (spectralWKBInitialAmplitude_normalization (p R) (hp0 R ⟨le_rfl,hRE⟩)) r hr
  have hS : spectralWKBPhase R (-chi) p r= -spectralWKBPhase R chi p r := neg_mul _ _
  dsimp only [spectralWKBFrame]
  rw [hS]
  exact spectralWKBState_wronskian _ _ _ _ _ ha

theorem spectralWKBFrame_hasDerivAt (R E : ℝ) (chi : ℂ) (p v : ℝ → ℂ)
    (hp : ContinuousOn p (Icc R E)) (hv : ContinuousOn v (Icc R E))
    (hp0 : ∀ r ∈ Icc R E, p r≠0) (w : ℂ) (r : ℝ) (hr : r ∈ Ioo R E)
    (hpD : HasDerivAt p (v r) r) (hvD : HasDerivAt v w r) :
    HasDerivAt (spectralWKBFrame R chi p v)
      (spectralScalarField (-(chi^2*(p r)^2+homogeneousSpectralWKBResidual (p r) (v r) w))
        (spectralWKBFrame R chi p v r)) r := by
  have hd := spectralWKBState_hasDerivAt chi p v
    (spectralWKBAmplitude R (spectralWKBInitialAmplitude (p R)) p v)
    (spectralWKBPhase R chi p) w r (hp0 r ⟨hr.1.le,hr.2.le⟩)
    hpD hvD (spectralWKBAmplitude_hasDerivAt R E _ p v hp hv hp0 r hr)
    (spectralWKBPhase_hasDerivAt R E chi p hp r hr)
  apply hd.congr_deriv
  simp only [spectralScalarField,spectralWKBFrame,neg_neg]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBSqrtApproximation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The complex momentum differs from the positive real momentum by at most
|gamma|/sqrt(x). This is the pointwise estimate behind the bounded action error. -/

namespace DefocusingNLS

theorem spectralComplexSqrt_re_nonneg (z : ℂ) : 0≤(Complex.sqrt z).re := by
  rw [Complex.sqrt,Complex.cpow_inv_two_re]
  exact Real.sqrt_nonneg _

theorem spectralComplexSqrt_approx (x gamma : ℝ) (hx : 0<x) :
    ‖Complex.sqrt ((x : ℂ)+Complex.I*(gamma : ℂ))-(Real.sqrt x : ℂ)‖≤
      |gamma|/Real.sqrt x := by
  let p := Complex.sqrt ((x : ℂ)+Complex.I*(gamma : ℂ))
  let s := Real.sqrt x
  have hs : 0 < s := Real.sqrt_pos.mpr hx
  have hp := spectralComplexSqrt_sq ((x : ℂ)+Complex.I*(gamma : ℂ))
  have hsC : (s : ℂ)^2=(x : ℂ) := by
    exact_mod_cast Real.sq_sqrt hx.le
  have hre : 0≤ p.re := spectralComplexSqrt_re_nonneg _
  have hsum : s≤‖p+(s : ℂ)‖ := by
    have hh := Complex.re_le_norm (p+(s : ℂ))
    simp only [Complex.add_re,Complex.ofReal_re] at hh
    linarith
  have he : (p-(s : ℂ))*(p+(s : ℂ))=Complex.I*(gamma : ℂ) := by
    change p^2=(x : ℂ)+Complex.I*(gamma : ℂ) at hp
    linear_combination hp-hsC
  have hn : ‖p-(s : ℂ)‖*‖p+(s : ℂ)‖=|gamma| := by
    have hh := congrArg norm he
    simpa only [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using hh
  apply (le_div_iff₀ hs).mpr
  exact (mul_le_mul_of_nonneg_left hsum (norm_nonneg (p-(s : ℂ)))).trans_eq hn

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBPhaseOrder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The action is monotone after choosing the orientation of the WKB pair.
For an oscillatory branch the choice depends only on the sign of gamma. -/

open Set
namespace DefocusingNLS

theorem spectralComplexSqrt_re_pos (x y : ℝ) (hx : 0<x) :
    0<(Complex.sqrt ((x : ℂ)+Complex.I*(y : ℂ))).re := by
  let p := Complex.sqrt ((x : ℂ)+Complex.I*(y : ℂ))
  have hp := spectralComplexSqrt_sq ((x : ℂ)+Complex.I*(y : ℂ))
  have hn := spectralComplexSqrt_re_nonneg ((x : ℂ)+Complex.I*(y : ℂ))
  change p^2=(x : ℂ)+Complex.I*(y : ℂ) at hp
  have he := congrArg Complex.re hp
  simp only [pow_two,Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_self,add_zero] at he
  change 0≤p.re at hn
  change 0<p.re
  nlinarith [sq_nonneg p.im]

theorem spectralComplexSqrt_im_sign (x y : ℝ) (hx : 0<x) :
    (0≤y → 0≤(Complex.sqrt ((x : ℂ)+Complex.I*(y : ℂ))).im) ∧
    (y≤0 → (Complex.sqrt ((x : ℂ)+Complex.I*(y : ℂ))).im≤0) := by
  let p := Complex.sqrt ((x : ℂ)+Complex.I*(y : ℂ))
  have hr : 0<p.re := spectralComplexSqrt_re_pos x y hx
  have he := congrArg Complex.im (spectralComplexSqrt_sq ((x : ℂ)+Complex.I*(y : ℂ)))
  simp only [pow_two,Complex.mul_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,one_mul,zero_add] at he
  change p.re*p.im+p.im*p.re=y at he
  constructor <;> intro hy <;> nlinarith

theorem spectralWKBPhase_monotone (R E : ℝ) (hRE : R≤E) (chi : ℂ)
    (p : ℝ → ℂ) (hp : ContinuousOn p (Icc R E))
    (hpositive : ∀ r ∈ Ioo R E, 0≤(chi*p r).re) :
    MonotoneOn (fun r => (spectralWKBPhase R chi p r).re) (Icc R E) := by
  have hc := Complex.continuous_re.comp_continuousOn
    (spectralWKBPhase_continuousOn R E hRE chi p hp)
  have hd (r : ℝ) (hr : r ∈ Ioo R E) :
      HasDerivAt (fun t => (spectralWKBPhase R chi p t).re) (chi*p r).re r :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (spectralWKBPhase_hasDerivAt R E chi p hp r hr)
  apply monotoneOn_of_deriv_nonneg (convex_Icc R E) hc
  · intro r hr
    exact (hd r (by simpa only [interior_Icc] using hr)).differentiableAt.differentiableWithinAt
  · intro r hr
    have hri : r ∈ Ioo R E := by simpa only [interior_Icc] using hr
    change 0≤deriv (fun t => (spectralWKBPhase R chi p t).re) r
    rw [(hd r hri).deriv]
    exact hpositive r hri

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralComplexSqrtScale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Positive dilation commutes with the selected momentum square root in
the right half-plane. -/

namespace DefocusingNLS

theorem spectralComplexSqrt_scale (d : ℝ) (hd : 0 < d) (z : ℂ) (hz : 0 < z.re) :
    Complex.sqrt ((d : ℂ)^2*z) = (d : ℂ)*Complex.sqrt z := by
  have hzrep : (z.re : ℂ)+Complex.I*(z.im : ℂ) = z := by
    apply Complex.ext <;> simp
  have hp : 0 < (Complex.sqrt z).re := by
    simpa only [hzrep] using spectralComplexSqrt_re_pos z.re z.im hz
  have hs : (Complex.sqrt ((d : ℂ)^2*z))^2 = ((d : ℂ)*Complex.sqrt z)^2 := by
    rw [spectralComplexSqrt_sq,mul_pow,spectralComplexSqrt_sq]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hs with he | he
  · exact he
  · have hn := spectralComplexSqrt_re_nonneg ((d : ℂ)^2*z)
    rw [he,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hn
    nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarFluxStability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Quantitative stability of the complex flux in the shell norm, used to
retain a nonzero outgoing flux under the WKB and Airy limits. -/

namespace DefocusingNLS

theorem spectralScalarFlux_continuous : Continuous spectralScalarFlux := by
  exact Complex.continuous_im.comp (continuous_fst.star.mul continuous_snd)

theorem spectralScalarFlux_sub_bound (k : ℝ) (hk : 0 < k) (u v : ℂ × ℂ) :
    |spectralScalarFlux u - spectralScalarFlux v| ≤
      spectralShellNorm k (u-v) * (spectralShellNorm k u + spectralShellNorm k v) := by
  have he : star u.1*u.2 - star v.1*v.2 =
      star (u.1-v.1)*u.2 + star v.1*(u.2-v.2) := by
    rw [star_sub]
    ring
  have hi : |spectralScalarFlux u - spectralScalarFlux v| ≤
      ‖u.1-v.1‖*‖u.2‖ + ‖v.1‖*‖u.2-v.2‖ := by
    calc
      _ = |(star u.1*u.2 - star v.1*v.2).im| := by
        simp only [spectralScalarFlux,Complex.sub_im]
      _ ≤ ‖star u.1*u.2 - star v.1*v.2‖ := Complex.abs_im_le_norm _
      _ = ‖star (u.1-v.1)*u.2 + star v.1*(u.2-v.2)‖ := by rw [he]
      _ ≤ ‖star (u.1-v.1)*u.2‖ + ‖star v.1*(u.2-v.2)‖ := norm_add_le _ _
      _ = _ := by simp only [norm_mul,norm_star]
  have h₁ := mul_le_mul (spectralShellNorm_value k hk (u-v))
    (spectralShellNorm_slope k hk u) (norm_nonneg u.2)
    (div_nonneg (spectralShellNorm_nonneg k hk.le (u-v)) hk.le)
  have h₂ := mul_le_mul (spectralShellNorm_value k hk v)
    (spectralShellNorm_slope k hk (u-v)) (norm_nonneg (u.2-v.2))
    (div_nonneg (spectralShellNorm_nonneg k hk.le v) hk.le)
  change ‖u.1-v.1‖*‖u.2‖ ≤ (spectralShellNorm k (u-v)/k)*(k*spectralShellNorm k u) at h₁
  change ‖v.1‖*‖u.2-v.2‖ ≤ (spectralShellNorm k v/k)*(k*spectralShellNorm k (u-v)) at h₂
  have he₁ : (spectralShellNorm k (u-v)/k)*(k*spectralShellNorm k u) =
      spectralShellNorm k (u-v)*spectralShellNorm k u := by field_simp
  have he₂ : (spectralShellNorm k v/k)*(k*spectralShellNorm k (u-v)) =
      spectralShellNorm k v*spectralShellNorm k (u-v) := by field_simp
  rw [he₁] at h₁
  rw [he₂] at h₂
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBFluxMargin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The selected oscillatory WKB branch has flux of the outgoing sign.
The derivative smallness already used for transfer supplies a fixed margin. -/

namespace DefocusingNLS

theorem spectralComplexSqrt_re_two_thirds (F gamma : ℝ) (hF : 0 < F) :
    (2/3 : ℝ)*‖Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))‖ ≤
      (Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))).re := by
  let p := Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))
  have hr : 0 ≤ p.re := spectralComplexSqrt_re_nonneg _
  have he := congrArg Complex.re (spectralComplexSqrt_sq ((F : ℂ)+Complex.I*(gamma : ℂ)))
  change (p^2).re = ((F : ℂ)+Complex.I*(gamma : ℂ)).re at he
  simp only [pow_two,Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_self,add_zero] at he
  have hn : ‖p‖^2 = p.re^2+p.im^2 := by
    simpa only [Complex.normSq_apply,pow_two] using Complex.sq_norm p
  apply (sq_le_sq₀ (by positivity : 0 ≤ (2/3 : ℝ)*‖p‖) hr).mp
  nlinarith [sq_nonneg p.re,sq_nonneg p.im]

theorem spectralWKB_log_flux_margin (h F gamma : ℝ) (v : ℂ)
    (hh : h^2 = 1) (hF : 0 < F)
    (hv : ‖v‖ ≤ ‖Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))‖^2) :
    ‖Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))‖/6 ≤
      h*(homogeneousSpectralWKBLog ((h : ℂ)*Complex.I)
        (Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))) v).im := by
  let p := Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))
  have hr : (2/3 : ℝ)*‖p‖ ≤ p.re := spectralComplexSqrt_re_two_thirds F gamma hF
  have hp : 0 < ‖p‖ := norm_pos_iff.mpr (spectralComplexSqrt_ne_zero _ (by
    intro hz
    have hzero := congrArg Complex.re hz
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
      Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero,Complex.zero_re] at hzero
    linarith))
  have hhabs : |h| = 1 := by nlinarith [sq_abs h,abs_nonneg h]
  have hsmall : ‖v/(2*p)‖ ≤ ‖p‖/2 := by
    rw [norm_div,norm_mul]
    norm_num only [Complex.norm_ofNat]
    apply (div_le_iff₀ (by positivity : 0 < 2*‖p‖)).mpr
    nlinarith
  have hi : h*(v/(2*p)).im ≤ ‖p‖/2 := by
    calc
      _ ≤ |h*(v/(2*p)).im| := le_abs_self _
      _ = |(v/(2*p)).im| := by rw [abs_mul,hhabs,one_mul]
      _ ≤ ‖v/(2*p)‖ := Complex.abs_im_le_norm _
      _ ≤ _ := hsmall
  have he : h*(homogeneousSpectralWKBLog ((h : ℂ)*Complex.I) p v).im =
      p.re - h*(v/(2*p)).im := by
    simp only [homogeneousSpectralWKBLog,Complex.sub_im,Complex.mul_im,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,
      zero_add,add_zero,mul_one,sub_zero]
    nlinarith [hh]
  rw [he]
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBFrameBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The normalized WKB frame is uniformly bounded in the scalar transfer norm. -/

namespace DefocusingNLS

theorem spectralWKB_amplitude_norm (p a : ℂ) (k : ℝ) (hk : 0<k)
    (hkp : k^2=‖p‖) (ha : p*a^2=1) : k*‖a‖=1 := by
  have hn : ‖p‖*‖a‖^2=1 := by
    have he := congrArg norm ha
    simpa only [norm_mul,norm_pow,norm_one] using he
  have he : (k*‖a‖)^2=1 := by rw [mul_pow,hkp,hn]
  nlinarith [mul_nonneg hk.le (norm_nonneg a)]

theorem spectralWKB_log_bound (chi p v : ℂ) (hp : p≠0)
    (hchi : ‖chi‖≤ 1) (hv : ‖v‖≤‖p‖^2) :
    ‖homogeneousSpectralWKBLog chi p v‖≤(3/2 : ℝ)*‖p‖ := by
  have hp0 : 0<‖p‖ := norm_pos_iff.mpr hp
  calc
    _ ≤ ‖chi*p‖+‖v/(2*p)‖ := norm_sub_le _ _
    _ = ‖chi‖*‖p‖+‖v‖/(2*‖p‖) := by rw [norm_mul,norm_div,norm_mul]; norm_num
    _ ≤ 1*‖p‖+‖p‖^2/(2*‖p‖) := by gcongr
    _ = _ := by field_simp <;> ring

theorem spectralWKBState_shell_bound (chi p v a S : ℂ) (k : ℝ)
    (hk : 0<k) (hkp : k^2=‖p‖) (ha : p*a^2=1)
    (hchi : ‖chi‖≤ 1) (hv : ‖v‖≤‖p‖^2) :
    spectralShellNorm k (spectralWKBState chi p v a S)≤(5/2 : ℝ)*Real.exp S.re := by
  have hp0 : 0<‖p‖ := by rw [← hkp]; positivity
  have hka := spectralWKB_amplitude_norm p a k hk hkp ha
  have hL := spectralWKB_log_bound chi p v (norm_pos_iff.mp hp0) hchi hv
  have hder : k⁻¹*‖homogeneousSpectralWKBLog chi p v‖*‖a‖≤ 3/2 := by
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL (inv_nonneg.mpr hk.le)) (norm_nonneg a)).trans
    rw [← hkp]
    have he : k⁻¹*((3/2 : ℝ)*k^2)*‖a‖=(3/2 : ℝ)*(k*‖a‖) := by field_simp
    rw [he,hka,mul_one]
  dsimp only [spectralShellNorm,spectralWKBState,spectralWKBValue]
  rw [norm_mul,Complex.norm_exp,norm_mul,norm_mul,Complex.norm_exp]
  calc
    _ = (k*‖a‖+k⁻¹*‖homogeneousSpectralWKBLog chi p v‖*‖a‖)*Real.exp S.re := by ring
    _ ≤ (1+3/2)*Real.exp S.re := mul_le_mul_of_nonneg_right
      (by rw [hka]; linarith) (Real.exp_pos _).le
    _ = _ := by norm_num

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBStateFlux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The outgoing WKB logarithmic slope gives a lower bound for the flux of
the full Cauchy state, measured by its scaled first coordinate. -/

namespace DefocusingNLS

theorem spectralScalarFlux_graph (z L : ℂ) :
    spectralScalarFlux (z,L*z) = ‖z‖^2*L.im := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [spectralScalarFlux,Complex.star_def,Complex.mul_im,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  ring

theorem spectralWKBState_value_norm (chi p v a S : ℂ) (k : ℝ)
    (hk : 0 < k) (hkp : k^2 = ‖p‖) (ha : p*a^2 = 1) :
    k*‖(spectralWKBState chi p v a S).1‖ = Real.exp S.re := by
  have hka := spectralWKB_amplitude_norm p a k hk hkp ha
  simp only [spectralWKBState,spectralWKBValue,norm_mul,Complex.norm_exp]
  rw [← mul_assoc,hka,one_mul]

theorem spectralWKBState_flux_lower (h F gamma k : ℝ) (v a S : ℂ)
    (hh : h^2 = 1) (hF : 0 < F)
    (hkp : k^2 = ‖Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))‖)
    (hv : ‖v‖ ≤ ‖Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))‖^2) :
    (k*‖(spectralWKBState ((h : ℂ)*Complex.I)
      (Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))) v a S).1‖)^2/6 ≤
      h*spectralScalarFlux (spectralWKBState ((h : ℂ)*Complex.I)
        (Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))) v a S) := by
  let p := Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))
  have hl := spectralWKB_log_flux_margin h F gamma v hh hF hv
  have hm := mul_le_mul_of_nonneg_right hl (sq_nonneg ‖spectralWKBValue a S‖)
  change (k*‖spectralWKBValue a S‖)^2/6 ≤
    h*spectralScalarFlux (spectralWKBValue a S,
      homogeneousSpectralWKBLog ((h : ℂ)*Complex.I) p v*spectralWKBValue a S)
  rw [spectralScalarFlux_graph,mul_pow,hkp]
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFrameAmplitude
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Terminal normalization bounds the coefficient of a single WKB branch
above and below when its real action is bounded. -/

namespace DefocusingNLS

theorem spectralFrame_amplitude_bounds (k H B : ℝ) (z u : ℂ) (hk : 0 < k)
    (hU : k*‖u‖ = Real.exp H) (hH : |H| ≤ B)
    (hzlo : 1 ≤ k*‖z‖) (hzhi : k*‖z‖ ≤ 2) :
    Real.exp (-B) ≤ ‖z/u‖ ∧ ‖z/u‖ ≤ 2*Real.exp B := by
  have hu : 0 < ‖u‖ := by
    have he := Real.exp_pos H
    nlinarith
  have heq : ‖z/u‖ = (k*‖z‖)*Real.exp (-H) := by
    rw [norm_div,Real.exp_neg]
    apply (div_eq_iff hu.ne').mpr
    field_simp
    nlinarith [hU]
  have hneg : -B ≤ -H := neg_le_neg ((le_abs_self H).trans hH)
  have hpos : -H ≤ B := (neg_le_abs H).trans hH
  rw [heq]
  constructor
  · calc
      _ = 1*Real.exp (-B) := by ring
      _ ≤ (k*‖z‖)*Real.exp (-H) := mul_le_mul hzlo (Real.exp_le_exp.mpr hneg)
        (Real.exp_pos _).le (by positivity)
  · exact mul_le_mul hzhi (Real.exp_le_exp.mpr hpos) (Real.exp_pos _).le (by norm_num)

theorem spectralScalarFlux_smul (z : ℂ) (u : ℂ × ℂ) :
    spectralScalarFlux (z • u) = ‖z‖^2*spectralScalarFlux u := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [spectralScalarFlux,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Complex.star_def,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFrameBranch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Isolate one approximate branch from the two-column transfer by subtracting
the matching first-coordinate multiple at the terminal point. -/

namespace DefocusingNLS

theorem spectralFrameTransfer_sub_branch
    (D U : ℝ → ℂ × ℂ) (W : ℂ) (r t : ℝ) (q : ℂ × ℂ) (z : ℂ)
    (hW : W ≠ 0) (hdet : spectralScalarWronskian (D t) (U t) = W) :
    spectralFrameTransfer D U W r t (q-z • D t) =
      spectralFrameTransfer D U W r t q - z • D r := by
  have he : (D t).1*(U t).2 - (D t).2*(U t).1 = W := hdet
  apply Prod.ext
  · dsimp only [spectralFrameTransfer,spectralScalarWronskian,Prod.fst_add,Prod.fst_sub,
      Prod.smul_fst,Prod.smul_snd,Prod.snd_sub,smul_eq_mul]
    field_simp
    linear_combination -z*(D r).1*he
  · dsimp only [spectralFrameTransfer,spectralScalarWronskian,Prod.snd_add,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,smul_eq_mul]
    field_simp
    linear_combination -z*(D r).2*he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGrowingLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A strict growing-branch margin survives convergence of both the Cauchy
data and the complex WKB coefficients at a fixed observation point. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralGrowingCoefficient_eventual_margin
    (k delta : ℝ) (hk : 0 < k) (u : ℂ × ℂ)
    (hu : spectralScalarFlux u ≠ 0)
    (hmargin : (1/4 : ℝ)*spectralShellNorm k u ≤ ‖spectralGrowingCoefficient k delta u‖)
    (kn : ℕ → ℝ) (an bn : ℕ → ℂ) (un : ℕ → ℂ × ℂ)
    (hkn : Tendsto kn atTop (𝓝 k))
    (han : Tendsto an atTop (𝓝 (k : ℂ)))
    (hbn : Tendsto bn atTop (𝓝 ((k^2+delta : ℝ) : ℂ)))
    (hun : Tendsto un atTop (𝓝 u)) :
    ∀ᶠ n in atTop, (1/8 : ℝ)*spectralShellNorm (kn n) (un n) ≤
      ‖((un n).2+bn n*(un n).1)/(2*an n)‖ := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have huf := (continuous_fst.tendsto u).comp hun
  have hus := (continuous_snd.tendsto u).comp hun
  have hg := ((hus.add (hbn.mul huf)).div (han.const_mul 2)
    (mul_ne_zero (by norm_num) hkC)).norm
  have hg' : Tendsto (fun n => ‖((un n).2+bn n*(un n).1)/(2*an n)‖) atTop
      (𝓝 ‖spectralGrowingCoefficient k delta u‖) := by
    simpa only [spectralGrowingCoefficient,Function.comp_def,Pi.div_apply] using hg
  have hN : Tendsto (fun n => spectralShellNorm (kn n) (un n)) atTop
      (𝓝 (spectralShellNorm k u)) :=
    (hkn.mul huf.norm).add ((hkn.inv₀ hk.ne').mul hus.norm)
  have hNpos : 0 < spectralShellNorm k u := by
    have hval := norm_pos_iff.mpr (spectralScalarFlux_ne_zero_value u hu)
    have hterm : 0 ≤ k⁻¹*‖u.2‖ := by positivity
    change 0 < k*‖u.1‖+k⁻¹*‖u.2‖
    exact add_pos_of_pos_of_nonneg (mul_pos hk hval) hterm
  have hgap : 0 < ‖spectralGrowingCoefficient k delta u‖-(1/8 : ℝ)*spectralShellNorm k u := by
    linarith
  filter_upwards [(hg'.sub (hN.const_mul (1/8 : ℝ))).eventually (lt_mem_nhds hgap)] with n hn
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBWeightedPrimitives
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two exact weighted primitives used in the outer WKB residual integral. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_integral_cube (a b : ℝ) (hab : a≤b) (p g : ℝ → ℝ)
    (hp : ContinuousOn p (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hp0 : ∀ t ∈ Icc a b, 0<p t)
    (hD : ∀ t ∈ Ioo a b, HasDerivAt p (g t/(2*p t)) t) :
    (∫ t in a..b, g t/(p t)^3)=2/p a-2/p b := by
  let A := fun t => (-2 : ℝ)*(p t)⁻¹
  have hAc : ContinuousOn A (Icc a b) := continuousOn_const.mul (hp.inv₀ (fun t ht => (hp0 t ht).ne'))
  have hAd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt A (g t/(p t)^3) t := by
    apply ((hD t ht).inv (hp0 t ⟨ht.1.le,ht.2.le⟩).ne' |>.const_mul (-2)).congr_deriv
    field_simp
  have hi : IntervalIntegrable (fun t => g t/(p t)^3) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (hg.div (hp.pow 3) (fun t ht => pow_ne_zero _ (hp0 t ht).ne'))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hAc hAd hi
  dsimp only [A] at he
  calc
    _ = -2*(p b)⁻¹-(-2*(p a)⁻¹) := he
    _ = _ := by ring

theorem spectralWKB_integral_fifth (a b : ℝ) (hab : a≤b) (p g : ℝ → ℝ)
    (hp : ContinuousOn p (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hp0 : ∀ t ∈ Icc a b, 0<p t)
    (hD : ∀ t ∈ Ioo a b, HasDerivAt p (g t/(2*p t)) t) :
    (∫ t in a..b, g t/(p t)^5)=2/(3*(p a)^3)-2/(3*(p b)^3) := by
  let A := fun t => (-2/3 : ℝ)*((p t)^3)⁻¹
  have hAc : ContinuousOn A (Icc a b) :=
    continuousOn_const.mul ((hp.pow 3).inv₀ (fun t ht => pow_ne_zero _ (hp0 t ht).ne'))
  have hAd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt A (g t/(p t)^5) t := by
    apply (((hD t ht).pow 3).inv (pow_ne_zero _ (hp0 t ⟨ht.1.le,ht.2.le⟩).ne') |>.const_mul (-2/3)).congr_deriv
    simp only [Pi.pow_apply]
    field_simp [(hp0 t ⟨ht.1.le,ht.2.le⟩).ne']
    ring
  have hi : IntervalIntegrable (fun t => g t/(p t)^5) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (hg.div (hp.pow 5) (fun t ht => pow_ne_zero _ (hp0 t ht).ne'))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hAc hAd hi
  dsimp only [A] at he
  calc
    _ = (-2/3)*((p b)^3)⁻¹-((-2/3)*((p a)^3)⁻¹) := he
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralInverseCubeIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact inverse-cubic integration for the far oscillatory error. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectral_inverse_cube_integral (a b : ℝ) (ha : 0<a) (hab : a≤b) :
    (∫ t in a..b, 1/t^3)=1/(2*a^2)-1/(2*b^2) := by
  let A := fun t : ℝ => (-1/2)*(t^2)⁻¹
  have hp (t : ℝ) (ht : t ∈ Icc a b) : t≠0 := (ha.trans_le ht.1).ne'
  have hAc : ContinuousOn A (Icc a b) :=
    continuousOn_const.mul ((continuousOn_id.pow 2).inv₀ (fun t ht => pow_ne_zero _ (hp t ht)))
  have hAd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt A (1/t^3) t := by
    apply (((hasDerivAt_id t).pow 2).inv (pow_ne_zero _ (hp t ⟨ht.1.le,ht.2.le⟩)) |>.const_mul (-1/2)).congr_deriv
    simp only [Pi.pow_apply,id_eq]
    field_simp [hp t ⟨ht.1.le,ht.2.le⟩]
    ring
  have hi : IntervalIntegrable (fun t => 1/t^3) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (continuousOn_const.div (continuousOn_id.pow 3) (fun t ht => pow_ne_zero _ (hp t ht)))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hAc hAd hi
  dsimp only [A] at he
  calc
    _ = (-1/2)*(b^2)⁻¹-(-1/2)*(a^2)⁻¹ := he
    _ = _ := by ring

theorem spectral_inverse_cube_bound (a b : ℝ) (ha : 0<a) (hab : a≤b)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b))
    (hbound : ∀ t ∈ Icc a b, f t≤64/t^3) :
    (∫ t in a..b, f t)≤32/a^2 := by
  have hp (t : ℝ) (ht : t ∈ Icc a b) : t≠0 := (ha.trans_le ht.1).ne'
  have hi : IntervalIntegrable (fun t => 64/t^3) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (continuousOn_const.div (continuousOn_id.pow 3) (fun t ht => pow_ne_zero _ (hp t ht)))
  calc
    _ ≤ ∫ t in a..b, 64/t^3 := intervalIntegral.integral_mono_on hab
      (hf.intervalIntegrable_of_Icc hab) hi hbound
    _ = 64*(1/(2*a^2)-1/(2*b^2)) := by
      rw [show (fun t : ℝ => 64/t^3)=(fun t => 64*(1/t^3)) by funext t; ring,
        intervalIntegral.integral_const_mul,spectral_inverse_cube_integral a b ha hab]
    _ ≤ 32/a^2 := by
      have hb : 0<b := ha.trans_le hab
      have hh : 0≤1/(2*b^2) := by positivity
      calc
        _ ≤ 64*(1/(2*a^2)) := by linarith
        _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBPotentialResidual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The WKB residual written in terms of derivatives of the squared momentum.
These are exactly the two terms integrated away from a turning point. -/

namespace DefocusingNLS

theorem spectralWKB_potential_residual (p d e : ℂ) (hp : p≠0) :
    homogeneousSpectralWKBResidual p (d/(2*p)) (e/(2*p)-d^2/(4*p^3))=
      (5/16 : ℂ)*d^2/p^4-e/(4*p^2) := by
  dsimp only [homogeneousSpectralWKBResidual]
  field_simp [hp]
  ring

theorem spectralWKB_potential_residual_norm (p d e : ℂ) (hp : p≠0) :
    ‖homogeneousSpectralWKBResidual p (d/(2*p)) (e/(2*p)-d^2/(4*p^3))‖≤
      (5/16 : ℝ)*‖d‖^2/‖p‖^4+‖e‖/(4*‖p‖^2) := by
  rw [spectralWKB_potential_residual p d e hp]
  have hb := norm_sub_le ((5/16 : ℂ)*d^2/p^4) (e/(4*p^2))
  norm_num only [norm_div,norm_mul,norm_pow,Complex.norm_ofNat] at hb
  exact hb

theorem spectralWKB_potential_residual_weighted (p d e : ℂ) (k : ℝ)
    (hk : 0<k) (hkp : k≤‖p‖) :
    ‖homogeneousSpectralWKBResidual p (d/(2*p)) (e/(2*p)-d^2/(4*p^3))‖/‖p‖≤
      (5/16 : ℝ)*‖d‖^2/k^5+‖e‖/(4*k^3) := by
  have hp0 : 0<‖p‖ := hk.trans_le hkp
  calc
    _ ≤ ((5/16 : ℝ)*‖d‖^2/‖p‖^4+‖e‖/(4*‖p‖^2))/‖p‖ :=
      div_le_div_of_nonneg_right (spectralWKB_potential_residual_norm p d e (norm_pos_iff.mp hp0)) hp0.le
    _ = (5/16 : ℝ)*‖d‖^2/‖p‖^5+‖e‖/(4*‖p‖^3) := by field_simp
    _ ≤ _ := by gcongr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBSquareRootJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact first two momentum derivatives used in the WKB residual. -/

namespace DefocusingNLS

theorem spectralComplexSqrt_slope_hasDerivAt (Z d : ℝ → ℂ) (e : ℂ) (r : ℝ)
    (hZ : HasDerivAt Z (d r) r) (hd : HasDerivAt d e r) (hRe : 0<(Z r).re) :
    HasDerivAt (fun t => d t/(2*Complex.sqrt (Z t)))
      (e/(2*Complex.sqrt (Z r))-(d r)^2/(4*(Complex.sqrt (Z r))^3)) r := by
  have hp := spectralComplexSqrt_hasDerivAt Z (d r) r hZ hRe
  have hz : Z r≠0 := by intro he; rw [he] at hRe; norm_num at hRe
  have hp0 := spectralComplexSqrt_ne_zero (Z r) hz
  apply (hd.div (hp.const_mul 2) (mul_ne_zero (by norm_num) hp0)).congr_deriv
  field_simp [hp0]
  ring

theorem spectralWKBSquaredMomentum_re (sign F gamma : ℝ) :
    (spectralWKBSquaredMomentum sign F gamma).re=sign*F := by
  simp only [spectralWKBSquaredMomentum,Complex.mul_re,Complex.add_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero]

theorem spectralWKBSquaredMomentum_norm_lower (sign F gamma : ℝ)
    (hs : sign^2=1) : |F|≤‖spectralWKBSquaredMomentum sign F gamma‖ := by
  have hsign : |sign|=1 := by nlinarith [sq_abs sign,abs_nonneg sign]
  have he : |(spectralWKBSquaredMomentum sign F gamma).re|=|F| := by
    rw [spectralWKBSquaredMomentum_re,abs_mul,hsign,one_mul]
  rw [← he]
  exact Complex.abs_re_le_norm _

theorem spectralWKBSqrt_frequency_lower (sign F gamma : ℝ) (hs : sign^2=1) :
    Real.sqrt |F|≤‖Complex.sqrt (spectralWKBSquaredMomentum sign F gamma)‖ := by
  have hn := spectralWKBSquaredMomentum_norm_lower sign F gamma hs
  have hp := spectralComplexSqrt_norm_sq (spectralWKBSquaredMomentum sign F gamma)
  have hsq := Real.sq_sqrt (abs_nonneg F)
  nlinarith [Real.sqrt_nonneg |F|,norm_nonneg (Complex.sqrt (spectralWKBSquaredMomentum sign F gamma))]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleFrequencyJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Momentum jets for the actual scalar Liouville frequency on either side of its turn. -/

namespace DefocusingNLS

theorem spectralLiouvilleSlope_hasDerivAt (eta r : ℝ) (hr : 0 < r) :
    HasDerivAt (spectralLiouvilleSlope eta) (spectralLiouvilleSecond eta r) r := by
  have hd := ((hasDerivAt_id r).div_const 8).add
    ((((hasDerivAt_id r).pow 3).inv (pow_ne_zero 3 hr.ne')).const_mul (2*(eta+99/4)))
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    dsimp only [spectralLiouvilleSlope,Pi.add_apply,Pi.inv_apply,Pi.pow_apply,id_eq]
    ring
  · dsimp only [spectralLiouvilleSecond,Pi.pow_apply,id_eq]
    field_simp [hr.ne']
    ring

theorem spectralLiouvilleMomentum_hasDerivAt (sign h b eta omega gamma r : ℝ)
    (hr : 0 < r) (hpos : 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega r) :
    HasDerivAt (spectralLiouvilleMomentum sign h b eta omega gamma)
      ((sign : ℂ)*(spectralLiouvilleSlope eta r : ℂ)/
        (2*spectralLiouvilleMomentum sign h b eta omega gamma r)) r := by
  have hd := ((homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega r hr).ofReal_comp.add_const
    (Complex.I*(gamma : ℂ))).const_mul (sign : ℂ)
  exact spectralComplexSqrt_hasDerivAt _ _ r hd
    (by simpa only [spectralWKBSquaredMomentum_re] using hpos)

theorem spectralLiouvilleMomentumSlope_hasDerivAt (sign h b eta omega gamma r : ℝ)
    (hr : 0 < r) (hpos : 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega r) :
    HasDerivAt (fun t => (sign : ℂ)*(spectralLiouvilleSlope eta t : ℂ)/
        (2*spectralLiouvilleMomentum sign h b eta omega gamma t))
      ((sign : ℂ)*(spectralLiouvilleSecond eta r : ℂ)/
        (2*spectralLiouvilleMomentum sign h b eta omega gamma r)-
      ((sign : ℂ)*(spectralLiouvilleSlope eta r : ℂ))^2/
        (4*(spectralLiouvilleMomentum sign h b eta omega gamma r)^3)) r := by
  have hd := ((homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega r hr).ofReal_comp.add_const
    (Complex.I*(gamma : ℂ))).const_mul (sign : ℂ)
  have he := (spectralLiouvilleSlope_hasDerivAt eta r hr).ofReal_comp.const_mul (sign : ℂ)
  exact spectralComplexSqrt_slope_hasDerivAt _ _ _ r hd he
    (by simpa only [spectralWKBSquaredMomentum_re] using hpos)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleResidual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact residual of the complex Liouville momentum is controlled by the
real frequency derivatives, on either side of a turning point. -/

namespace DefocusingNLS

theorem spectralLiouville_weighted_residual_le
    (sign h b eta omega gamma r : ℝ) (hs : sign^2=1)
    (hF : homogeneousSpectralLocalizationFrequency h b eta omega r≠0) :
    ‖spectralLiouvilleResidual sign h b eta omega gamma r‖/
        ‖spectralLiouvilleMomentum sign h b eta omega gamma r‖≤
      (5/16 : ℝ)*(spectralLiouvilleSlope eta r)^2/
        (Real.sqrt |homogeneousSpectralLocalizationFrequency h b eta omega r|)^5+
      |spectralLiouvilleSecond eta r|/
        (4*(Real.sqrt |homogeneousSpectralLocalizationFrequency h b eta omega r|)^3) := by
  have hk : 0<Real.sqrt |homogeneousSpectralLocalizationFrequency h b eta omega r| :=
    Real.sqrt_pos.2 (abs_pos.2 hF)
  have hsp : |sign|=1 := by nlinarith [sq_abs sign,abs_nonneg sign]
  have hh := spectralWKB_potential_residual_weighted
    (spectralLiouvilleMomentum sign h b eta omega gamma r)
    ((sign : ℂ)*(spectralLiouvilleSlope eta r : ℂ))
    ((sign : ℂ)*(spectralLiouvilleSecond eta r : ℂ))
    (Real.sqrt |homogeneousSpectralLocalizationFrequency h b eta omega r|) hk
    (spectralWKBSqrt_frequency_lower sign
      (homogeneousSpectralLocalizationFrequency h b eta omega r) gamma hs)
  simpa only [spectralLiouvilleResidual,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    hsp,one_mul,sq_abs] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleResidualContinuity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity of the actual complex WKB residual away from the turning point. -/

open Set
namespace DefocusingNLS

theorem spectralLiouvilleResidual_continuousOn
    (sign h b eta omega gamma a c : ℝ) (hs : sign^2=1)
    (ha : 0<a) (hF : ∀ t ∈ Icc a c,
      0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega t) :
    ContinuousOn (spectralLiouvilleResidual sign h b eta omega gamma) (Icc a c) ∧
    ContinuousOn (fun t => ‖spectralLiouvilleResidual sign h b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum sign h b eta omega gamma t‖) (Icc a c) := by
  let p := spectralLiouvilleMomentum sign h b eta omega gamma
  let D := fun t => (sign : ℂ)*(spectralLiouvilleSlope eta t : ℂ)
  let E := fun t => (sign : ℂ)*(spectralLiouvilleSecond eta t : ℂ)
  have ht0 (t : ℝ) (ht : t ∈ Icc a c) : 0<t := ha.trans_le ht.1
  have hp : ContinuousOn p (Icc a c) := fun t ht =>
    (spectralLiouvilleMomentum_hasDerivAt sign h b eta omega gamma t (ht0 t ht)
      (hF t ht)).continuousAt.continuousWithinAt
  have hpn (t : ℝ) (ht : t ∈ Icc a c) : p t≠0 := by
    have hf : homogeneousSpectralLocalizationFrequency h b eta omega t≠0 := by
      intro he
      have := hF t ht
      rw [he,mul_zero] at this
      exact lt_irrefl _ this
    have hk := spectralWKBSqrt_frequency_lower sign
      (homogeneousSpectralLocalizationFrequency h b eta omega t) gamma hs
    have hkn := Real.sqrt_pos.2 (abs_pos.2 hf)
    exact norm_pos_iff.mp (lt_of_lt_of_le hkn hk)
  have hg : ContinuousOn (spectralLiouvilleSlope eta) (Icc a c) :=
    fun t ht => (spectralLiouvilleSlope_hasDerivAt eta t (ht0 t ht)).continuousAt.continuousWithinAt
  have he : ContinuousOn (spectralLiouvilleSecond eta) (Icc a c) := by
    apply continuousOn_const.sub
    apply continuousOn_const.div (continuousOn_id.pow 4)
    exact fun t ht => pow_ne_zero _ (ht0 t ht).ne'
  have hD : ContinuousOn D (Icc a c) := continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hg)
  have hE : ContinuousOn E (Icc a c) := continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn he)
  have hres : ContinuousOn (spectralLiouvilleResidual sign h b eta omega gamma) (Icc a c) := by
    have hc : ContinuousOn (fun t => (5/16 : ℂ)*(D t)^2/(p t)^4-
        E t/(4*(p t)^2)) (Icc a c) :=
      ((continuousOn_const.mul (hD.pow 2)).div (hp.pow 4)
      (fun t ht => pow_ne_zero _ (hpn t ht))).sub
      (hE.div (continuousOn_const.mul (hp.pow 2))
        (fun t ht => mul_ne_zero (by norm_num) (pow_ne_zero _ (hpn t ht))))
    apply hc.congr
    intro t ht
    exact spectralWKB_potential_residual (p t) (D t) (E t) (hpn t ht)
  exact ⟨hres,hres.norm.div hp.norm (fun t ht => norm_ne_zero_iff.mpr (hpn t ht))⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Transfer for an actual scalar equation from the explicitly constructed WKB
frame. All frame equations and its nonzero Wronskian are discharged here. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_actual_transfer
    (R E : ℝ) (hRE : R≤ E) (chi : ℂ) (hchi : ‖chi‖=1)
    (p v w : ℝ → ℂ) (q : ℝ → ℂ × ℂ) (k : ℝ → ℝ)
    (hp : ContinuousOn p (Icc R E)) (hv : ContinuousOn v (Icc R E))
    (hw : ContinuousOn w (Icc R E)) (hq : ContinuousOn q (Icc R E))
    (hk : ContinuousOn k (Icc R E)) (hk0 : ∀ r ∈ Icc R E, 0<k r)
    (hkp : ∀ r ∈ Icc R E, (k r)^2=‖p r‖)
    (hpD : ∀ r ∈ Ioo R E, HasDerivAt p (v r) r)
    (hvD : ∀ r ∈ Ioo R E, HasDerivAt v (w r) r)
    (hsmall : ∀ r ∈ Icc R E, ‖v r‖≤‖p r‖^2)
    (hH : MonotoneOn (fun r => (spectralWKBPhase R chi p r).re) (Icc R E))
    (hODE : ∀ r ∈ Ioo R E, HasDerivAt q
      (spectralScalarField (-chi^2*(p r)^2) (q r)) r) :
    ∀ r ∈ Icc R E, spectralShellNorm (k r) (q r)≤
      (25/4 : ℝ)*spectralShellNorm (k R) (q R)*
        Real.exp ((spectralWKBPhase R chi p r).re-(spectralWKBPhase R chi p R).re+
          ∫ t in R..r, (25/4 : ℝ)*‖homogeneousSpectralWKBResidual (p t) (v t) (w t)‖/(k t)^2) := by
  have hp0 (r : ℝ) (hr : r ∈ Icc R E) : p r≠0 := by
    apply norm_pos_iff.mp
    rw [← hkp r hr]
    exact sq_pos_of_pos (hk0 r hr)
  let e := fun r => -homogeneousSpectralWKBResidual (p r) (v r) (w r)
  let V := fun r => -(chi^2*(p r)^2-e r)
  let D := spectralWKBFrame R chi p v
  let U := spectralWKBFrame R (-chi) p v
  let H := fun r => (spectralWKBPhase R chi p r).re
  have he : ContinuousOn e (Icc R E) := by
    exact ((continuousOn_const.mul ((hv.div hp hp0).pow 2)).sub
      (hw.div (continuousOn_const.mul hp)
        (fun r hr => mul_ne_zero (by norm_num) (hp0 r hr)))).neg
  have hDc := spectralWKBFrame_continuousOn R E hRE chi p v hp hv hp0
  have hUc := spectralWKBFrame_continuousOn R E hRE (-chi) p v hp hv hp0
  have hHc : ContinuousOn H (Icc R E) :=
    Complex.continuous_re.comp_continuousOn (spectralWKBPhase_continuousOn R E hRE chi p hp)
  have hD (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt D (spectralScalarField (V t) (D t)) t := by
    simpa only [V,e,sub_neg_eq_add] using
      spectralWKBFrame_hasDerivAt R E chi p v hp hv hp0 (w t) t ht (hpD t ht) (hvD t ht)
  have hU (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt U (spectralScalarField (V t) (U t)) t := by
    have hh := spectralWKBFrame_hasDerivAt R E (-chi) p v hp hv hp0 (w t) t ht (hpD t ht) (hvD t ht)
    simpa only [V,e,sub_neg_eq_add,neg_sq] using hh
  have hODE' (t : ℝ) (ht : t ∈ Ioo R E) :
      HasDerivAt q (spectralScalarField (V t) (q t)+(0,e t*(q t).1)) t := by
    apply (hODE t ht).congr_deriv
    apply Prod.ext
    · simp only [spectralScalarField,Prod.fst_add,add_zero]
    · dsimp only [spectralScalarField,Prod.snd_add,V]
      ring
  have hnorm : ‖(-2 : ℂ)*chi‖=2 := by rw [norm_mul,hchi,mul_one]; norm_num
  have hDb (t : ℝ) (ht : t ∈ Icc R E) :
      spectralShellNorm (k t) (D t)≤(5/2 : ℝ)*Real.exp (H t) := by
    exact spectralWKBState_shell_bound chi (p t) (v t) _ _ (k t) (hk0 t ht) (hkp t ht)
      (spectralWKBAmplitude_normalization R E hRE _ p v hp hv hp0 hpD
        (spectralWKBInitialAmplitude_normalization (p R) (hp0 R ⟨le_rfl,hRE⟩)) t ht)
      hchi.le (hsmall t ht)
  have hUb (t : ℝ) (ht : t ∈ Icc R E) :
      spectralShellNorm (k t) (U t)≤(5/2 : ℝ)*Real.exp (-H t) := by
    have hh := spectralWKBState_shell_bound (-chi) (p t) (v t)
      (spectralWKBAmplitude R (spectralWKBInitialAmplitude (p R)) p v t)
      (spectralWKBPhase R (-chi) p t) (k t) (hk0 t ht) (hkp t ht)
      (spectralWKBAmplitude_normalization R E hRE _ p v hp hv hp0 hpD
        (spectralWKBInitialAmplitude_normalization (p R) (hp0 R ⟨le_rfl,hRE⟩)) t ht)
      (by simpa only [norm_neg] using hchi.le) (hsmall t ht)
    have hsre : (spectralWKBPhase R (-chi) p t).re= -H t := by
      dsimp only [spectralWKBPhase,H]
      rw [neg_mul,Complex.neg_re]
    change spectralShellNorm (k t) (U t)≤(5/2 : ℝ)*Real.exp ((spectralWKBPhase R (-chi) p t).re) at hh
    rw [hsre] at hh
    exact hh
  have ht := spectral_perturbed_transfer R E (5/2) 2 hRE (by norm_num) (by norm_num)
    D U q V e ((-2 : ℂ)*chi) k H hDc hUc hq he hk hHc hk0 hH
    (by rw [hnorm])
    (spectralWKBFrame_wronskian R E hRE chi p v hp hv hp0 hpD) hD hU hODE' hDb hUb
  simpa only [e,norm_neg,show (2 : ℝ)*(5/2)^2/2=25/4 by norm_num] using ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Apply the constructed WKB frame to the actual Liouville equation. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouville_transfer (sign h b eta omega gamma R E : ℝ)
    (hs : sign^2=1) (hR : 0<R) (hRE : R≤E) (chi : ℂ) (hchi : ‖chi‖=1)
    (hchi2 : chi^2*(sign : ℂ)=-1)
    (hF : ∀ t ∈ Icc R E, 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega t)
    (hsmall : ∀ t ∈ Icc R E, |spectralLiouvilleSlope eta t|≤
      2*‖spectralLiouvilleMomentum sign h b eta omega gamma t‖^3)
    (hphase : ∀ t ∈ Ioo R E, 0≤(chi*spectralLiouvilleMomentum sign h b eta omega gamma t).re)
    (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc R E))
    (hODE : ∀ t ∈ Ioo R E, HasDerivAt q
      (spectralScalarField ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+
        Complex.I*(gamma : ℂ)) (q t)) t) :
    ∀ r ∈ Icc R E,
      spectralShellNorm (Real.sqrt ‖spectralLiouvilleMomentum sign h b eta omega gamma r‖) (q r)≤
      (25/4 : ℝ)*spectralShellNorm
        (Real.sqrt ‖spectralLiouvilleMomentum sign h b eta omega gamma R‖) (q R)*
      Real.exp ((spectralWKBPhase R chi (spectralLiouvilleMomentum sign h b eta omega gamma) r).re-
        (spectralWKBPhase R chi (spectralLiouvilleMomentum sign h b eta omega gamma) R).re+
        ∫ t in R..r, (25/4 : ℝ)*‖spectralLiouvilleResidual sign h b eta omega gamma t‖/
          ‖spectralLiouvilleMomentum sign h b eta omega gamma t‖) := by
  let p := spectralLiouvilleMomentum sign h b eta omega gamma
  let D := fun t => (sign : ℂ)*(spectralLiouvilleSlope eta t : ℂ)
  let B := fun t => (sign : ℂ)*(spectralLiouvilleSecond eta t : ℂ)
  let v := fun t => D t/(2*p t)
  let w := fun t => B t/(2*p t)-(D t)^2/(4*(p t)^3)
  let k := fun t => Real.sqrt ‖p t‖
  have ht0 (t : ℝ) (ht : t ∈ Icc R E) : 0<t := hR.trans_le ht.1
  have hpD (t : ℝ) (ht : t ∈ Icc R E) : HasDerivAt p (v t) t :=
    spectralLiouvilleMomentum_hasDerivAt sign h b eta omega gamma t (ht0 t ht) (hF t ht)
  have hvD (t : ℝ) (ht : t ∈ Icc R E) : HasDerivAt v (w t) t :=
    spectralLiouvilleMomentumSlope_hasDerivAt sign h b eta omega gamma t (ht0 t ht) (hF t ht)
  have hp : ContinuousOn p (Icc R E) := fun t ht => (hpD t ht).continuousAt.continuousWithinAt
  have hv : ContinuousOn v (Icc R E) := fun t ht => (hvD t ht).continuousAt.continuousWithinAt
  have hpn (t : ℝ) (ht : t ∈ Icc R E) : p t≠0 := by
    have hf : homogeneousSpectralLocalizationFrequency h b eta omega t≠0 := by
      intro he
      have hh := hF t ht
      rw [he,mul_zero] at hh
      exact lt_irrefl _ hh
    have hk := spectralWKBSqrt_frequency_lower sign
      (homogeneousSpectralLocalizationFrequency h b eta omega t) gamma hs
    exact norm_pos_iff.mp ((Real.sqrt_pos.2 (abs_pos.2 hf)).trans_le hk)
  have hg : ContinuousOn (spectralLiouvilleSlope eta) (Icc R E) := fun t ht =>
    (spectralLiouvilleSlope_hasDerivAt eta t (ht0 t ht)).continuousAt.continuousWithinAt
  have hb : ContinuousOn (spectralLiouvilleSecond eta) (Icc R E) := by
    apply continuousOn_const.sub
    apply continuousOn_const.div (continuousOn_id.pow 4)
    exact fun t ht => pow_ne_zero _ (ht0 t ht).ne'
  have hD : ContinuousOn D (Icc R E) := continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hg)
  have hB : ContinuousOn B (Icc R E) := continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hb)
  have hw : ContinuousOn w (Icc R E) :=
    (hB.div (continuousOn_const.mul hp) (fun t ht => mul_ne_zero (by norm_num) (hpn t ht))).sub
      ((hD.pow 2).div (continuousOn_const.mul (hp.pow 3))
        (fun t ht => mul_ne_zero (by norm_num) (pow_ne_zero _ (hpn t ht))))
  have hk : ContinuousOn k (Icc R E) := Real.continuous_sqrt.comp_continuousOn hp.norm
  have hk0 (t : ℝ) (ht : t ∈ Icc R E) : 0<k t := Real.sqrt_pos.2 (norm_pos_iff.mpr (hpn t ht))
  have hk2 (t : ℝ) : (k t)^2=‖p t‖ := Real.sq_sqrt (norm_nonneg _)
  have hsign : |sign|=1 := by nlinarith [sq_abs sign,abs_nonneg sign]
  have hsv (t : ℝ) (ht : t ∈ Icc R E) : ‖v t‖≤‖p t‖^2 := by
    have hpos : 0<‖p t‖ := norm_pos_iff.mpr (hpn t ht)
    dsimp only [v,D]
    simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,hsign,
      one_mul,Complex.norm_ofNat]
    apply (div_le_iff₀ (by positivity : 0<2*‖p t‖)).mpr
    nlinarith [hsmall t ht]
  have hqD (t : ℝ) (ht : t ∈ Ioo R E) :
      HasDerivAt q (spectralScalarField (-chi^2*(p t)^2) (q t)) t := by
    have hsq : (p t)^2=(sign : ℂ)*
        ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+Complex.I*(gamma : ℂ)) :=
      spectralComplexSqrt_sq _
    have he : -chi^2*(p t)^2=
        (homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+Complex.I*(gamma : ℂ) := by
      rw [hsq]
      calc
        _ = -(chi^2*(sign : ℂ))*
            ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+Complex.I*(gamma : ℂ)) := by ring
        _ = _ := by rw [hchi2]; ring
    rw [he]
    exact hODE t ht
  have hh := spectralWKB_actual_transfer R E hRE chi hchi p v w q k hp hv hw hq hk hk0
    (fun t _ => hk2 t) (fun t ht => hpD t ⟨ht.1.le,ht.2.le⟩)
    (fun t ht => hvD t ⟨ht.1.le,ht.2.le⟩) hsv
    (spectralWKBPhase_monotone R E hRE chi p hp hphase) hqD
  intro r hr
  have hresult := hh r hr
  simp only [hk2] at hresult
  exact hresult

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBTerminalError
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Terminal transfer error for the constructed WKB frame on an oscillatory
interval. The bounded real action is retained in the explicit constant. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_terminal_error
    (R E B J : ℝ) (hRE : R ≤ E) (chi : ℂ) (hchi : ‖chi‖ = 1)
    (p v w : ℝ → ℂ) (q : ℝ → ℂ × ℂ) (k : ℝ → ℝ)
    (hp : ContinuousOn p (Icc R E)) (hv : ContinuousOn v (Icc R E))
    (hw : ContinuousOn w (Icc R E)) (hq : ContinuousOn q (Icc R E))
    (hk : ContinuousOn k (Icc R E)) (hk0 : ∀ r ∈ Icc R E, 0 < k r)
    (hkp : ∀ r ∈ Icc R E, (k r)^2 = ‖p r‖)
    (hpD : ∀ r ∈ Ioo R E, HasDerivAt p (v r) r)
    (hvD : ∀ r ∈ Ioo R E, HasDerivAt v (w r) r)
    (hsmall : ∀ r ∈ Icc R E, ‖v r‖ ≤ ‖p r‖^2)
    (hphase : ∀ r ∈ Icc R E, |(spectralWKBPhase R chi p r).re| ≤ B)
    (hJ : (∫ r in R..E, ‖homogeneousSpectralWKBResidual (p r) (v r) (w r)‖/(k r)^2) ≤ J)
    (hODE : ∀ r ∈ Ioo R E, HasDerivAt q
      (spectralScalarField (-chi^2*(p r)^2) (q r)) r) :
    let D := spectralWKBFrame R chi p v
    let U := spectralWKBFrame R (-chi) p v
    let W := (-2 : ℂ)*chi
    let C := (5/2 : ℝ)*Real.exp B
    spectralShellNorm (k R)
      (q R - ((spectralScalarWronskian (q E) (U E)/W) • D R +
        (spectralScalarWronskian (D E) (q E)/W) • U R)) ≤
      (2*(C^2)^2*Real.exp (C^2*J)*J)*spectralShellNorm (k E) (q E) := by
  dsimp only
  have hp0 (r : ℝ) (hr : r ∈ Icc R E) : p r≠0 := by
    apply norm_pos_iff.mp
    rw [← hkp r hr]
    exact sq_pos_of_pos (hk0 r hr)
  let e := fun r => -homogeneousSpectralWKBResidual (p r) (v r) (w r)
  let V := fun r => -(chi^2*(p r)^2-e r)
  let D := spectralWKBFrame R chi p v
  let U := spectralWKBFrame R (-chi) p v
  let H := fun r => (spectralWKBPhase R chi p r).re
  have he : ContinuousOn e (Icc R E) := by
    exact ((continuousOn_const.mul ((hv.div hp hp0).pow 2)).sub
      (hw.div (continuousOn_const.mul hp)
        (fun r hr => mul_ne_zero (by norm_num) (hp0 r hr)))).neg
  have hDc := spectralWKBFrame_continuousOn R E hRE chi p v hp hv hp0
  have hUc := spectralWKBFrame_continuousOn R E hRE (-chi) p v hp hv hp0
  have hD (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt D (spectralScalarField (V t) (D t)) t := by
    simpa only [V,e,sub_neg_eq_add] using
      spectralWKBFrame_hasDerivAt R E chi p v hp hv hp0 (w t) t ht (hpD t ht) (hvD t ht)
  have hU (t : ℝ) (ht : t ∈ Ioo R E) : HasDerivAt U (spectralScalarField (V t) (U t)) t := by
    have hh := spectralWKBFrame_hasDerivAt R E (-chi) p v hp hv hp0 (w t) t ht (hpD t ht) (hvD t ht)
    simpa only [V,e,sub_neg_eq_add,neg_sq] using hh
  have hODE' (t : ℝ) (ht : t ∈ Ioo R E) :
      HasDerivAt q (spectralScalarField (V t) (q t)+(0,e t*(q t).1)) t := by
    apply (hODE t ht).congr_deriv
    apply Prod.ext
    · simp only [spectralScalarField,Prod.fst_add,add_zero]
    · dsimp only [spectralScalarField,Prod.snd_add,V]
      ring
  have hnorm : ‖(-2 : ℂ)*chi‖=2 := by rw [norm_mul,hchi,mul_one]; norm_num
  have hDb0 (t : ℝ) (ht : t ∈ Icc R E) :
      spectralShellNorm (k t) (D t)≤(5/2 : ℝ)*Real.exp (H t) := by
    exact spectralWKBState_shell_bound chi (p t) (v t) _ _ (k t) (hk0 t ht) (hkp t ht)
      (spectralWKBAmplitude_normalization R E hRE _ p v hp hv hp0 hpD
        (spectralWKBInitialAmplitude_normalization (p R) (hp0 R ⟨le_rfl,hRE⟩)) t ht)
      hchi.le (hsmall t ht)
  have hUb0 (t : ℝ) (ht : t ∈ Icc R E) :
      spectralShellNorm (k t) (U t)≤(5/2 : ℝ)*Real.exp (-H t) := by
    have hh := spectralWKBState_shell_bound (-chi) (p t) (v t)
      (spectralWKBAmplitude R (spectralWKBInitialAmplitude (p R)) p v t)
      (spectralWKBPhase R (-chi) p t) (k t) (hk0 t ht) (hkp t ht)
      (spectralWKBAmplitude_normalization R E hRE _ p v hp hv hp0 hpD
        (spectralWKBInitialAmplitude_normalization (p R) (hp0 R ⟨le_rfl,hRE⟩)) t ht)
      (by simpa only [norm_neg] using hchi.le) (hsmall t ht)
    have hsre : (spectralWKBPhase R (-chi) p t).re= -H t := by
      dsimp only [spectralWKBPhase,H]
      rw [neg_mul,Complex.neg_re]
    change spectralShellNorm (k t) (U t)≤(5/2 : ℝ)*Real.exp ((spectralWKBPhase R (-chi) p t).re) at hh
    rw [hsre] at hh
    exact hh
  let C := (5/2 : ℝ)*Real.exp B
  have hC : 0 ≤ C := by dsimp only [C] <;> positivity
  have hDb (t : ℝ) (ht : t ∈ Icc R E) : spectralShellNorm (k t) (D t) ≤ C := by
    apply (hDb0 t ht).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((le_abs_self (H t)).trans (hphase t ht)))
      (by norm_num)
  have hUb (t : ℝ) (ht : t ∈ Icc R E) : spectralShellNorm (k t) (U t) ≤ C := by
    apply (hUb0 t ht).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((neg_le_abs (H t)).trans (hphase t ht)))
      (by norm_num)
  have hVc : ContinuousOn V (Icc R E) :=
    ((continuousOn_const.mul (hp.pow 2)).sub he).neg
  have herr := spectral_bounded_frame_terminal_error R E C 2 J hRE hC (by norm_num)
    D U q V e ((-2 : ℂ)*chi) k hDc hUc hq hVc he hk hk0 (by rw [hnorm])
    (spectralWKBFrame_wronskian R E hRE chi p v hp hv hp0 hpD) hD hU hODE' hDb hUb
    (by simpa only [e,norm_neg] using hJ)
  simpa only [C,D,U,show 2*C^2/2=C^2 by ring] using herr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralOscillatoryData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact normalized outgoing Cauchy data and their nonzero flux. -/

namespace DefocusingNLS

theorem spectralOscillatoryData_flux (h k : ℝ) (hk : k≠0) :
    spectralScalarFlux (spectralOscillatoryData h k)=h := by
  have hkC : (k : ℂ)≠0 := by exact_mod_cast hk
  have he : star (spectralOscillatoryData h k).1*(spectralOscillatoryData h k).2=
      (h : ℂ)*Complex.I := by
    simp only [spectralOscillatoryData,Complex.star_def,map_inv₀,Complex.conj_ofReal]
    field_simp [hkC]
  change (star (spectralOscillatoryData h k).1*(spectralOscillatoryData h k).2).im=h
  rw [he]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.ofReal_im,Complex.I_re,
    mul_one,mul_zero,add_zero]

theorem spectralOscillatoryData_norm (h k K : ℝ) (hh : h^2=1) (hk : 0<k) :
    spectralShellNorm K (spectralOscillatoryData h k)=K/k+k/K := by
  have habs : |h|=1 := by nlinarith [sq_abs h,abs_nonneg h]
  simp only [spectralShellNorm,spectralOscillatoryData,norm_inv,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hk,Complex.norm_I,habs,one_mul]
  ring

theorem spectralOscillatoryData_norm_le_three (h k K : ℝ) (hh : h^2=1) (hk : 0<k)
    (hlo : k≤K) (hhi : K≤2*k) :
    spectralShellNorm K (spectralOscillatoryData h k)≤3 := by
  have hK : 0<K := hk.trans_le hlo
  rw [spectralOscillatoryData_norm h k K hh hk]
  have h1 : K/k≤2 := (div_le_iff₀ hk).2 (by linarith)
  have h2 : k/K≤1 := (div_le_iff₀ hK).2 (by simpa using hlo)
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBSlopeError
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The WKB slope at the remote endpoint differs from the prescribed outgoing
slope by the imaginary-potential error and the amplitude derivative. -/

namespace DefocusingNLS

theorem spectralWKB_oscillatory_slope_error (h F gamma g : ℝ)
    (hh : h^2 = 1) (hF : 0 < F) :
    ‖((h : ℂ)*Complex.I)*(Real.sqrt F : ℂ) -
      homogeneousSpectralWKBLog ((h : ℂ)*Complex.I)
        (Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ)))
        ((g : ℂ)/(2*Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))))‖ ≤
      |gamma|/Real.sqrt F + |g|/(4*F) := by
  let p := Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))
  have hsp : 0 < Real.sqrt F := Real.sqrt_pos.mpr hF
  have hlo : Real.sqrt F ≤ ‖p‖ := by
    simpa only [spectralWKBSquaredMomentum,Complex.ofReal_one,one_mul,abs_of_pos hF] using
      spectralWKBSqrt_frequency_lower 1 F gamma (by norm_num)
  have hpn : p ≠ 0 := norm_pos_iff.mp (hsp.trans_le hlo)
  have hpp : 0 < ‖p‖ := hsp.trans_le hlo
  have hp2 : F ≤ ‖p‖^2 := by nlinarith [Real.sq_sqrt hF.le]
  have hhabs : |h| = 1 := by nlinarith [sq_abs h,abs_nonneg h]
  have hchi : ‖(h : ℂ)*Complex.I‖ = 1 := by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,hhabs,Complex.norm_I,mul_one]
  have he : ((h : ℂ)*Complex.I)*(Real.sqrt F : ℂ) -
      homogeneousSpectralWKBLog ((h : ℂ)*Complex.I) p ((g : ℂ)/(2*p)) =
      ((h : ℂ)*Complex.I)*((Real.sqrt F : ℂ)-p) + (g : ℂ)/(4*p^2) := by
    dsimp only [homogeneousSpectralWKBLog]
    field_simp
    ring
  rw [he]
  calc
    _ ≤ ‖((h : ℂ)*Complex.I)*((Real.sqrt F : ℂ)-p)‖ + ‖(g : ℂ)/(4*p^2)‖ := norm_add_le _ _
    _ = ‖p-(Real.sqrt F : ℂ)‖ + |g|/(4*‖p‖^2) := by
      rw [norm_mul,hchi,one_mul,norm_sub_rev,norm_div,norm_mul,norm_pow]
      simp only [Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
    _ ≤ |gamma|/Real.sqrt F + |g|/(4*F) :=
      add_le_add (spectralComplexSqrt_approx F gamma hF)
        (div_le_div_of_nonneg_left (abs_nonneg g) (by positivity)
          (mul_le_mul_of_nonneg_left hp2 (by norm_num)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBRemoteMismatch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! At a remote endpoint the normalized slope mismatch is of order E⁻²,
uniformly under the radial frequency and derivative bounds. -/

namespace DefocusingNLS

theorem spectralWKB_remote_mismatch (h F gamma g E : ℝ)
    (hh : h^2 = 1) (hE : 0 < E) (hF : E^2/32 ≤ F) (hg : |g| ≤ 4*F/E) :
    ‖((h : ℂ)*Complex.I)*(Real.sqrt F : ℂ) -
      homogeneousSpectralWKBLog ((h : ℂ)*Complex.I)
        (Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ)))
        ((g : ℂ)/(2*Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))))‖ / Real.sqrt F ≤
      (32*|gamma|+8)/E^2 := by
  have hFp : 0 < F := (by positivity : 0 < E^2/32).trans_le hF
  have hS : 0 < Real.sqrt F := Real.sqrt_pos.mpr hFp
  have hSq := Real.sq_sqrt hFp.le
  have hSlo : E/8 ≤ Real.sqrt F := by
    apply (sq_le_sq₀ (by positivity : 0 ≤ E/8) hS.le).mp
    nlinarith [sq_nonneg E]
  have hγ : |gamma|/Real.sqrt F/Real.sqrt F ≤ 32*|gamma|/E^2 := by
    calc
      _ = |gamma|/F := by rw [div_div,← sq,hSq]
      _ ≤ |gamma|/(E^2/32) := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hF
      _ = _ := by ring
  have hg' : |g|/(4*F) ≤ 1/E := by
    apply (div_le_iff₀ (by positivity : 0 < 4*F)).mpr
    exact hg.trans_eq (by ring)
  have hrem : (1/E)/Real.sqrt F ≤ 8/E^2 := by
    calc
      _ ≤ (1/E)/(E/8) := div_le_div_of_nonneg_left (by positivity) (by positivity) hSlo
      _ = _ := by ring
  calc
    _ ≤ (|gamma|/Real.sqrt F+|g|/(4*F))/Real.sqrt F :=
      div_le_div_of_nonneg_right (spectralWKB_oscillatory_slope_error h F gamma g hh hFp) hS.le
    _ = |gamma|/Real.sqrt F/Real.sqrt F + (|g|/(4*F))/Real.sqrt F := add_div _ _ _
    _ ≤ 32*|gamma|/E^2 + (1/E)/Real.sqrt F :=
      add_le_add hγ (div_le_div_of_nonneg_right hg' hS.le)
    _ ≤ 32*|gamma|/E^2 + 8/E^2 := add_le_add le_rfl hrem
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralOscillatoryMismatch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The prescribed outgoing data select the WKB branch up to the remote
slope error, measured in the same weighted Cauchy norm. -/

namespace DefocusingNLS

theorem spectralCauchy_slope_error_norm (k : ℝ) (q u : ℂ × ℂ) (lambda : ℂ)
    (hu : u.1 ≠ 0) (hq : q.2 = lambda*q.1) :
    spectralShellNorm k (q-(q.1/u.1) • u) =
      (‖q.1‖/k)*‖lambda-u.2/u.1‖ := by
  have hf : q.1-(q.1/u.1)*u.1 = 0 := by field_simp <;> ring
  have hs : q.2-(q.1/u.1)*u.2 = q.1*(lambda-u.2/u.1) := by rw [hq]; ring
  dsimp only [spectralShellNorm,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [hf,hs,norm_zero,mul_zero,zero_add,norm_mul]
  ring

theorem spectralOscillatoryData_mismatch_bound (h F K : ℝ) (L : ℂ) (u : ℂ × ℂ)
    (hF : 0 < F) (hK : Real.sqrt (Real.sqrt F) ≤ K)
    (hu : u.1 ≠ 0) (hL : u.2 = L*u.1) :
    spectralShellNorm K (spectralOscillatoryData h (Real.sqrt (Real.sqrt F)) -
      ((spectralOscillatoryData h (Real.sqrt (Real.sqrt F))).1/u.1) • u) ≤
      ‖((h : ℂ)*Complex.I)*(Real.sqrt F : ℂ)-L‖/Real.sqrt F := by
  let k := Real.sqrt (Real.sqrt F)
  have hS : 0 < Real.sqrt F := Real.sqrt_pos.mpr hF
  have hk : 0 < k := Real.sqrt_pos.mpr hS
  have hk2 : k^2 = Real.sqrt F := Real.sq_sqrt hS.le
  have hKC : 0 < K := hk.trans_le hK
  have hkC : (k : ℂ)^2 = (Real.sqrt F : ℂ) := by exact_mod_cast hk2
  have hq : (spectralOscillatoryData h k).2 =
      (((h : ℂ)*Complex.I)*(Real.sqrt F : ℂ))*(spectralOscillatoryData h k).1 := by
    simpa only [hkC] using spectralOscillatoryData_robin h k hk.ne'
  have hratio : u.2/u.1 = L := by rw [hL,mul_div_cancel_right₀ _ hu]
  have hnorm : ‖(spectralOscillatoryData h k).1‖ = 1/k := by
    simp only [spectralOscillatoryData,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hk,one_div]
  change spectralShellNorm K (spectralOscillatoryData h k -
    ((spectralOscillatoryData h k).1/u.1) • u) ≤ _
  rw [spectralCauchy_slope_error_norm K _ u _ hu hq,hratio,hnorm]
  have hden : Real.sqrt F ≤ k*K := by nlinarith
  calc
    _ = ‖((h : ℂ)*Complex.I)*(Real.sqrt F : ℂ)-L‖/(k*K) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (norm_nonneg _) hS hden

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBFrameValue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact first-coordinate normalization of the constructed WKB frame and
the positive outgoing flux at its reference point. -/

open Set
namespace DefocusingNLS

theorem spectralWKBFrame_value_norm (R E : ℝ) (hRE : R ≤ E) (chi : ℂ)
    (p v : ℝ → ℂ) (hp : ContinuousOn p (Icc R E)) (hv : ContinuousOn v (Icc R E))
    (hp0 : ∀ t ∈ Icc R E, p t ≠ 0)
    (hpD : ∀ t ∈ Ioo R E, HasDerivAt p (v t) t)
    (k r : ℝ) (hk : 0 < k) (hkp : k^2 = ‖p r‖) (hr : r ∈ Icc R E) :
    k*‖(spectralWKBFrame R chi p v r).1‖ = Real.exp (spectralWKBPhase R chi p r).re := by
  exact spectralWKBState_value_norm chi (p r) (v r) _ _ k hk hkp
    (spectralWKBAmplitude_normalization R E hRE _ p v hp hv hp0 hpD
      (spectralWKBInitialAmplitude_normalization (p R) (hp0 R ⟨le_rfl,hRE⟩)) r hr)

theorem spectralWKBFrame_initial (R : ℝ) (chi : ℂ) (p v : ℝ → ℂ) :
    spectralWKBFrame R chi p v R =
      spectralWKBState chi (p R) (v R) (spectralWKBInitialAmplitude (p R)) 0 := by
  simp only [spectralWKBFrame,spectralWKBAmplitude_initial,spectralWKBPhase,
    intervalIntegral.integral_same,mul_zero]

theorem spectralWKB_initial_flux_lower (h F gamma k : ℝ) (v : ℂ)
    (hh : h^2 = 1) (hF : 0 < F) (hk : 0 < k)
    (hkp : k^2 = ‖Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))‖)
    (hv : ‖v‖ ≤ ‖Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))‖^2) :
    (1/6 : ℝ) ≤ h*spectralScalarFlux (spectralWKBState ((h : ℂ)*Complex.I)
      (Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))) v
      (spectralWKBInitialAmplitude (Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ)))) 0) := by
  let p := Complex.sqrt ((F : ℂ)+Complex.I*(gamma : ℂ))
  have hp : p ≠ 0 := norm_pos_iff.mp (by rw [← hkp]; positivity)
  have hvn := spectralWKBState_value_norm ((h : ℂ)*Complex.I) p v
    (spectralWKBInitialAmplitude p) 0 k hk hkp (spectralWKBInitialAmplitude_normalization p hp)
  simp only [Complex.zero_re,Real.exp_zero] at hvn
  have hf := spectralWKBState_flux_lower h F gamma k v (spectralWKBInitialAmplitude p) 0 hh hF hkp hv
  change (k*‖(spectralWKBState ((h : ℂ)*Complex.I) p v (spectralWKBInitialAmplitude p) 0).1‖)^2/6 ≤ _ at hf
  rw [hvn,one_pow] at hf
  exact hf

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBSingleBranch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Separate the selected WKB branch from the true solution. The two errors
are the integrated residual and the mismatch of the prescribed terminal data. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_single_branch_error
    (R E B J eps : ℝ) (hRE : R ≤ E) (chi : ℂ) (hchi : ‖chi‖ = 1)
    (p v w : ℝ → ℂ) (q : ℝ → ℂ × ℂ) (k : ℝ → ℝ)
    (hp : ContinuousOn p (Icc R E)) (hv : ContinuousOn v (Icc R E))
    (hw : ContinuousOn w (Icc R E)) (hq : ContinuousOn q (Icc R E))
    (hk : ContinuousOn k (Icc R E)) (hk0 : ∀ r ∈ Icc R E, 0 < k r)
    (hkp : ∀ r ∈ Icc R E, (k r)^2 = ‖p r‖)
    (hpD : ∀ r ∈ Ioo R E, HasDerivAt p (v r) r)
    (hvD : ∀ r ∈ Ioo R E, HasDerivAt v (w r) r)
    (hsmall : ∀ r ∈ Icc R E, ‖v r‖ ≤ ‖p r‖^2)
    (hphase : ∀ r ∈ Icc R E, |(spectralWKBPhase R chi p r).re| ≤ B)
    (hJ : (∫ r in R..E, ‖homogeneousSpectralWKBResidual (p r) (v r) (w r)‖/(k r)^2) ≤ J)
    (hODE : ∀ r ∈ Ioo R E, HasDerivAt q (spectralScalarField (-chi^2*(p r)^2) (q r)) r)
    (hend : spectralShellNorm (k E) (q E -
      ((q E).1/(spectralWKBFrame R chi p v E).1) • spectralWKBFrame R chi p v E) ≤ eps) :
    let D := spectralWKBFrame R chi p v
    let C := (5/2 : ℝ)*Real.exp B
    spectralShellNorm (k R) (q R - ((q E).1/(D E).1) • D R) ≤
      (2*(C^2)^2*Real.exp (C^2*J)*J)*spectralShellNorm (k E) (q E) + C^2*eps := by
  dsimp only
  let D := spectralWKBFrame R chi p v
  let U := spectralWKBFrame R (-chi) p v
  let C := (5/2 : ℝ)*Real.exp B
  let W := (-2 : ℂ)*chi
  let z := (q E).1/(D E).1
  let P := spectralFrameTransfer D U W R E (q E)
  have hC : 0 ≤ C := by dsimp only [C] <;> positivity
  have hp0 (r : ℝ) (hr : r ∈ Icc R E) : p r ≠ 0 := by
    apply norm_pos_iff.mp
    rw [← hkp r hr]
    exact sq_pos_of_pos (hk0 r hr)
  have hN (sig : ℂ) (hsig : ‖sig‖ = 1)
      (hS : ∀ r ∈ Icc R E, (spectralWKBPhase R sig p r).re ≤ B)
      (r : ℝ) (hr : r ∈ Icc R E) :
      spectralShellNorm (k r) (spectralWKBFrame R sig p v r) ≤ C := by
    have hb := spectralWKBState_shell_bound sig (p r) (v r)
      (spectralWKBAmplitude R (spectralWKBInitialAmplitude (p R)) p v r)
      (spectralWKBPhase R sig p r) (k r) (hk0 r hr) (hkp r hr)
      (spectralWKBAmplitude_normalization R E hRE _ p v hp hv hp0 hpD
        (spectralWKBInitialAmplitude_normalization (p R) (hp0 R ⟨le_rfl,hRE⟩)) r hr)
      hsig.le (hsmall r hr)
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hS r hr)) (by norm_num))
  have hDb (r : ℝ) (hr : r ∈ Icc R E) : spectralShellNorm (k r) (D r) ≤ C :=
    hN chi hchi (fun t ht => (le_abs_self _).trans (hphase t ht)) r hr
  have hUb (r : ℝ) (hr : r ∈ Icc R E) : spectralShellNorm (k r) (U r) ≤ C := by
    apply hN (-chi) (by simpa only [norm_neg] using hchi) _ r hr
    intro t ht
    have he : (spectralWKBPhase R (-chi) p t).re = -(spectralWKBPhase R chi p t).re := by
      simp only [spectralWKBPhase,neg_mul,Complex.neg_re]
    rw [he]
    exact (neg_le_abs _).trans (hphase t ht)
  have hWnorm : ‖W‖ = 2 := by dsimp only [W]; rw [norm_mul,hchi,mul_one]; norm_num
  have hWe : W ≠ 0 := norm_ne_zero_iff.mp (by rw [hWnorm]; norm_num)
  have hdet : spectralScalarWronskian (D E) (U E) = W :=
    spectralWKBFrame_wronskian R E hRE chi p v hp hv hp0 hpD E ⟨hRE,le_rfl⟩
  have hterm : spectralShellNorm (k R) (P-z • D R) ≤ C^2*eps := by
    rw [← spectralFrameTransfer_sub_branch D U W R E (q E) z hWe hdet]
    have hb := spectralScalarInitialTerm_bound D U W (q E-z • D E)
      (k R) (k E) C 2 0 0 R E (hk0 R ⟨le_rfl,hRE⟩).le (hk0 E ⟨hRE,le_rfl⟩) hC
      (by norm_num) (by rw [hWnorm])
      (by simpa using hDb R ⟨le_rfl,hRE⟩) (by simpa using hDb E ⟨hRE,le_rfl⟩)
      (by simpa using hUb R ⟨le_rfl,hRE⟩) (by simpa using hUb E ⟨hRE,le_rfl⟩)
    have hb' : spectralShellNorm (k R) (spectralFrameTransfer D U W R E (q E-z • D E)) ≤
        C^2*spectralShellNorm (k E) (q E-z • D E) := by
      simpa only [spectralFrameTransfer,sub_self,abs_zero,Real.exp_zero,mul_one,show 2*C^2/2=C^2 by ring] using hb
    exact hb'.trans (mul_le_mul_of_nonneg_left hend (sq_nonneg C))
  have herr := spectralWKB_terminal_error R E B J hRE chi hchi p v w q k
    hp hv hw hq hk hk0 hkp hpD hvD hsmall hphase hJ hODE
  have heq : q R-z • D R = (q R-P)+(P-z • D R) := by abel
  rw [heq]
  exact (spectralShellNorm_add_le (k R) (hk0 R ⟨le_rfl,hRE⟩).le _ _).trans (add_le_add herr hterm)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleOutgoingBranch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compare the actual radial scalar solution with its selected WKB branch.
The terminal mismatch is derived from the prescribed outgoing data. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouville_outgoing_branch_error
    (h b eta omega gamma R E Bnd J : ℝ) (hh : h^2 = 1)
    (hR : 0 < R) (hRE : R ≤ E) (hE : 0 < E)
    (hF : ∀ t ∈ Icc R E, 0 < 1*homogeneousSpectralLocalizationFrequency h b eta omega t)
    (hsmall : ∀ t ∈ Icc R E, |spectralLiouvilleSlope eta t| ≤
      2*‖spectralLiouvilleMomentum 1 h b eta omega gamma t‖^3)
    (hphase : ∀ t ∈ Icc R E,
      |(spectralWKBPhase R ((h : ℂ)*Complex.I) (spectralLiouvilleMomentum 1 h b eta omega gamma) t).re| ≤ Bnd)
    (hJ : (∫ t in R..E, ‖spectralLiouvilleResidual 1 h b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum 1 h b eta omega gamma t‖) ≤ J)
    (hFar : E^2/32 ≤ homogeneousSpectralLocalizationFrequency h b eta omega E)
    (hgFar : |spectralLiouvilleSlope eta E| ≤
      4*homogeneousSpectralLocalizationFrequency h b eta omega E/E)
    (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc R E))
    (hqE : q E = spectralOscillatoryData h
      (Real.sqrt (Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega E))))
    (hODE : ∀ t ∈ Ioo R E, HasDerivAt q
      (spectralScalarField ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+
        Complex.I*(gamma : ℂ)) (q t)) t) :
    let p := spectralLiouvilleMomentum 1 h b eta omega gamma
    let v := fun t => (spectralLiouvilleSlope eta t : ℂ)/(2*p t)
    let D := spectralWKBFrame R ((h : ℂ)*Complex.I) p v
    let C := (5/2 : ℝ)*Real.exp Bnd
    spectralShellNorm (Real.sqrt ‖p R‖) (q R - ((q E).1/(D E).1) • D R) ≤
      (2*(C^2)^2*Real.exp (C^2*J)*J)*spectralShellNorm (Real.sqrt ‖p E‖) (q E) +
        C^2*((32*|gamma|+8)/E^2) := by
  dsimp only
  have hs : (1 : ℝ)^2 = 1 := by norm_num
  let chi := (h : ℂ)*Complex.I
  have hchi : ‖chi‖ = 1 := by
    have habs : |h| = 1 := by nlinarith [sq_abs h,abs_nonneg h]
    simp only [chi,norm_mul,Complex.norm_real,Real.norm_eq_abs,habs,Complex.norm_I,mul_one]
  have hchi2 : chi^2*(1 : ℂ) = -1 := by
    have hhC : (h : ℂ)^2 = 1 := by exact_mod_cast hh
    simp only [chi,mul_pow,hhC,Complex.I_sq,one_mul,mul_one]
  let p := spectralLiouvilleMomentum 1 h b eta omega gamma
  let D := fun t => (1 : ℂ)*(spectralLiouvilleSlope eta t : ℂ)
  let B := fun t => (1 : ℂ)*(spectralLiouvilleSecond eta t : ℂ)
  let v := fun t => D t/(2*p t)
  let w := fun t => B t/(2*p t)-(D t)^2/(4*(p t)^3)
  let k := fun t => Real.sqrt ‖p t‖
  have ht0 (t : ℝ) (ht : t ∈ Icc R E) : 0<t := hR.trans_le ht.1
  have hpD (t : ℝ) (ht : t ∈ Icc R E) : HasDerivAt p (v t) t :=
    spectralLiouvilleMomentum_hasDerivAt 1 h b eta omega gamma t (ht0 t ht) (hF t ht)
  have hvD (t : ℝ) (ht : t ∈ Icc R E) : HasDerivAt v (w t) t :=
    spectralLiouvilleMomentumSlope_hasDerivAt 1 h b eta omega gamma t (ht0 t ht) (hF t ht)
  have hp : ContinuousOn p (Icc R E) := fun t ht => (hpD t ht).continuousAt.continuousWithinAt
  have hv : ContinuousOn v (Icc R E) := fun t ht => (hvD t ht).continuousAt.continuousWithinAt
  have hpn (t : ℝ) (ht : t ∈ Icc R E) : p t≠0 := by
    have hf : homogeneousSpectralLocalizationFrequency h b eta omega t≠0 := by
      intro he
      have hh := hF t ht
      rw [he,mul_zero] at hh
      exact lt_irrefl _ hh
    have hk := spectralWKBSqrt_frequency_lower 1
      (homogeneousSpectralLocalizationFrequency h b eta omega t) gamma hs
    exact norm_pos_iff.mp ((Real.sqrt_pos.2 (abs_pos.2 hf)).trans_le hk)
  have hg : ContinuousOn (spectralLiouvilleSlope eta) (Icc R E) := fun t ht =>
    (spectralLiouvilleSlope_hasDerivAt eta t (ht0 t ht)).continuousAt.continuousWithinAt
  have hb : ContinuousOn (spectralLiouvilleSecond eta) (Icc R E) := by
    apply continuousOn_const.sub
    apply continuousOn_const.div (continuousOn_id.pow 4)
    exact fun t ht => pow_ne_zero _ (ht0 t ht).ne'
  have hD : ContinuousOn D (Icc R E) := continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hg)
  have hB : ContinuousOn B (Icc R E) := continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hb)
  have hw : ContinuousOn w (Icc R E) :=
    (hB.div (continuousOn_const.mul hp) (fun t ht => mul_ne_zero (by norm_num) (hpn t ht))).sub
      ((hD.pow 2).div (continuousOn_const.mul (hp.pow 3))
        (fun t ht => mul_ne_zero (by norm_num) (pow_ne_zero _ (hpn t ht))))
  have hk : ContinuousOn k (Icc R E) := Real.continuous_sqrt.comp_continuousOn hp.norm
  have hk0 (t : ℝ) (ht : t ∈ Icc R E) : 0<k t := Real.sqrt_pos.2 (norm_pos_iff.mpr (hpn t ht))
  have hk2 (t : ℝ) : (k t)^2=‖p t‖ := Real.sq_sqrt (norm_nonneg _)
  have hsv (t : ℝ) (ht : t ∈ Icc R E) : ‖v t‖≤‖p t‖^2 := by
    have hpos : 0<‖p t‖ := norm_pos_iff.mpr (hpn t ht)
    dsimp only [v,D]
    simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      one_mul,Complex.norm_ofNat]
    apply (div_le_iff₀ (by positivity : 0<2*‖p t‖)).mpr
    nlinarith [hsmall t ht]
  have hqD (t : ℝ) (ht : t ∈ Ioo R E) :
      HasDerivAt q (spectralScalarField (-chi^2*(p t)^2) (q t)) t := by
    have hsq : (p t)^2=(1 : ℂ)*
        ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+Complex.I*(gamma : ℂ)) :=
      spectralComplexSqrt_sq _
    have he : -chi^2*(p t)^2=
        (homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+Complex.I*(gamma : ℂ) := by
      rw [hsq]
      calc
        _ = -(chi^2*(1 : ℂ))*
            ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+Complex.I*(gamma : ℂ)) := by ring
        _ = _ := by rw [hchi2]; ring
    rw [he]
    exact hODE t ht
  let Q := spectralWKBFrame R chi p v
  have hKE : 0 < k E := hk0 E ⟨hRE,le_rfl⟩
  have hQE := spectralWKBFrame_value_norm R E hRE chi p v hp hv hpn
    (fun t ht => hpD t ⟨ht.1.le,ht.2.le⟩) (k E) E hKE (hk2 E) ⟨hRE,le_rfl⟩
  have hQnonzero : (Q E).1 ≠ 0 := by
    intro hz
    change k E*‖(Q E).1‖ = _ at hQE
    rw [hz,norm_zero,mul_zero] at hQE
    exact (Real.exp_ne_zero _ hQE.symm)
  have hFE : 0 < homogeneousSpectralLocalizationFrequency h b eta omega E := by
    simpa only [one_mul] using hF E ⟨hRE,le_rfl⟩
  have hKlower : Real.sqrt (Real.sqrt
      (homogeneousSpectralLocalizationFrequency h b eta omega E)) ≤ k E := by
    have hh := Real.sqrt_le_sqrt (spectralWKBSqrt_frequency_lower 1
      (homogeneousSpectralLocalizationFrequency h b eta omega E) gamma (by norm_num))
    simpa only [k,p,spectralLiouvilleMomentum,abs_of_pos hFE] using hh
  have hQrel : (Q E).2 = (homogeneousSpectralWKBLog chi (p E) (v E))*(Q E).1 := rfl
  have hmis := spectralOscillatoryData_mismatch_bound h
    (homogeneousSpectralLocalizationFrequency h b eta omega E) (k E)
    (homogeneousSpectralWKBLog chi (p E) (v E)) (Q E) hFE hKlower hQnonzero hQrel
  have hrem := spectralWKB_remote_mismatch h
    (homogeneousSpectralLocalizationFrequency h b eta omega E) gamma
    (spectralLiouvilleSlope eta E) E hh hE hFar hgFar
  have hend : spectralShellNorm (k E) (q E - ((q E).1/(Q E).1) • Q E) ≤
      (32*|gamma|+8)/E^2 := by
    rw [hqE]
    apply hmis.trans
    simpa only [chi,p,v,D,spectralLiouvilleMomentum,spectralWKBSquaredMomentum,
      Complex.ofReal_one,one_mul] using hrem
  have hJ' : (∫ t in R..E, ‖homogeneousSpectralWKBResidual (p t) (v t) (w t)‖/(k t)^2) ≤ J := by
    simpa only [hk2,p,v,w,D,B,spectralLiouvilleResidual,Complex.ofReal_one,one_mul] using hJ
  have he := spectralWKB_single_branch_error R E Bnd J ((32*|gamma|+8)/E^2) hRE chi hchi
    p v w q k hp hv hw hq hk hk0 (fun t _ => hk2 t)
    (fun t ht => hpD t ⟨ht.1.le,ht.2.le⟩) (fun t ht => hvD t ⟨ht.1.le,ht.2.le⟩)
    hsv hphase hJ' hqD hend
  simpa only [k,p,v,D,chi,Complex.ofReal_one,one_mul] using he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralOscillatoryWeight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The complex momentum weight and the real outgoing normalization are
uniformly comparable at a positive-frequency remote endpoint. -/

namespace DefocusingNLS

theorem spectralComplexSqrt_weight_comparable (x gamma : ℝ) (hx : 0<x) (hg : |gamma|≤x) :
    Real.sqrt (Real.sqrt x)≤Real.sqrt ‖Complex.sqrt ((x : ℂ)+Complex.I*(gamma : ℂ))‖ ∧
    Real.sqrt ‖Complex.sqrt ((x : ℂ)+Complex.I*(gamma : ℂ))‖≤2*Real.sqrt (Real.sqrt x) := by
  let p := Complex.sqrt ((x : ℂ)+Complex.I*(gamma : ℂ))
  have hlo : Real.sqrt x≤‖p‖ := by
    simpa only [spectralWKBSquaredMomentum,Complex.ofReal_one,one_mul,abs_of_pos hx] using
      spectralWKBSqrt_frequency_lower 1 x gamma (by norm_num)
  have hZ : ‖(x : ℂ)+Complex.I*(gamma : ℂ)‖≤2*x := by
    have hh := norm_add_le (x : ℂ) (Complex.I*(gamma : ℂ))
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,norm_mul,Complex.norm_I,one_mul] at hh
    linarith
  have hp2 : ‖p‖^2≤2*x := (spectralComplexSqrt_norm_sq _).trans_le hZ
  have hxs : (Real.sqrt x)^2=x := Real.sq_sqrt hx.le
  have hpup : ‖p‖≤2*Real.sqrt x := by nlinarith [norm_nonneg p,Real.sqrt_nonneg x]
  refine ⟨Real.sqrt_le_sqrt hlo,?_⟩
  have hK := Real.sq_sqrt (norm_nonneg p)
  have hk := Real.sq_sqrt (Real.sqrt_nonneg x)
  nlinarith [Real.sqrt_nonneg ‖p‖,Real.sqrt_nonneg (Real.sqrt x)]

theorem spectralOscillatoryData_complex_norm (h x gamma : ℝ) (hh : h^2=1)
    (hx : 0<x) (hg : |gamma|≤x) :
    spectralShellNorm (Real.sqrt ‖Complex.sqrt ((x : ℂ)+Complex.I*(gamma : ℂ))‖)
      (spectralOscillatoryData h (Real.sqrt (Real.sqrt x)))≤3 := by
  obtain ⟨hl,hu⟩ := spectralComplexSqrt_weight_comparable x gamma hx hg
  exact spectralOscillatoryData_norm_le_three h _ _ hh
    (Real.sqrt_pos.2 (Real.sqrt_pos.2 hx)) hl hu

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBBranchAmplitude
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The coefficient selected by the terminal first coordinate stays away
from zero under a bounded oscillatory action. -/

open Set
namespace DefocusingNLS

theorem spectralWKB_branch_amplitude
    (R E B kR kE : ℝ) (hRE : R ≤ E) (chi : ℂ) (hchi : ‖chi‖ = 1)
    (p v : ℝ → ℂ) (hp : ContinuousOn p (Icc R E)) (hv : ContinuousOn v (Icc R E))
    (hp0 : ∀ t ∈ Icc R E, p t ≠ 0)
    (hpD : ∀ t ∈ Ioo R E, HasDerivAt p (v t) t)
    (hkR : 0 < kR) (hkE : 0 < kE) (hkRp : kR^2 = ‖p R‖) (hkEp : kE^2 = ‖p E‖)
    (hsmall : ‖v R‖ ≤ ‖p R‖^2)
    (hphase : |(spectralWKBPhase R chi p E).re| ≤ B)
    (x : ℂ) (hxlo : 1 ≤ kE*‖x‖) (hxhi : kE*‖x‖ ≤ 2) :
    let z := x/(spectralWKBFrame R chi p v E).1
    Real.exp (-B) ≤ ‖z‖ ∧ ‖z‖ ≤ 2*Real.exp B ∧
      spectralShellNorm kR (z • spectralWKBFrame R chi p v R) ≤ 5*Real.exp B := by
  dsimp only
  have hvE := spectralWKBFrame_value_norm R E hRE chi p v hp hv hp0 hpD kE E hkE hkEp ⟨hRE,le_rfl⟩
  obtain ⟨hzlo,hzhi⟩ := spectralFrame_amplitude_bounds kE (spectralWKBPhase R chi p E).re B x
    (spectralWKBFrame R chi p v E).1 hkE hvE hphase hxlo hxhi
  refine ⟨hzlo,hzhi,?_⟩
  have hDr : spectralShellNorm kR (spectralWKBFrame R chi p v R) ≤ 5/2 := by
    rw [spectralWKBFrame_initial]
    simpa only [Complex.zero_re,Real.exp_zero,mul_one] using
      spectralWKBState_shell_bound chi (p R) (v R) (spectralWKBInitialAmplitude (p R)) 0
        kR hkR hkRp (spectralWKBInitialAmplitude_normalization (p R) (hp0 R ⟨le_rfl,hRE⟩))
        hchi.le hsmall
  rw [spectralShellNorm_smul]
  calc
    _ ≤ (2*Real.exp B)*(5/2) := mul_le_mul hzhi hDr
      (spectralShellNorm_nonneg kR hkR.le _) (by positivity)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleBranchMargin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual outgoing normalization gives a uniformly positive flux for
the selected comparison branch, before estimating its error. -/

open Set
namespace DefocusingNLS

theorem spectralLiouville_outgoing_branch_margin
    (h b eta omega gamma R E Bnd : ℝ) (hh : h^2 = 1) (hR : 0 < R) (hRE : R ≤ E)
    (hF : ∀ t ∈ Icc R E, 0 < homogeneousSpectralLocalizationFrequency h b eta omega t)
    (hsmall : |spectralLiouvilleSlope eta R| ≤
      2*‖spectralLiouvilleMomentum 1 h b eta omega gamma R‖^3)
    (hphase : |(spectralWKBPhase R ((h : ℂ)*Complex.I)
      (spectralLiouvilleMomentum 1 h b eta omega gamma) E).re| ≤ Bnd)
    (hgamma : |gamma| ≤ homogeneousSpectralLocalizationFrequency h b eta omega E) :
    let p := spectralLiouvilleMomentum 1 h b eta omega gamma
    let v := fun t => (spectralLiouvilleSlope eta t : ℂ)/(2*p t)
    let D := spectralWKBFrame R ((h : ℂ)*Complex.I) p v
    let x := spectralOscillatoryData h
      (Real.sqrt (Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega E)))
    let z := x.1/(D E).1
    (Real.exp (-Bnd))^2/6 ≤ h*spectralScalarFlux (z • D R) ∧
      spectralShellNorm (Real.sqrt ‖p R‖) (z • D R) ≤ 5*Real.exp Bnd := by
  dsimp only
  let p := spectralLiouvilleMomentum 1 h b eta omega gamma
  let v := fun t => (spectralLiouvilleSlope eta t : ℂ)/(2*p t)
  let k := fun t => Real.sqrt ‖p t‖
  let chi := (h : ℂ)*Complex.I
  let D := spectralWKBFrame R chi p v
  let x := spectralOscillatoryData h
    (Real.sqrt (Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega E)))
  let z := x.1/(D E).1
  have hRI : R ∈ Icc R E := ⟨le_rfl,hRE⟩
  have hEI : E ∈ Icc R E := ⟨hRE,le_rfl⟩
  have hk (t : ℝ) (ht : t ∈ Icc R E) : 0 < k t := by
    apply Real.sqrt_pos.mpr
    apply lt_of_lt_of_le (Real.sqrt_pos.mpr (hF t ht))
    simpa only [p,spectralLiouvilleMomentum,abs_of_pos (hF t ht)] using
      spectralWKBSqrt_frequency_lower 1 (homogeneousSpectralLocalizationFrequency h b eta omega t)
        gamma (by norm_num)
  have hpn (t : ℝ) (ht : t ∈ Icc R E) : p t ≠ 0 :=
    norm_pos_iff.mp ((Real.sqrt_pos.mp (hk t ht)))
  have hpD (t : ℝ) (ht : t ∈ Icc R E) : HasDerivAt p (v t) t := by
    simpa only [Complex.ofReal_one,one_mul] using
      spectralLiouvilleMomentum_hasDerivAt 1 h b eta omega gamma t (hR.trans_le ht.1)
        (by simpa only [one_mul] using hF t ht)
  have hp : ContinuousOn p (Icc R E) := fun t ht => (hpD t ht).continuousAt.continuousWithinAt
  have hv : ContinuousOn v (Icc R E) := by
    apply (Complex.continuous_ofReal.comp_continuousOn (show ContinuousOn (spectralLiouvilleSlope eta) (Icc R E) from
      fun t ht => (spectralLiouvilleSlope_hasDerivAt eta t (hR.trans_le ht.1)).continuousAt.continuousWithinAt)).div
      (continuousOn_const.mul hp)
    exact fun t ht => mul_ne_zero (by norm_num) (hpn t ht)
  have hkp (t : ℝ) : (k t)^2 = ‖p t‖ := Real.sq_sqrt (norm_nonneg _)
  have hchi : ‖chi‖ = 1 := by
    have hhabs : |h| = 1 := by nlinarith [sq_abs h,abs_nonneg h]
    simp only [chi,norm_mul,Complex.norm_real,Real.norm_eq_abs,hhabs,Complex.norm_I,mul_one]
  have hvs : ‖v R‖ ≤ ‖p R‖^2 := by
    have hnp : 0 < ‖p R‖ := norm_pos_iff.mpr (hpn R hRI)
    dsimp only [v]
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    norm_num only [Complex.norm_ofNat]
    apply (div_le_iff₀ (by positivity : 0 < 2*‖p R‖)).mpr
    nlinarith
  have hEpos := hF E hEI
  have hkr : 0 < Real.sqrt (Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega E)) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hEpos)
  have hweights := spectralComplexSqrt_weight_comparable
    (homogeneousSpectralLocalizationFrequency h b eta omega E) gamma hEpos hgamma
  have hxnorm : ‖x.1‖ = (Real.sqrt (Real.sqrt
      (homogeneousSpectralLocalizationFrequency h b eta omega E)))⁻¹ := by
    simp only [x,spectralOscillatoryData,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hkr]
  have hxl : 1 ≤ k E*‖x.1‖ := by
    rw [hxnorm,← div_eq_mul_inv]
    apply (le_div_iff₀ hkr).mpr
    simpa only [p,spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_one,one_mul,k,one_mul] using hweights.1
  have hxu : k E*‖x.1‖ ≤ 2 := by
    rw [hxnorm,← div_eq_mul_inv]
    apply (div_le_iff₀ hkr).mpr
    simpa only [p,spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_one,one_mul,k] using hweights.2
  obtain ⟨hzlo,_,hzb⟩ := spectralWKB_branch_amplitude R E Bnd (k R) (k E) hRE chi hchi p v hp hv hpn
    (fun t ht => hpD t ⟨ht.1.le,ht.2.le⟩) (hk R hRI) (hk E hEI) (hkp R) (hkp E)
    hvs hphase x.1 hxl hxu
  have hbase : (1/6 : ℝ) ≤ h*spectralScalarFlux (D R) := by
    dsimp only [D]
    rw [spectralWKBFrame_initial]
    simpa only [p,spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_one,one_mul,chi] using
      spectralWKB_initial_flux_lower h (homogeneousSpectralLocalizationFrequency h b eta omega R) gamma
        (k R) (v R) hh (hF R hRI) (hk R hRI)
        (by simpa only [p,spectralLiouvilleMomentum,spectralWKBSquaredMomentum,
          Complex.ofReal_one,one_mul] using hkp R)
        (by simpa only [p,spectralLiouvilleMomentum,spectralWKBSquaredMomentum,
          Complex.ofReal_one,one_mul] using hvs)
  refine ⟨?_,hzb⟩
  rw [spectralScalarFlux_smul]
  have hzsq : (Real.exp (-Bnd))^2 ≤ ‖z‖^2 := by nlinarith [Real.exp_pos (-Bnd),norm_nonneg z]
  have hm := mul_le_mul_of_nonneg_left hbase (sq_nonneg ‖z‖)
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBPhaseIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A phase integral controlled by the momentum derivative and endpoint size. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_phase_integral (a b c B sign : ℝ) (hab : a≤b)
    (hc : 0 < c) (hs : sign^2=1) (p g : ℝ → ℝ)
    (hp : ContinuousOn p (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hp0 : ∀ t ∈ Icc a b, 0<p t) (hcg : ∀ t ∈ Icc a b, c≤g t)
    (haB : p a≤B) (hbB : p b≤B)
    (hD : ∀ t ∈ Ioo a b, HasDerivAt p (sign*g t/(2*p t)) t) :
    (∫ t in a..b, 1/p t)≤4*B/c := by
  have hi : IntervalIntegrable (fun t => g t/p t) volume a b :=
    (hg.div hp (fun t ht => (hp0 t ht).ne')).intervalIntegrable_of_Icc hab
  have hA : ContinuousOn (fun t => (2*sign)*p t) (Icc a b) := continuousOn_const.mul hp
  have hAD (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun t => (2*sign)*p t) (g t/p t) t := by
    apply ((hD t ht).const_mul (2*sign)).congr_deriv
    calc
      _ = sign^2*(g t/p t) := by ring
      _ = _ := by rw [hs,one_mul]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hA hAD hi
  have hio : IntervalIntegrable (fun t => 1/p t) volume a b :=
    (continuousOn_const.div hp (fun t ht => (hp0 t ht).ne')).intervalIntegrable_of_Icc hab
  have hle : (∫ t in a..b, 1/p t)≤(1/c)*(∫ t in a..b, g t/p t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab hio (hi.const_mul _)
    intro t ht
    have hpt := hp0 t ht
    have hh : 1/p t≤g t/(c*p t) := by
      apply (div_le_div_iff₀ hpt (mul_pos hc hpt)).mpr
      simpa only [one_mul,mul_comm c (p t)] using mul_le_mul_of_nonneg_right (hcg t ht) hpt.le
    convert hh using 1
    all_goals try with_reducible_and_instances rfl
    ring
  have hpa : 0≤p a := (hp0 a ⟨le_rfl,hab⟩).le
  have hpb : 0≤p b := (hp0 b ⟨hab,le_rfl⟩).le
  have hend : (2*sign)*p b-(2*sign)*p a≤4*B := by
    rcases sq_eq_one_iff.mp hs with hs' | hs'
    · rw [hs']; nlinarith
    · rw [hs']; nlinarith
  rw [he] at hle
  calc
    _ ≤ (1/c)*((2*sign)*p b-(2*sign)*p a) := hle
    _ ≤ (1/c)*(4*B) := mul_le_mul_of_nonneg_left hend (by positivity)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvillePhaseApprox
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The complex action differs from the real action by a uniformly integrable
error, with its imaginary constant displayed explicitly. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouville_phase_pointwise (sign h b eta omega gamma r : ℝ)
    (hs : sign^2=1)
    (hF : 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega r) :
    ‖spectralLiouvilleMomentum sign h b eta omega gamma r-
      (Real.sqrt (sign*homogeneousSpectralLocalizationFrequency h b eta omega r) : ℂ)‖≤
      |gamma|/Real.sqrt (sign*homogeneousSpectralLocalizationFrequency h b eta omega r) := by
  have hsign : |sign|=1 := by nlinarith [sq_abs sign,abs_nonneg sign]
  have he : spectralWKBSquaredMomentum sign
      (homogeneousSpectralLocalizationFrequency h b eta omega r) gamma=
      ((sign*homogeneousSpectralLocalizationFrequency h b eta omega r : ℝ) : ℂ)+
        Complex.I*((sign*gamma : ℝ) : ℂ) := by
    dsimp only [spectralWKBSquaredMomentum]
    push_cast
    ring
  dsimp only [spectralLiouvilleMomentum]
  rw [he]
  simpa only [abs_mul,hsign,one_mul] using spectralComplexSqrt_approx
    (sign*homogeneousSpectralLocalizationFrequency h b eta omega r) (sign*gamma) hF

theorem spectralLiouville_phase_integral_error
    (sign h b eta omega gamma R E : ℝ) (hs : sign^2=1) (hR : 0<R) (hRE : R≤E)
    (hF : ∀ t ∈ Icc R E, 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega t) :
    ‖∫ t in R..E, spectralLiouvilleMomentum sign h b eta omega gamma t-
      (Real.sqrt (sign*homogeneousSpectralLocalizationFrequency h b eta omega t) : ℂ)‖≤
      |gamma| *(∫ t in R..E, 1/Real.sqrt
        (sign*homogeneousSpectralLocalizationFrequency h b eta omega t)) := by
  let p := spectralLiouvilleMomentum sign h b eta omega gamma
  let q := fun t => Real.sqrt (sign*homogeneousSpectralLocalizationFrequency h b eta omega t)
  have hp : ContinuousOn p (Icc R E) := fun t ht =>
    (spectralLiouvilleMomentum_hasDerivAt sign h b eta omega gamma t
      (hR.trans_le ht.1) (hF t ht)).continuousAt.continuousWithinAt
  have hFc : ContinuousOn (homogeneousSpectralLocalizationFrequency h b eta omega) (Icc R E) :=
    fun t ht => (homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t
      (hR.trans_le ht.1)).continuousAt.continuousWithinAt
  have hq : ContinuousOn q (Icc R E) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hFc)
  have hi : ContinuousOn (fun t => p t-(q t : ℂ)) (Icc R E) :=
    hp.sub (Complex.continuous_ofReal.comp_continuousOn hq)
  have hqn (t : ℝ) (ht : t ∈ Icc R E) : q t≠0 := (Real.sqrt_pos.2 (hF t ht)).ne'
  have hqc : ContinuousOn (fun t => |gamma| *(1/q t)) (Icc R E) :=
    continuousOn_const.mul (continuousOn_const.div hq hqn)
  calc
    _ ≤ ∫ t in R..E, ‖p t-(q t : ℂ)‖ := intervalIntegral.norm_integral_le_integral_norm hRE
    _ ≤ ∫ t in R..E, |gamma| *(1/q t) := intervalIntegral.integral_mono_on hRE
      (hi.norm.intervalIntegrable_of_Icc hRE) (hqc.intervalIntegrable_of_Icc hRE)
      (fun t ht => by
        have hb := spectralLiouville_phase_pointwise sign h b eta omega gamma t hs (hF t ht)
        simpa only [div_eq_mul_inv,one_mul] using hb)
    _ = _ := intervalIntegral.integral_const_mul _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvillePhaseError
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Real action comparison for the exact Liouville momentum. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouville_phase_error (sign h b eta omega gamma R E : ℝ)
    (hs : sign^2=1) (hR : 0<R) (hRE : R≤E) (chi : ℂ) (hchi : ‖chi‖=1)
    (hF : ∀ t ∈ Icc R E, 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega t) :
    |(spectralWKBPhase R chi (spectralLiouvilleMomentum sign h b eta omega gamma) E).re-
      chi.re*(∫ t in R..E, Real.sqrt
        (sign*homogeneousSpectralLocalizationFrequency h b eta omega t))|≤
      |gamma| * (∫ t in R..E, 1/Real.sqrt
        (sign*homogeneousSpectralLocalizationFrequency h b eta omega t)) := by
  let p := spectralLiouvilleMomentum sign h b eta omega gamma
  let q := fun t => Real.sqrt (sign*homogeneousSpectralLocalizationFrequency h b eta omega t)
  have hp : ContinuousOn p (Icc R E) := fun t ht =>
    (spectralLiouvilleMomentum_hasDerivAt sign h b eta omega gamma t
      (hR.trans_le ht.1) (hF t ht)).continuousAt.continuousWithinAt
  have hFc : ContinuousOn (homogeneousSpectralLocalizationFrequency h b eta omega) (Icc R E) :=
    fun t ht => (homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t
      (hR.trans_le ht.1)).continuousAt.continuousWithinAt
  have hq : ContinuousOn q (Icc R E) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hFc)
  have hpI : IntervalIntegrable p volume R E := hp.intervalIntegrable_of_Icc hRE
  have hqI : IntervalIntegrable (fun t => (q t : ℂ)) volume R E :=
    (Complex.continuous_ofReal.comp_continuousOn hq).intervalIntegrable_of_Icc hRE
  have heq : chi*(∫ t in R..E, p t)-chi*((∫ t in R..E, q t : ℝ) : ℂ)=
      chi*(∫ t in R..E, p t-(q t : ℂ)) := by
    rw [intervalIntegral.integral_sub hpI hqI,intervalIntegral.integral_ofReal]
    ring
  have ha := Complex.abs_re_le_norm
    (chi*(∫ t in R..E, p t)-chi*((∫ t in R..E, q t : ℝ) : ℂ))
  have hre : (chi*(∫ t in R..E, p t)-chi*((∫ t in R..E, q t : ℝ) : ℂ)).re=
      (spectralWKBPhase R chi p E).re-chi.re*(∫ t in R..E, q t) := by
    simp only [spectralWKBPhase,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
  rw [hre] at ha
  calc
    _ ≤ ‖chi*(∫ t in R..E, p t)-chi*((∫ t in R..E, q t : ℝ) : ℂ)‖ := ha
    _ = ‖∫ t in R..E, p t-(q t : ℂ)‖ := by rw [heq,norm_mul,hchi,one_mul]
    _ ≤ _ := spectralLiouville_phase_integral_error sign h b eta omega gamma R E hs hR hRE hF

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleEndpoint
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Quantitative endpoint transfer for the scalar equation in terms of its
real phase and residual integrals. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouville_endpoint_bound (sign h b eta omega gamma R E A B : ℝ)
    (hs : sign^2=1) (hR : 0<R) (hRE : R≤E) (chi : ℂ) (hchi : ‖chi‖=1)
    (hchi2 : chi^2*(sign : ℂ)=-1)
    (hF : ∀ t ∈ Icc R E, 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega t)
    (hsmall : ∀ t ∈ Icc R E, |spectralLiouvilleSlope eta t|≤
      2*‖spectralLiouvilleMomentum sign h b eta omega gamma t‖^3)
    (hphase : ∀ t ∈ Ioo R E, 0≤(chi*spectralLiouvilleMomentum sign h b eta omega gamma t).re)
    (hA : (∫ t in R..E, 1/Real.sqrt
      (sign*homogeneousSpectralLocalizationFrequency h b eta omega t))≤A)
    (hB : (∫ t in R..E, ‖spectralLiouvilleResidual sign h b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum sign h b eta omega gamma t‖)≤B)
    (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc R E))
    (hODE : ∀ t ∈ Ioo R E, HasDerivAt q
      (spectralScalarField ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+
        Complex.I*(gamma : ℂ)) (q t)) t) :
    spectralShellNorm (Real.sqrt ‖spectralLiouvilleMomentum sign h b eta omega gamma E‖) (q E)≤
      (25/4 : ℝ)*spectralShellNorm
        (Real.sqrt ‖spectralLiouvilleMomentum sign h b eta omega gamma R‖) (q R)*
      Real.exp (chi.re*(∫ t in R..E, Real.sqrt
        (sign*homogeneousSpectralLocalizationFrequency h b eta omega t))+
        |gamma| *A+(25/4)*B) := by
  let p := spectralLiouvilleMomentum sign h b eta omega gamma
  let N := (25/4 : ℝ)*spectralShellNorm (Real.sqrt ‖p R‖) (q R)
  have hN : 0≤N := mul_nonneg (by norm_num)
    (spectralShellNorm_nonneg _ (Real.sqrt_nonneg _) _)
  have ht := spectralLiouville_transfer sign h b eta omega gamma R E hs hR hRE chi hchi
    hchi2 hF hsmall hphase q hq hODE E ⟨hRE,le_rfl⟩
  have hbase : (spectralWKBPhase R chi p R).re=0 := by
    simp only [spectralWKBPhase,intervalIntegral.integral_same,mul_zero,Complex.zero_re]
  have hgap := spectralLiouville_phase_error sign h b eta omega gamma R E hs hR hRE chi hchi hF
  have hphaseB : (spectralWKBPhase R chi p E).re≤
      chi.re*(∫ t in R..E, Real.sqrt
        (sign*homogeneousSpectralLocalizationFrequency h b eta omega t))+|gamma| *A := by
    have hle := le_abs_self ((spectralWKBPhase R chi p E).re-
      chi.re*(∫ t in R..E, Real.sqrt
        (sign*homogeneousSpectralLocalizationFrequency h b eta omega t)))
    have hm := mul_le_mul_of_nonneg_left hA (abs_nonneg gamma)
    linarith
  have he : (∫ t in R..E, (25/4 : ℝ)*‖spectralLiouvilleResidual sign h b eta omega gamma t‖/‖p t‖)=
      (25/4 : ℝ)*(∫ t in R..E, ‖spectralLiouvilleResidual sign h b eta omega gamma t‖/‖p t‖) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    ring
  have hres : (∫ t in R..E, (25/4 : ℝ)*‖spectralLiouvilleResidual sign h b eta omega gamma t‖/‖p t‖)≤
      (25/4 : ℝ)*B := by
    rw [he]
    exact mul_le_mul_of_nonneg_left hB (by norm_num)
  have hexp : (spectralWKBPhase R chi p E).re-(spectralWKBPhase R chi p R).re+
      (∫ t in R..E, (25/4 : ℝ)*‖spectralLiouvilleResidual sign h b eta omega gamma t‖/‖p t‖)≤
      chi.re*(∫ t in R..E, Real.sqrt
        (sign*homogeneousSpectralLocalizationFrequency h b eta omega t))+|gamma| *A+(25/4)*B := by
    rw [hbase,sub_zero]
    exact add_le_add hphaseB hres
  exact ht.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hN)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleNormPositive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Positivity of the actual Liouville Cauchy-state weight away from a turn. -/

namespace DefocusingNLS

theorem spectralLiouville_norm_weight_pos (sign h b eta omega gamma r : ℝ)
    (hs : sign^2=1) (hF : homogeneousSpectralLocalizationFrequency h b eta omega r≠0) :
    0<Real.sqrt ‖spectralLiouvilleMomentum sign h b eta omega gamma r‖ := by
  apply Real.sqrt_pos.2
  exact (Real.sqrt_pos.2 (abs_pos.2 hF)).trans_le
    (spectralWKBSqrt_frequency_lower sign
      (homogeneousSpectralLocalizationFrequency h b eta omega r) gamma hs)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleOrientation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Choose the WKB orientation from the sign of the real coefficient and the
imaginary constant. Its real action is monotone throughout that interval. -/

open Set
namespace DefocusingNLS

theorem spectralLiouville_orientation (sign h b eta omega gamma R E : ℝ)
    (hs : sign^2=1)
    (hF : ∀ t ∈ Ioo R E, 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega t) :
    ∃ chi : ℂ, ‖chi‖=1 ∧ chi^2*(sign : ℂ)=-1 ∧
      ∀ t ∈ Ioo R E, 0≤(chi*spectralLiouvilleMomentum sign h b eta omega gamma t).re := by
  have hs' : sign=1 ∨ sign=-1 := sq_eq_one_iff.mp hs
  rcases hs' with rfl | rfl
  · by_cases hgamma : gamma≤0
    · refine ⟨Complex.I,Complex.norm_I,by norm_num,?_⟩
      intro t ht
      have hf : 0<homogeneousSpectralLocalizationFrequency h b eta omega t := by
        simpa only [one_mul] using hF t ht
      have hh := (spectralComplexSqrt_im_sign _ gamma hf).2 hgamma
      simpa only [spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_one,
        one_mul,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub] using neg_nonneg.2 hh
    · refine ⟨-Complex.I,by simp only [norm_neg,Complex.norm_I],by norm_num,?_⟩
      intro t ht
      have hf : 0<homogeneousSpectralLocalizationFrequency h b eta omega t := by
        simpa only [one_mul] using hF t ht
      have hh := (spectralComplexSqrt_im_sign _ gamma hf).1 (le_of_not_ge hgamma)
      simpa only [spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_one,
        one_mul,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
        neg_zero,zero_mul,neg_mul,one_mul,zero_sub,neg_neg] using hh
  · refine ⟨1,by norm_num,by norm_num,?_⟩
    intro t _
    simpa only [one_mul,spectralLiouvilleMomentum] using
      spectralComplexSqrt_re_nonneg (spectralWKBSquaredMomentum (-1)
        (homogeneousSpectralLocalizationFrequency h b eta omega t) gamma)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLiouvilleOscillatoryPhase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A bound for the whole positive-frequency phase, in either oscillatory
orientation, follows from the real phase integral. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralLiouville_positive_phase_bound
    (h b eta omega gamma R E A : ℝ) (hR : 0 < R) (hRE : R ≤ E)
    (chi : ℂ) (hchi : ‖chi‖ = 1) (hchiRe : chi.re = 0)
    (hF : ∀ t ∈ Icc R E, 0 < homogeneousSpectralLocalizationFrequency h b eta omega t)
    (hA : (∫ t in R..E, 1/Real.sqrt
      (homogeneousSpectralLocalizationFrequency h b eta omega t)) ≤ A) :
    ∀ r ∈ Icc R E,
      |(spectralWKBPhase R chi (spectralLiouvilleMomentum 1 h b eta omega gamma) r).re| ≤
        |gamma| * A := by
  have hFc : ContinuousOn (homogeneousSpectralLocalizationFrequency h b eta omega) (Icc R E) :=
    fun t ht => (homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t
      (hR.trans_le ht.1)).continuousAt.continuousWithinAt
  have hgc : ContinuousOn (fun t => 1/Real.sqrt
      (homogeneousSpectralLocalizationFrequency h b eta omega t)) (Icc R E) :=
    continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn hFc)
      (fun t ht => (Real.sqrt_pos.mpr (hF t ht)).ne')
  intro r hr
  have hs : Icc R r ⊆ Icc R E := Icc_subset_Icc le_rfl hr.2
  have hp := spectralLiouville_phase_error 1 h b eta omega gamma R r (by norm_num)
    hR hr.1 chi hchi (fun t ht => by simpa only [one_mul] using hF t (hs ht))
  have hi : (∫ t in R..r, 1/Real.sqrt
      (homogeneousSpectralLocalizationFrequency h b eta omega t)) ≤ A := by
    apply le_trans _ hA
    exact intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
      (Filter.Eventually.of_forall (fun t => by positivity))
      (ContinuousOn.intervalIntegrable_of_Icc hRE hgc)
  apply le_trans _ (mul_le_mul_of_nonneg_left hi (abs_nonneg gamma))
  simpa only [one_mul,hchiRe,zero_mul,sub_zero] using hp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarReflection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Reflection of scalar Cauchy states and construction from terminal data. -/

open Set
namespace DefocusingNLS

theorem spectralScalarReflect_hasDerivAt (a b r : ℝ) (q : ℝ → ℂ × ℂ) (V : ℂ)
    (hq : HasDerivAt q (spectralScalarField V (q (a+b-r))) (a+b-r)) :
    HasDerivAt (spectralScalarReflect a b q)
      (spectralScalarField V (spectralScalarReflect a b q r)) r := by
  have hd := hq.scomp r ((hasDerivAt_id r).const_sub (a+b))
  have h1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hd
  have h2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt r hd
  have hh := h1.prodMk h2.neg
  apply hh.congr_deriv
  apply Prod.ext
  · change (((-1 : ℝ) • spectralScalarField V (q (a+b-r))).1)=-(q (a+b-r)).2
    simp [spectralScalarField]
  · change -(((-1 : ℝ) • spectralScalarField V (q (a+b-r))).2)=-V*(q (a+b-r)).1
    simp [spectralScalarField]

theorem spectralScalarReflect_continuous (a b : ℝ) (q : ℝ → ℂ × ℂ) (hq : Continuous q) :
    Continuous (spectralScalarReflect a b q) := by
  have hc : Continuous (fun r => q (a+b-r)) := hq.comp (continuous_const.sub continuous_id)
  exact hc.fst.prodMk hc.snd.neg

theorem spectralScalar_terminal_exists (a b : ℝ) (hab : a≤ b)
    (V : ℝ → ℂ) (hV : ContinuousOn V (Icc a b)) (x : ℂ × ℂ) :
    ∃ q : ℝ → ℂ × ℂ, Continuous q ∧ q b=x ∧
      ∀ r ∈ Icc a b, HasDerivAt q (spectralScalarField (V r) (q r)) r := by
  let W := fun t : ℝ => V (a+b-t)
  have hW : ContinuousOn W (Icc a b) := hV.comp
    (continuous_const.sub continuous_id).continuousOn (by
      intro t ht
      constructor <;> linarith [ht.1,ht.2])
  obtain ⟨z,hz,hza,hzd⟩ := spectralScalar_local_exists a b hab W hW (x.1,-x.2)
  refine ⟨spectralScalarReflect a b z,spectralScalarReflect_continuous a b z hz,?_,?_⟩
  · simp only [spectralScalarReflect,add_sub_cancel_right,hza,neg_neg,Prod.mk.eta]
  · intro r hr
    have hrr : a+b-r ∈ Icc a b := by constructor <;> linarith [hr.1,hr.2]
    have hh := spectralScalarReflect_hasDerivAt a b r z (W (a+b-r)) (hzd _ hrr)
    have he : W (a+b-r)=V r := by dsimp only [W]; congr 1; ring
    simpa only [he] using hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralOutgoingComparison
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar outgoing comparison solution is constructed from its exact
remote Cauchy data, including the normalized flux and size. -/

open Set
namespace DefocusingNLS

theorem spectralLiouville_outgoing_exists (h b eta omega gamma R E : ℝ)
    (hh : h^2=1) (hR : 0<R) (hRE : R≤E)
    (hF : 0<homogeneousSpectralLocalizationFrequency h b eta omega E)
    (hgamma : |gamma|≤homogeneousSpectralLocalizationFrequency h b eta omega E) :
    ∃ q : ℝ → ℂ × ℂ, Continuous q ∧
      q E=spectralOscillatoryData h
        (Real.sqrt (Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega E))) ∧
      spectralScalarFlux (q E)=h ∧
      spectralShellNorm (Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma E‖) (q E)≤3 ∧
      ∀ t ∈ Icc R E, HasDerivAt q
        (spectralScalarField ((homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+
          Complex.I*(gamma : ℂ)) (q t)) t := by
  let V := fun t => (homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+Complex.I*(gamma : ℂ)
  let k := Real.sqrt (Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega E))
  have hk : 0<k := Real.sqrt_pos.2 (Real.sqrt_pos.2 hF)
  have hV : ContinuousOn V (Icc R E) := by
    apply ContinuousOn.add _ continuousOn_const
    apply Complex.continuous_ofReal.comp_continuousOn
    intro t ht
    exact (homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t
      (hR.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨q,hq,hqE,hqD⟩ := spectralScalar_terminal_exists R E hRE V hV (spectralOscillatoryData h k)
  refine ⟨q,hq,hqE,?_,?_,hqD⟩
  · rw [hqE]
    exact spectralOscillatoryData_flux h k hk.ne'
  · rw [hqE]
    simpa only [spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_one,one_mul] using
      spectralOscillatoryData_complex_norm h
        (homogeneousSpectralLocalizationFrequency h b eta omega E) gamma hh hF hgamma

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarCoefficientStability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite-interval continuous dependence for the actual scalar coefficients,
used for the rescaled Airy limit. -/

open Set
namespace DefocusingNLS

theorem spectralScalarField_coefficient_bound (V W : ℂ) (u v : ℂ × ℂ) :
    ‖spectralScalarField V u-spectralScalarField W v‖≤
      (1+‖V‖)*‖u-v‖+‖W-V‖*‖v‖ := by
  have he : spectralScalarField V u-spectralScalarField W v=
      (spectralScalarField V u-spectralScalarField V v)+(0,(W-V)*v.1) := by
    apply Prod.ext <;> dsimp only [spectralScalarField,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] <;> ring
  have hn : ‖((0 : ℂ),(W-V)*v.1)‖≤‖W-V‖*‖v‖ := by
    rw [Prod.norm_def,Prod.fst,Prod.snd,norm_zero,max_eq_right (norm_nonneg _),norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _)
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (spectralScalarField_lipschitz V u v) hn)

theorem spectralScalar_coefficient_stability
    (T B delta M : ℝ) (hB : 0≤B) (hd : 0≤delta) (hM : 0≤M)
    (V W : ℝ → ℂ) (q p : ℝ → ℂ × ℂ)
    (hq : ContinuousOn q (Icc 0 T)) (hp : ContinuousOn p (Icc 0 T))
    (hqD : ∀ t ∈ Icc 0 T, HasDerivAt q (spectralScalarField (V t) (q t)) t)
    (hpD : ∀ t ∈ Icc 0 T, HasDerivAt p (spectralScalarField (W t) (p t)) t)
    (hV : ∀ t ∈ Icc 0 T, ‖V t‖≤B)
    (hVW : ∀ t ∈ Icc 0 T, ‖W t-V t‖≤delta)
    (hpb : ∀ t ∈ Icc 0 T, ‖p t‖≤M)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖q t-p t‖≤(‖q 0-p 0‖+delta*M/(1+B))*Real.exp ((1+B)*T) := by
  apply radial_finite_difference_bound T (1+B) (delta*M) (by positivity) (mul_nonneg hd hM)
    q p (fun t => spectralScalarField (V t) (q t)) (fun t => spectralScalarField (W t) (p t))
    hq hp hqD hpD _ t ht
  intro s hs
  apply (spectralScalarField_coefficient_bound (V s) (W s) (q s) (p s)).trans
  exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl (hV s hs)) (norm_nonneg _))
    (mul_le_mul (hVW s hs) (hpb s hs) (norm_nonneg _) hd)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarFluxLower
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! An explicit flux lower bound survives a small error in the weighted
Cauchy data, with constants suitable for the outgoing WKB comparison. -/

namespace DefocusingNLS

theorem spectralScalarFlux_lower_of_close (h k c A B delta : ℝ) (u v : ℂ × ℂ)
    (hh : h^2 = 1) (hk : 0 < k)
    (hflux : c ≤ h*spectralScalarFlux v)
    (hu : spectralShellNorm k u ≤ A) (hv : spectralShellNorm k v ≤ B)
    (hclose : spectralShellNorm k (u-v) ≤ delta) :
    c-delta*(A+B) ≤ h*spectralScalarFlux u := by
  have hhabs : |h| = 1 := by nlinarith [sq_abs h,abs_nonneg h]
  have hd0 : 0 ≤ delta := (spectralShellNorm_nonneg k hk.le _).trans hclose
  have hdiff : |h*(spectralScalarFlux u-spectralScalarFlux v)| ≤ delta*(A+B) := by
    rw [abs_mul,hhabs,one_mul]
    apply (spectralScalarFlux_sub_bound k hk u v).trans
    exact mul_le_mul hclose (add_le_add hu hv)
      (add_nonneg (spectralShellNorm_nonneg k hk.le _) (spectralShellNorm_nonneg k hk.le _)) hd0
  have hl := (abs_le.mp hdiff).1
  nlinarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarUniqueness
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Local uniqueness from two constructed comparison solutions and conserved
Wronskians. No global coefficient extension is required. -/

open Set
namespace DefocusingNLS

theorem spectralScalar_unique_right (a b : ℝ) (hab : a≤b)
    (V : ℝ → ℂ) (hV : ContinuousOn V (Icc a b)) (q p : ℝ → ℂ × ℂ)
    (hq : ContinuousOn q (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hqD : ∀ t ∈ Ioo a b, HasDerivAt q (spectralScalarField (V t) (q t)) t)
    (hpD : ∀ t ∈ Ioo a b, HasDerivAt p (spectralScalarField (V t) (p t)) t)
    (hinit : q a=p a) : q b=p b := by
  obtain ⟨D,hD,hDa,hDD⟩ := spectralScalar_local_exists a b hab V hV (1,0)
  obtain ⟨U,hU,hUa,hUD⟩ := spectralScalar_local_exists a b hab V hV (0,1)
  have hDD' (t : ℝ) (ht : t ∈ Ioo a b) := hDD t ⟨ht.1.le,ht.2.le⟩
  have hUD' (t : ℝ) (ht : t ∈ Ioo a b) := hUD t ⟨ht.1.le,ht.2.le⟩
  have hW := spectralScalarWronskian_eq a b hab V D U hD.continuousOn hU.continuousOn hDD' hUD'
  rw [hDa,hUa] at hW
  have hWb : spectralScalarWronskian (D b) (U b)=1 := by simpa only [spectralScalarWronskian,mul_one,mul_zero,sub_zero] using hW
  have hqU := spectralScalarWronskian_eq a b hab V q U hq hU.continuousOn hqD hUD'
  have hpU := spectralScalarWronskian_eq a b hab V p U hp hU.continuousOn hpD hUD'
  have hDq := spectralScalarWronskian_eq a b hab V D q hD.continuousOn hq hDD' hqD
  have hDp := spectralScalarWronskian_eq a b hab V D p hD.continuousOn hp hDD' hpD
  have he1 : spectralScalarWronskian (q b) (U b)=spectralScalarWronskian (p b) (U b) := by
    rw [hqU,hinit,hpU]
  have he2 : spectralScalarWronskian (D b) (q b)=spectralScalarWronskian (D b) (p b) := by
    rw [hDq,hinit,hDp]
  have hqd := spectralScalarWronskian_decomposition (D b) (U b) (q b) 1 one_ne_zero hWb
  have hpd := spectralScalarWronskian_decomposition (D b) (U b) (p b) 1 one_ne_zero hWb
  rw [he1,he2] at hqd
  exact hqd.symm.trans hpd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarHalfLineExistence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compatible finite-interval solutions give a comparison solution on the
entire right half-line. No uniform bound on the coefficient is needed. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralScalar_halfLine_exists (T : ℝ) (V : ℝ → ℂ)
    (hV : Continuous V) (x : ℂ × ℂ) :
    ∃ q : ℝ → ℂ × ℂ, Continuous q ∧ q T = x ∧
      ∀ t, T ≤ t → HasDerivAt q (spectralScalarField (V t) (q t)) t := by
  have hex (n : ℕ) := spectralScalar_local_exists T (T + (n : ℝ) + 1)
    (by linarith [(show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n)]) V hV.continuousOn x
  choose U hUc hUT hUD using hex
  have hcompat (n m : ℕ) (t : ℝ) (ht : T ≤ t)
      (htn : t ≤ T + (n : ℝ) + 1) (htm : t ≤ T + (m : ℝ) + 1) :
      U n t = U m t := by
    apply spectralScalar_unique_right T t ht V hV.continuousOn (U n) (U m)
      (hUc n).continuousOn (hUc m).continuousOn
    · intro s hs
      exact hUD n s ⟨hs.1.le,hs.2.le.trans htn⟩
    · intro s hs
      exact hUD m s ⟨hs.1.le,hs.2.le.trans htm⟩
    · rw [hUT,hUT]
  let idx : ℝ → ℕ := fun t => Classical.choose (exists_nat_gt (t - T))
  have hidx (t : ℝ) : t < T + (idx t : ℝ) + 1 := by
    have hi := Classical.choose_spec (exists_nat_gt (t - T))
    change t - T < (idx t : ℝ) at hi
    linarith
  let q := fun t => if t < T then U 0 t else U (idx t) t
  have heq (n : ℕ) (t : ℝ) (ht : T ≤ t) (htn : t ≤ T + (n : ℝ) + 1) :
      q t = U n t := by
    dsimp only [q]
    rw [ite_eq_right (not_lt_of_ge ht)]
    exact hcompat (idx t) n t ht (hidx t).le htn
  have hlocal (t : ℝ) : ∃ n : ℕ, q =ᶠ[𝓝 t] U n := by
    by_cases ht : t ≤ T
    · refine ⟨0,?_⟩
      filter_upwards [Iio_mem_nhds (show t < T + 1 by linarith)] with s hs
      by_cases hsT : s < T
      · simp only [q,ite_eq_left hsT]
      · exact heq 0 s (le_of_not_gt hsT) (by simpa using hs.le)
    · have hTt : T < t := lt_of_not_ge ht
      refine ⟨idx t,?_⟩
      filter_upwards [Ioo_mem_nhds hTt (hidx t)] with s hs
      exact heq (idx t) s hs.1.le hs.2.le
  have hqc : Continuous q := by
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨n,hn⟩ := hlocal t
    exact ((hUc n).continuousAt).congr_of_eventuallyEq hn
  refine ⟨q,hqc,?_,?_⟩
  · rw [heq 0 T le_rfl (by simp),hUT]
  · intro t ht
    by_cases he : t = T
    · subst t
      have hnear : q =ᶠ[𝓝 T] U 0 := by
        filter_upwards [Iio_mem_nhds (show T < T + 1 by linarith)] with s hs
        by_cases hsT : s < T
        · simp only [q,ite_eq_left hsT]
        · exact heq 0 s (le_of_not_gt hsT) (by simpa using hs.le)
      rw [heq 0 T le_rfl (by simp)]
      exact (hUD 0 T ⟨le_rfl,by simp⟩).congr_of_eventuallyEq hnear
    · have hTt : T < t := lt_of_le_of_ne ht (Ne.symm he)
      have hnear : q =ᶠ[𝓝 t] U (idx t) := by
        filter_upwards [Ioo_mem_nhds hTt (hidx t)] with s hs
        exact heq (idx t) s hs.1.le hs.2.le
      rw [heq (idx t) t ht (hidx t).le]
      exact (hUD (idx t) t ⟨ht,(hidx t).le⟩).congr_of_eventuallyEq hnear

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarIntervalStability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuous dependence on any compact interval, in the coordinates used by
the turning-point rescaling. -/

open Set
namespace DefocusingNLS

theorem spectralScalar_interval_stability
    (a b B delta M : ℝ) (hB : 0 ≤ B) (hd : 0 ≤ delta) (hM : 0 ≤ M)
    (V W : ℝ → ℂ) (q p : ℝ → ℂ × ℂ)
    (hq : ContinuousOn q (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hqD : ∀ t ∈ Icc a b, HasDerivAt q (spectralScalarField (V t) (q t)) t)
    (hpD : ∀ t ∈ Icc a b, HasDerivAt p (spectralScalarField (W t) (p t)) t)
    (hV : ∀ t ∈ Icc a b, ‖V t‖ ≤ B)
    (hVW : ∀ t ∈ Icc a b, ‖W t - V t‖ ≤ delta)
    (hpb : ∀ t ∈ Icc a b, ‖p t‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc a b) :
    ‖q t - p t‖ ≤ (‖q a - p a‖ + delta * M / (1 + B)) *
      Real.exp ((1 + B) * (b - a)) := by
  have hmem (s : ℝ) (hs : s ∈ Icc 0 (b - a)) : a + s ∈ Icc a b := by
    constructor <;> linarith [hs.1,hs.2]
  have hc : ContinuousOn (fun s => a + s) (Icc 0 (b - a)) :=
    (continuous_const.add continuous_id).continuousOn
  have hqd (s : ℝ) (hs : s ∈ Icc 0 (b - a)) :
      HasDerivAt (fun z => q (a + z))
        (spectralScalarField (V (a + s)) (q (a + s))) s := by
    simpa only [Function.comp_def,one_smul,id_eq] using
      (hqD (a + s) (hmem s hs)).scomp s ((hasDerivAt_id s).const_add a)
  have hpd (s : ℝ) (hs : s ∈ Icc 0 (b - a)) :
      HasDerivAt (fun z => p (a + z))
        (spectralScalarField (W (a + s)) (p (a + s))) s := by
    simpa only [Function.comp_def,one_smul,id_eq] using
      (hpD (a + s) (hmem s hs)).scomp s ((hasDerivAt_id s).const_add a)
  have h := spectralScalar_coefficient_stability (b - a) B delta M hB hd hM
    (fun s => V (a + s)) (fun s => W (a + s))
    (fun s => q (a + s)) (fun s => p (a + s))
    (hq.comp hc hmem) (hp.comp hc hmem) hqd hpd
    (fun s hs => hV (a + s) (hmem s hs))
    (fun s hs => hVW (a + s) (hmem s hs))
    (fun s hs => hpb (a + s) (hmem s hs))
    (t - a) ⟨sub_nonneg.mpr ht.1,sub_le_sub_right ht.2 a⟩
  simpa only [add_zero,add_sub_cancel] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralScalarUniformDependence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence of scalar Cauchy problems on a fixed interval follows
from uniform convergence of the coefficients and convergence of initial data. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralScalar_uniform_dependence
    (a b : ℝ) (V : ℕ → ℝ → ℂ) (W : ℝ → ℂ)
    (q : ℕ → ℝ → ℂ × ℂ) (p : ℝ → ℂ × ℂ)
    (hW : ContinuousOn W (Icc a b)) (hp : ContinuousOn p (Icc a b))
    (hpD : ∀ t ∈ Icc a b, HasDerivAt p (spectralScalarField (W t) (p t)) t)
    (hq : ∀ᶠ n in atTop, ContinuousOn (q n) (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivAt (q n) (spectralScalarField (V n t) (q n t)) t)
    (hVW : TendstoUniformlyOn V W atTop (Icc a b))
    (hinit : Tendsto (fun n => q n a) atTop (𝓝 (p a))) :
    TendstoUniformlyOn q p atTop (Icc a b) := by
  obtain ⟨B₀,hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hW
  obtain ⟨M₀,hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  let B := max B₀ 0 + 1
  let M := max M₀ 0
  let C := Real.exp ((1 + B) * (b - a))
  have hB : 0 ≤ B := by dsimp only [B] <;> positivity
  have hM : 0 ≤ M := le_max_right _ _
  have hC : 0 < C := Real.exp_pos _
  have hpb (t : ℝ) (ht : t ∈ Icc a b) : ‖p t‖ ≤ M :=
    (hM₀ t ht).trans (le_max_left _ _)
  have hinit' : Tendsto (fun n => ‖q n a - p a‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using (hinit.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => p a) atTop (𝓝 (p a)))).norm
  rw [Metric.tendstoUniformlyOn_iff]
  intro eps heps
  let delta := min 1 (eps / (4 * C * (M + 1)))
  have hd : 0 < delta := lt_min (by norm_num) (by positivity)
  have hd1 : delta ≤ 1 := min_le_left _ _
  have hde : delta * (4 * C * (M + 1)) ≤ eps :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hi : 0 < eps / (2 * C) := by positivity
  filter_upwards [hq, (Metric.tendstoUniformlyOn_iff.mp hVW) delta hd,
    hinit'.eventually (gt_mem_nhds hi)] with n hqn hv hn t ht
  have hdiff (s : ℝ) (hs : s ∈ Icc a b) : ‖W s - V n s‖ ≤ delta := by
    simpa only [dist_eq_norm] using (hv s hs).le
  have hbound (s : ℝ) (hs : s ∈ Icc a b) : ‖V n s‖ ≤ B := by
    calc
      ‖V n s‖ ≤ ‖W s‖ + ‖W s - V n s‖ := norm_le_norm_add_norm_sub _ _
      _ ≤ max B₀ 0 + 1 := add_le_add ((hB₀ s hs).trans (le_max_left _ _))
        ((hdiff s hs).trans hd1)
      _ = B := rfl
  have hstab := spectralScalar_interval_stability a b B delta M hB hd.le hM
    (V n) W (q n) p hqn.1 hp hqn.2 hpD hbound hdiff hpb t ht
  have hden : 1 ≤ 1 + B := by linarith
  have hterm : delta * M / (1 + B) ≤ delta * (M + 1) := by
    calc
      delta * M / (1 + B) ≤ delta * M :=
        div_le_self (mul_nonneg hd.le hM) hden
      _ ≤ delta * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hd.le
  have hni : ‖q n a - p a‖ * (2 * C) < eps := (lt_div_iff₀ (by positivity)).mp hn
  have hsmall : (‖q n a - p a‖ + delta * M / (1 + B)) * C < eps := by
    have htC := mul_le_mul_of_nonneg_right hterm hC.le
    nlinarith
  rw [dist_eq_norm,norm_sub_rev]
  exact hstab.trans_lt hsmall

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact identities and a uniform quadratic error for the Liouville frequency
at its unique turning point. These identify the rescaled limiting equation. -/

namespace DefocusingNLS

theorem spectralTurningFrequency_identity (h b eta omega r₀ r : ℝ)
    (hr₀ : r₀≠0) (hr : r≠0)
    (hzero : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    homogeneousSpectralLocalizationFrequency h b eta omega r=
      (r₀^2/16)*((r/r₀)^2-1)+((eta+99/4)/r₀^2)*(1-(r₀/r)^2) := by
  have hz : b-h*omega=(eta+99/4)/r₀^2-r₀^2/16 := by
    dsimp only [homogeneousSpectralLocalizationFrequency] at hzero
    linarith
  dsimp only [homogeneousSpectralLocalizationFrequency]
  calc
    _ = r^2/16+(b-h*omega)-(eta+99/4)/r^2 := by ring
    _ = _ := by rw [hz]; field_simp <;> ring

theorem spectralTurningFrequency_remainder (h b eta omega r₀ delta : ℝ)
    (hr₀ : r₀≠0) (hr : r₀+delta≠0)
    (hzero : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    homogeneousSpectralLocalizationFrequency h b eta omega (r₀+delta)-
      (r₀/8+2*(eta+99/4)/r₀^3)*delta=
      delta^2*(1/16-(eta+99/4)*(3*r₀+2*delta)/(r₀^3*(r₀+delta)^2)) := by
  rw [spectralTurningFrequency_identity h b eta omega r₀ (r₀+delta) hr₀ hr hzero]
  field_simp
  ring

theorem spectralTurningFrequency_remainder_bound (h b eta omega r₀ delta : ℝ)
    (hr₀ : 0 < r₀) (heta : 0≤eta) (hdelta : |delta| ≤ r₀/2)
    (hzero : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    |homogeneousSpectralLocalizationFrequency h b eta omega (r₀+delta)-
      (r₀/8+2*(eta+99/4)/r₀^3)*delta|≤
      delta^2*(1/16+16*(eta+99/4)/r₀^4) := by
  have hd := abs_le.mp hdelta
  have hr : 0 < r₀+delta := by linarith
  have hL : 0≤eta+99/4 := by linarith
  have hr2 : 0 < r₀^2 := sq_pos_of_pos hr₀
  have hx2 : 0<(r₀+delta)^2 := sq_pos_of_pos hr
  have hden : 0 < r₀^3*(r₀+delta)^2 := by positivity
  have hnum : 0≤3*r₀+2*delta := by linarith
  have hsq : r₀^2/4≤(r₀+delta)^2 := by nlinarith
  have hf : (3*r₀+2*delta)/(r₀^3*(r₀+delta)^2)≤16/r₀^4 := by
    apply (div_le_div_iff₀ hden (by positivity : 0 < r₀^4)).mpr
    have hh := mul_le_mul_of_nonneg_left hsq (show 0≤16*r₀^3 from by positivity)
    have htop := mul_le_mul_of_nonneg_right (show 3*r₀+2*delta≤4*r₀ from by linarith) (show 0 ≤ r₀^4 from by positivity)
    nlinarith
  rw [spectralTurningFrequency_remainder h b eta omega r₀ delta hr₀.ne' hr.ne' hzero,abs_mul,
    abs_of_nonneg (sq_nonneg delta)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg delta)
  have hn : 0≤(eta+99/4)*(3*r₀+2*delta)/(r₀^3*(r₀+delta)^2) := by positivity
  have hb := mul_le_mul_of_nonneg_left hf hL
  simp only [← mul_div_assoc] at hb
  have ha : |(1/16 : ℝ)-(eta+99/4)*(3*r₀+2*delta)/(r₀^3*(r₀+delta)^2)|≤
      |(1/16 : ℝ)|+|(eta+99/4)*(3*r₀+2*delta)/(r₀^3*(r₀+delta)^2)| := by
    simpa only [Real.norm_eq_abs] using
      norm_sub_le (1/16 : ℝ) ((eta+99/4)*(3*r₀+2*delta)/(r₀^3*(r₀+delta)^2))
  exact ha.trans (by
    rw [abs_of_nonneg (by norm_num : (0 : ℝ)≤1/16),abs_of_nonneg hn]
    simpa only [mul_comm (eta+99/4) 16] using add_le_add (le_refl (1/16 : ℝ)) hb)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningRescale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Quantitative convergence of the rescaled potential to the Airy coefficient.
The estimate applies on each fixed rescaled compact interval. -/

namespace DefocusingNLS

theorem spectralTurning_rescaled_error (h b eta omega r₀ d xi : ℝ)
    (hr₀ : 0 < r₀) (heta : 0≤eta) (hdelta : |d*xi| ≤ r₀/2)
    (hzero : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : (r₀/8+2*(eta+99/4)/r₀^3)*d^3=1) :
    |d^2*homogeneousSpectralLocalizationFrequency h b eta omega (r₀+d*xi)-xi|≤
      d^4*xi^2*(1/16+16*(eta+99/4)/r₀^4) := by
  have hb := spectralTurningFrequency_remainder_bound h b eta omega r₀ (d*xi)
    hr₀ heta hdelta hzero
  have he : d^2*homogeneousSpectralLocalizationFrequency h b eta omega (r₀+d*xi)-xi=
      d^2*(homogeneousSpectralLocalizationFrequency h b eta omega (r₀+d*xi)-
        (r₀/8+2*(eta+99/4)/r₀^3)*(d*xi)) := by
    linear_combination xi*hscale
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg d)]
  calc
    _ ≤ d^2*((d*xi)^2*(1/16+16*(eta+99/4)/r₀^4)) :=
      mul_le_mul_of_nonneg_left hb (sq_nonneg d)
    _ = _ := by ring

theorem spectralTurning_rescaled_coefficient (eta r₀ d : ℝ)
    (hr₀ : 0 < r₀) (hd : 0≤d) (heta : 0≤eta)
    (hscale : (r₀/8+2*(eta+99/4)/r₀^3)*d^3=1) :
    d^4*(1/16+16*(eta+99/4)/r₀^4)≤(17/2)*d/r₀ := by
  have hr3 : 0 < r₀^3 := pow_pos hr₀ 3
  have he : (r₀^4/8+2*(eta+99/4))*d^3=r₀^3 := by
    have hh := congrArg (fun x : ℝ => x*r₀^3) hscale
    field_simp at hh
    nlinarith [hh]
  have h₁ : r₀^4*d^3≤8*r₀^3 := by
    nlinarith [mul_nonneg (show 0≤eta+99/4 by linarith) (show 0≤d^3 by positivity)]
  have h₂ : (eta+99/4)*d^3 ≤ r₀^3/2 := by
    nlinarith [mul_nonneg (show 0 ≤ r₀^4 by positivity) (show 0≤d^3 by positivity)]
  have h₁' : r₀^4*d^4≤8*r₀^3*d := by nlinarith [mul_le_mul_of_nonneg_right h₁ hd]
  have h₂' : (eta+99/4)*d^4 ≤ r₀^3*d/2 := by nlinarith [mul_le_mul_of_nonneg_right h₂ hd]
  apply (mul_le_mul_iff_left₀ (show 0 < r₀^4 by positivity)).mp
  field_simp
  nlinarith [h₁',h₂']

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningCoefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual complex Liouville coefficient converges to the Airy coefficient
on each fixed rescaled interval, with an explicit uniform error. -/

namespace DefocusingNLS

theorem spectralTurningCoefficient_bound (h b eta omega gamma r₀ d M xi : ℝ)
    (hr₀ : 0 < r₀) (hd : 0≤d) (heta : 0≤eta) (hM : 0≤M)
    (hxi : |xi|≤M) (hsmall : d*M ≤ r₀/2)
    (hzero : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : (r₀/8+2*(eta+99/4)/r₀^3)*d^3=1) :
    ‖spectralTurningCoefficient h b eta omega gamma r₀ d xi-(xi : ℂ)‖≤
      (17/2)*M^2*d/r₀+|gamma| * d^2 := by
  have hdelta : |d*xi| ≤ r₀/2 := by
    rw [abs_mul,abs_of_nonneg hd]
    exact (mul_le_mul_of_nonneg_left hxi hd).trans hsmall
  have hb := spectralTurning_rescaled_error h b eta omega r₀ d xi hr₀ heta hdelta hzero hscale
  have hc := spectralTurning_rescaled_coefficient eta r₀ d hr₀ hd heta hscale
  have hxi2 : xi^2≤M^2 := by nlinarith [sq_abs xi,abs_nonneg xi]
  have hre : |d^2*homogeneousSpectralLocalizationFrequency h b eta omega (r₀+d*xi)-xi|≤
      (17/2)*M^2*d/r₀ := by
    calc
      _ ≤ d^4*xi^2*(1/16+16*(eta+99/4)/r₀^4) := hb
      _ = (d^4*(1/16+16*(eta+99/4)/r₀^4))*xi^2 := by ring
      _ ≤ ((17/2)*d/r₀)*M^2 := mul_le_mul hc hxi2 (sq_nonneg xi) (by positivity)
      _ = _ := by ring
  have he : spectralTurningCoefficient h b eta omega gamma r₀ d xi-(xi : ℂ)=
      ((d^2*homogeneousSpectralLocalizationFrequency h b eta omega (r₀+d*xi)-xi : ℝ) : ℂ)+
        Complex.I*((gamma*d^2 : ℝ) : ℂ) := by
    dsimp only [spectralTurningCoefficient]
    push_cast
    ring
  rw [he]
  calc
    _ ≤ ‖((d^2*homogeneousSpectralLocalizationFrequency h b eta omega (r₀+d*xi)-xi : ℝ) : ℂ)‖+
        ‖Complex.I*((gamma*d^2 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = |d^2*homogeneousSpectralLocalizationFrequency h b eta omega (r₀+d*xi)-xi|+|gamma| * d^2 := by
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg d)]
    _ ≤ _ := add_le_add hre le_rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningScaleLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The Airy length tends to zero as the actual turning radius escapes.
This follows directly from its defining equation, without an assumed scale limit. -/

open Filter Set Topology
namespace DefocusingNLS

theorem spectralTurningScale_cubic (eta r₀ d : ℝ) (hr₀ : 0 < r₀)
    (hd : 0≤d) (heta : 0≤eta)
    (hscale : (r₀/8+2*(eta+99/4)/r₀^3)*d^3=1) : r₀*d^3≤8 := by
  have hn : 0≤(2*(eta+99/4)/r₀^3)*d^3 := by positivity
  nlinarith

theorem spectralTurningScale_lt (eta r₀ d eps : ℝ) (hr₀ : 0 < r₀)
    (hd : 0≤d) (heta : 0≤eta) (heps : 0<eps) (hlarge : 8/eps^3 < r₀)
    (hscale : (r₀/8+2*(eta+99/4)/r₀^3)*d^3=1) : d<eps := by
  have hc := spectralTurningScale_cubic eta r₀ d hr₀ hd heta hscale
  have hl : 8 < r₀*eps^3 := (div_lt_iff₀ (pow_pos heps 3)).mp hlarge
  by_contra hn
  have hp := pow_le_pow_left₀ heps.le (le_of_not_gt hn) 3
  have hm := mul_le_mul_of_nonneg_left hp hr₀.le
  linarith

theorem spectralTurningScale_tendsto (eta r₀ d : ℕ → ℝ)
    (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0≤d n ∧ 0≤eta n ∧
      (r₀ n/8+2*(eta n+99/4)/(r₀ n)^3)*(d n)^3=1) :
    Tendsto d atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro eps heps
  filter_upwards [hdata,hr₀.eventually (eventually_gt_atTop (8/eps^3))] with n hn hl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hn.2.1]
  exact spectralTurningScale_lt (eta n) (r₀ n) (d n) eps hn.1 hn.2.1 hn.2.2.1 heps hl hn.2.2.2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningUniformLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform convergence to the Airy coefficient on each fixed rescaled interval.
The scale limit is derived from the turning-point normalization. -/

open Filter Set Topology
namespace DefocusingNLS

theorem spectralTurningCoefficient_uniform_limit
    (h : ℝ) (b eta omega gamma r₀ d : ℕ → ℝ) (M G : ℝ) (hM : 0≤M)
    (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0≤d n ∧ 0≤eta n ∧ |gamma n|≤G ∧
      homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n)=0 ∧
      (r₀ n/8+2*(eta n+99/4)/(r₀ n)^3)*(d n)^3=1) :
    TendstoUniformlyOn
      (fun n xi => spectralTurningCoefficient h (b n) (eta n) (omega n) (gamma n) (r₀ n) (d n) xi)
      (fun xi => (xi : ℂ)) atTop (Icc (-M) M) := by
  have hd : Tendsto d atTop (𝓝 0) := spectralTurningScale_tendsto eta r₀ d hr₀
    (hdata.mono (fun n hn => ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.2.2⟩))
  have hrate : Tendsto (fun n => (17/2 : ℝ)*M^2*d n+G*(d n)^2) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_pow (by decide : 2≠0),add_zero] using
      (hd.const_mul ((17/2 : ℝ)*M^2)).add ((hd.pow 2).const_mul G)
  rw [Metric.tendstoUniformlyOn_iff]
  intro eps heps
  filter_upwards [hdata,hr₀.eventually (eventually_ge_atTop (max 1 (2*M))),
    hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1)),
    hrate.eventually (gt_mem_nhds heps)] with n hn hr hd1 hsmall xi hxi
  have hr1 : 1 ≤ r₀ n := (le_max_left _ _).trans hr
  have hrM : 2*M ≤ r₀ n := (le_max_right _ _).trans hr
  have hxiM : |xi|≤M := abs_le.mpr hxi
  have hdM : d n*M ≤ r₀ n/2 := by nlinarith
  have hb := spectralTurningCoefficient_bound h (b n) (eta n) (omega n) (gamma n) (r₀ n) (d n) M xi
    hn.1 hn.2.1 hn.2.2.1 hM hxiM hdM hn.2.2.2.2.1 hn.2.2.2.2.2
  have hA : 0≤(17/2 : ℝ)*M^2*d n :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg M)) hn.2.1
  have hdiv : (17/2 : ℝ)*M^2*d n/r₀ n≤(17/2 : ℝ)*M^2*d n :=
    (div_le_iff₀ hn.1).mpr (by nlinarith)
  have hg := mul_le_mul_of_nonneg_right hn.2.2.2.1 (sq_nonneg (d n))
  rw [dist_comm,dist_eq_norm]
  exact (hb.trans (add_le_add hdiv hg)).trans_lt hsmall

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningAiryCoefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The reflected coefficient converges to the Airy coefficient on every
fixed compact interval, with no symmetry restriction on its endpoints. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurningAiryCoefficient_uniform_limit
    (h : ℝ) (b eta omega gamma r₀ d : ℕ → ℝ) (a c G : ℝ)
    (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ eta n ∧ |gamma n| ≤ G ∧
      homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n) = 0 ∧
      (r₀ n/8 + 2*(eta n+99/4)/(r₀ n)^3)*(d n)^3 = 1) :
    TendstoUniformlyOn
      (fun n t => spectralTurningCoefficient h (b n) (eta n) (omega n)
        (gamma n) (r₀ n) (d n) (-t))
      (fun t => -(t : ℂ)) atTop (Icc a c) := by
  let M := max |a| |c|
  have hM : 0 ≤ M := (abs_nonneg a).trans (le_max_left _ _)
  have ha : -M ≤ a := (neg_le_neg (le_max_left |a| |c|)).trans (neg_abs_le a)
  have hc : c ≤ M := (le_abs_self c).trans (le_max_right _ _)
  have hu := spectralTurningCoefficient_uniform_limit h b eta omega gamma r₀ d M G hM hr₀ hdata
  rw [Metric.tendstoUniformlyOn_iff]
  intro eps heps
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hu) eps heps] with n hn t ht
  have hm : -t ∈ Icc (-M) M := by constructor <;> linarith [ht.1,ht.2]
  simpa only [Complex.ofReal_neg] using hn (-t) hm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningState
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact Cauchy-state rescaling at a turning point. The value and derivative
factors preserve the complex flux. -/

namespace DefocusingNLS

theorem spectralTurningState_hasDerivAt
    (r₀ d s xi : ℝ) (hs : s≠0) (hsq : s^2=d) (q : ℝ → ℂ × ℂ) (V : ℂ)
    (hq : HasDerivAt q (spectralScalarField V (q (r₀+d*xi))) (r₀+d*xi)) :
    HasDerivAt (spectralTurningState r₀ d s q)
      (spectralScalarField ((d : ℂ)^2*V) (spectralTurningState r₀ d s q xi)) xi := by
  have hsC : (s : ℂ)≠0 := Complex.ofReal_ne_zero.mpr hs
  have hsqC : (s : ℂ)^2=(d : ℂ) := by exact_mod_cast hsq
  have hcomp := hq.scomp xi (((hasDerivAt_id xi).const_mul d).const_add r₀)
  have h1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt xi hcomp
  have h2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt xi hcomp
  apply ((h1.div_const (s : ℂ)).prodMk (h2.const_mul (s : ℂ))).congr_deriv
  apply Prod.ext
  · dsimp only [ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',Function.comp_apply,
      Prod.smul_fst,Prod.smul_snd,spectralScalarField,spectralTurningState]
    rw [Complex.real_smul]
    field_simp
    linear_combination -(q (r₀+d*xi)).2*hsqC
  · dsimp only [ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',Function.comp_apply,
      Prod.smul_fst,Prod.smul_snd,spectralScalarField,spectralTurningState]
    rw [Complex.real_smul]
    field_simp
    linear_combination -(d : ℂ)*V*(q (r₀+d*xi)).1*hsqC

theorem spectralTurningState_flux (r₀ d s xi : ℝ) (hs : s≠0) (q : ℝ → ℂ × ℂ) :
    (star (spectralTurningState r₀ d s q xi).1*(spectralTurningState r₀ d s q xi).2).im=
      (star (q (r₀+d*xi)).1*(q (r₀+d*xi)).2).im := by
  have hsC : (s : ℂ)≠0 := Complex.ofReal_ne_zero.mpr hs
  congr 1
  dsimp only [spectralTurningState]
  simp only [Complex.star_def,map_div₀,Complex.conj_ofReal]
  field_simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningAiryState
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Reflected turning-point coordinates put the forbidden side on the
positive Airy half-line. Reflection reverses the conserved flux. -/

namespace DefocusingNLS

theorem spectralTurningAiryState_continuous (r₀ d s : ℝ)
    (q : ℝ → ℂ × ℂ) (hq : Continuous q) :
    Continuous (spectralTurningAiryState r₀ d s q) := by
  apply spectralScalarReflect_continuous
  have hc : Continuous (fun t => q (r₀ + d * t)) :=
    hq.comp (continuous_const.add (continuous_const.mul continuous_id))
  exact (hc.fst.div_const (s : ℂ)).prodMk (hc.snd.const_mul (s : ℂ))

theorem spectralTurningAiryState_hasDerivAt
    (h b eta omega gamma r₀ d s t : ℝ) (hs : s ≠ 0) (hsq : s^2 = d)
    (q : ℝ → ℂ × ℂ)
    (hq : HasDerivAt q (spectralScalarField
      ((homogeneousSpectralLocalizationFrequency h b eta omega (r₀ - d*t) : ℂ) +
        Complex.I*(gamma : ℂ)) (q (r₀ - d*t))) (r₀ - d*t)) :
    HasDerivAt (spectralTurningAiryState r₀ d s q)
      (spectralScalarField
        (spectralTurningCoefficient h b eta omega gamma r₀ d (-t))
        (spectralTurningAiryState r₀ d s q t)) t := by
  have he : r₀ + d * (-t) = r₀ - d*t := by ring
  have hd := spectralTurningState_hasDerivAt r₀ d s (-t) hs hsq q
    ((homogeneousSpectralLocalizationFrequency h b eta omega (r₀-d*t) : ℂ) +
      Complex.I*(gamma : ℂ)) (by simpa only [he] using hq)
  have hr := spectralScalarReflect_hasDerivAt 0 0 t
    (spectralTurningState r₀ d s q)
    ((d : ℂ)^2*((homogeneousSpectralLocalizationFrequency h b eta omega (r₀-d*t) : ℂ) +
      Complex.I*(gamma : ℂ))) (by simpa only [zero_add,zero_sub] using hd)
  simpa only [spectralTurningAiryState,spectralTurningCoefficient,
    Complex.ofReal_pow,he] using hr

theorem spectralTurningAiryState_flux (r₀ d s t : ℝ) (hs : s ≠ 0)
    (q : ℝ → ℂ × ℂ) :
    spectralScalarFlux (spectralTurningAiryState r₀ d s q t) =
      -spectralScalarFlux (q (r₀-d*t)) := by
  simp only [spectralScalarFlux,spectralTurningAiryState,spectralScalarReflect,
    zero_add,zero_sub,mul_neg,Complex.neg_im]
  rw [spectralTurningState_flux r₀ d s (-t) hs q]
  simp only [mul_neg,sub_eq_add_neg]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningAiryLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual rescaled scalar solutions converge to one Airy solution whenever
their Cauchy data at the left endpoint converge. The equation is inherited
from the original radial equation, rather than assumed for the limit. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurningAiry_cauchy_limit
    (h : ℝ) (b eta omega gamma r₀ d : ℕ → ℝ) (a c R G : ℝ)
    (q : ℕ → ℝ → ℂ × ℂ) (x : ℂ × ℂ)
    (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ eta n ∧ |gamma n| ≤ G ∧
      homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n) = 0 ∧
      (r₀ n/8 + 2*(eta n+99/4)/(r₀ n)^3)*(d n)^3 = 1)
    (hq : ∀ᶠ n in atTop, Continuous (q n) ∧ ∀ r ∈ Icc R (2*r₀ n),
      HasDerivAt (q n) (spectralScalarField
        ((homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) r : ℂ) +
          Complex.I*(gamma n : ℂ)) (q n r)) r)
    (hinit : Tendsto (fun n =>
      spectralTurningAiryState (r₀ n) (d n) (Real.sqrt (d n)) (q n) a) atTop (𝓝 x)) :
    ∃ p : ℝ → ℂ × ℂ, Continuous p ∧ p a = x ∧
      (∀ t, a ≤ t → HasDerivAt p (spectralScalarField (-(t : ℂ)) (p t)) t) ∧
      TendstoUniformlyOn
        (fun n => spectralTurningAiryState (r₀ n) (d n) (Real.sqrt (d n)) (q n))
        p atTop (Icc a c) := by
  obtain ⟨p,hp,hpa,hpD⟩ := spectralScalar_halfLine_exists a (fun t => -(t : ℂ))
    (by fun_prop) x
  refine ⟨p,hp,hpa,hpD,?_⟩
  have hd := spectralTurningScale_tendsto eta r₀ d hr₀
    (hdata.mono (fun n hn => ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.2.2⟩))
  let M := max |a| |c|
  have hM : 0 ≤ M := (abs_nonneg a).trans (le_max_left _ _)
  have ha : -M ≤ a := (neg_le_neg (le_max_left |a| |c|)).trans (neg_abs_le a)
  have hc : c ≤ M := (le_abs_self c).trans (le_max_right _ _)
  have hstate : ∀ᶠ n in atTop,
      ContinuousOn (spectralTurningAiryState (r₀ n) (d n) (Real.sqrt (d n)) (q n)) (Icc a c) ∧
      ∀ t ∈ Icc a c, HasDerivAt
        (spectralTurningAiryState (r₀ n) (d n) (Real.sqrt (d n)) (q n))
        (spectralScalarField
          (spectralTurningCoefficient h (b n) (eta n) (omega n) (gamma n) (r₀ n) (d n) (-t))
          (spectralTurningAiryState (r₀ n) (d n) (Real.sqrt (d n)) (q n) t)) t := by
    filter_upwards [hdata,hq,hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hr₀.eventually (eventually_ge_atTop (max (R + M) M))] with n hn hqn hd1 hrn
    have hdn : 0 < d n := by
      apply lt_of_le_of_ne hn.2.1
      intro he
      have heq := hn.2.2.2.2.2
      rw [← he] at heq
      norm_num at heq
    refine ⟨(spectralTurningAiryState_continuous _ _ _ _ hqn.1).continuousOn,?_⟩
    intro t ht
    have htM : |t| ≤ M := abs_le.mpr ⟨ha.trans ht.1,ht.2.trans hc⟩
    have hprod : |d n*t| ≤ M := by
      rw [abs_mul,abs_of_nonneg hn.2.1]
      exact (mul_le_mul_of_nonneg_left htM hn.2.1).trans (by nlinarith)
    have hpoint : r₀ n - d n*t ∈ Icc R (2*r₀ n) := by
      have hleft := (le_max_left (R+M) M).trans hrn
      have hright := (le_max_right (R+M) M).trans hrn
      constructor <;> linarith [(abs_le.mp hprod).1,(abs_le.mp hprod).2]
    exact spectralTurningAiryState_hasDerivAt h (b n) (eta n) (omega n) (gamma n)
      (r₀ n) (d n) (Real.sqrt (d n)) t (Real.sqrt_pos.mpr hdn).ne'
      (Real.sq_sqrt hn.2.1) (q n) (hqn.2 _ hpoint)
  apply spectralScalar_uniform_dependence a c
    (fun n t => spectralTurningCoefficient h (b n) (eta n) (omega n)
      (gamma n) (r₀ n) (d n) (-t)) (fun t => -(t : ℂ))
    (fun n => spectralTurningAiryState (r₀ n) (d n) (Real.sqrt (d n)) (q n)) p
    (by fun_prop) hp.continuousOn (fun t ht => hpD t ht.1) hstate
    (spectralTurningAiryCoefficient_uniform_limit h b eta omega gamma r₀ d a c G hr₀ hdata)
  simpa only [hpa] using hinit

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningAiryHalfLineLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! One limiting Airy solution works on every fixed compact interval. Local
uniqueness makes the independently obtained interval limits agree. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurningAiry_halfLine_limit
    (h : ℝ) (b eta omega gamma r₀ d : ℕ → ℝ) (a R G : ℝ)
    (q : ℕ → ℝ → ℂ × ℂ) (x : ℂ × ℂ)
    (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ eta n ∧ |gamma n| ≤ G ∧
      homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n) = 0 ∧
      (r₀ n/8 + 2*(eta n+99/4)/(r₀ n)^3)*(d n)^3 = 1)
    (hq : ∀ᶠ n in atTop, Continuous (q n) ∧ ∀ r ∈ Icc R (2*r₀ n),
      HasDerivAt (q n) (spectralScalarField
        ((homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) r : ℂ) +
          Complex.I*(gamma n : ℂ)) (q n r)) r)
    (hinit : Tendsto (fun n =>
      spectralTurningAiryState (r₀ n) (d n) (Real.sqrt (d n)) (q n) a) atTop (𝓝 x)) :
    ∃ p : ℝ → ℂ × ℂ, Continuous p ∧ p a = x ∧
      (∀ t, a ≤ t → HasDerivAt p (spectralScalarField (-(t : ℂ)) (p t)) t) ∧
      ∀ c : ℝ, TendstoUniformlyOn
        (fun n => spectralTurningAiryState (r₀ n) (d n) (Real.sqrt (d n)) (q n))
        p atTop (Icc a c) := by
  obtain ⟨p,hp,hpa,hpD,_⟩ := spectralTurningAiry_cauchy_limit h b eta omega gamma r₀ d
    a a R G q x hr₀ hdata hq hinit
  refine ⟨p,hp,hpa,hpD,?_⟩
  intro c
  obtain ⟨u,hu,hua,huD,hlim⟩ := spectralTurningAiry_cauchy_limit h b eta omega gamma r₀ d
    a c R G q x hr₀ hdata hq hinit
  apply hlim.congr_right
  intro t ht
  apply spectralScalar_unique_right a t ht.1 (fun s => -(s : ℂ)) (by fun_prop)
    u p hu.continuousOn hp.continuousOn
  · exact fun s hs => huD s hs.1.le
  · exact fun s hs => hpD s hs.1.le
  · exact hua.trans hpa.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningScaledNorm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The turning-point scaling preserves the shell norm when its frequency
weight is scaled as well. -/

namespace DefocusingNLS

theorem spectralComplexSqrt_scaled_weight (d : ℝ) (hd : 0 ≤ d) (z : ℂ) :
    Real.sqrt d * Real.sqrt ‖Complex.sqrt z‖ =
      Real.sqrt (Real.sqrt ‖(d : ℂ)^2 * z‖) := by
  have hz : Real.sqrt ‖z‖ = ‖Complex.sqrt z‖ := by
    have hsq := spectralComplexSqrt_norm_sq z
    have hrt := Real.sq_sqrt (norm_nonneg z)
    nlinarith [Real.sqrt_nonneg ‖z‖,norm_nonneg (Complex.sqrt z)]
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd,
    Real.sqrt_mul (sq_nonneg d),Real.sqrt_sq hd,hz,Real.sqrt_mul hd]

theorem spectralShellNorm_scale (s k : ℝ) (hs : 0 < s) (hk : 0 < k) (u : ℂ × ℂ) :
    spectralShellNorm (s*k) (u.1/(s : ℂ),-(s : ℂ)*u.2) = spectralShellNorm k u := by
  simp only [spectralShellNorm,norm_div,norm_mul,norm_neg,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  field_simp

theorem spectralShellNorm_controls_norm (a b k : ℝ) (ha : 0 < a)
    (hak : a ≤ k) (hkb : k ≤ b) (u : ℂ × ℂ) :
    ‖u‖ ≤ max a⁻¹ b * spectralShellNorm k u := by
  have hk : 0 < k := ha.trans_le hak
  have hN := spectralShellNorm_nonneg k hk.le u
  have hf := spectralShellNorm_value k hk u
  have hs := spectralShellNorm_slope k hk u
  rw [Prod.norm_def]
  apply max_le
  · calc
      ‖u.1‖ ≤ spectralShellNorm k u / k := hf
      _ = k⁻¹ * spectralShellNorm k u := by ring
      _ ≤ a⁻¹ * spectralShellNorm k u :=
        mul_le_mul_of_nonneg_right (inv_anti₀ ha hak) hN
      _ ≤ max a⁻¹ b * spectralShellNorm k u :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hN
  · exact hs.trans (mul_le_mul_of_nonneg_right (hkb.trans (le_max_right _ _)) hN)

theorem spectralTurning_scaled_weight
    (h b eta omega gamma r₀ d xi : ℝ) (hd : 0 ≤ d) :
    Real.sqrt d * Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma (r₀+d*xi)‖ =
      Real.sqrt (Real.sqrt ‖spectralTurningCoefficient h b eta omega gamma r₀ d xi‖) := by
  simpa only [spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_one,
    one_mul,spectralTurningCoefficient,Complex.ofReal_pow] using
    spectralComplexSqrt_scaled_weight d hd
      ((homogeneousSpectralLocalizationFrequency h b eta omega (r₀+d*xi) : ℂ) +
        Complex.I*(gamma : ℂ))


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningWeightLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical WKB weight becomes the fixed Airy weight after rescaling. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_weight_tendsto
    (h : ℝ) (b eta omega gamma r₀ d : ℕ → ℝ) (M G : ℝ) (hM : 0 ≤ M)
    (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ eta n ∧ |gamma n| ≤ G ∧
      homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n) = 0 ∧
      (r₀ n/8 + 2*(eta n+99/4)/(r₀ n)^3)*(d n)^3 = 1) :
    Tendsto (fun n => Real.sqrt (d n) * Real.sqrt ‖spectralLiouvilleMomentum 1 h
      (b n) (eta n) (omega n) (gamma n) (r₀ n+d n*M)‖)
      atTop (𝓝 (Real.sqrt (Real.sqrt M))) := by
  have hu := (spectralTurningCoefficient_uniform_limit h b eta omega gamma r₀ d M G hM
    hr₀ hdata).tendsto_at (show M ∈ Icc (-M) M from ⟨by linarith,le_rfl⟩)
  have hk := (Real.continuous_sqrt.tendsto _).comp
    ((Real.continuous_sqrt.tendsto _).comp hu.norm)
  have hk' : Tendsto (fun n => Real.sqrt (Real.sqrt
      ‖spectralTurningCoefficient h (b n) (eta n) (omega n) (gamma n) (r₀ n) (d n) M‖))
      atTop (𝓝 (Real.sqrt (Real.sqrt M))) := by
    simpa only [Function.comp_def,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hM] using hk
  apply hk'.congr'
  filter_upwards [hdata] with n hn
  exact (spectralTurning_scaled_weight h (b n) (eta n) (omega n) (gamma n)
    (r₀ n) (d n) M hn.2.1).symm


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningDataBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A bounded physical outgoing norm gives bounded rescaled Cauchy data at
any fixed positive oscillatory cutoff. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_rescaled_data_bounded
    (h : ℝ) (b eta omega gamma r₀ d : ℕ → ℝ) (M G C : ℝ) (hM : 0 < M)
    (q : ℕ → ℝ → ℂ × ℂ) (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ eta n ∧ |gamma n| ≤ G ∧
      homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n) = 0 ∧
      (r₀ n/8 + 2*(eta n+99/4)/(r₀ n)^3)*(d n)^3 = 1)
    (hbound : ∀ᶠ n in atTop, spectralShellNorm
      (Real.sqrt ‖spectralLiouvilleMomentum 1 h (b n) (eta n) (omega n) (gamma n)
        (r₀ n+d n*M)‖) (q n (r₀ n+d n*M)) ≤ C) :
    ∃ B : ℝ, ∀ᶠ n in atTop,
      ‖spectralTurningAiryState (r₀ n) (d n) (Real.sqrt (d n)) (q n) (-M)‖ ≤ B := by
  let k₀ := Real.sqrt (Real.sqrt M)
  have hk₀ : 0 < k₀ := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hM)
  let k := fun n => Real.sqrt ‖spectralLiouvilleMomentum 1 h (b n) (eta n) (omega n)
    (gamma n) (r₀ n+d n*M)‖
  have hw := spectralTurning_weight_tendsto h b eta omega gamma r₀ d M G hM.le hr₀ hdata
  have hlow : k₀/2 < k₀ := by linarith
  have hupp : k₀ < 2*k₀ := by linarith
  refine ⟨max (k₀/2)⁻¹ (2*k₀)*C,?_⟩
  filter_upwards [hdata,hbound,hw.eventually (lt_mem_nhds hlow),
    hw.eventually (gt_mem_nhds hupp)] with n hn hb hl hu
  have hd : 0 < d n := by
    apply lt_of_le_of_ne hn.2.1
    intro he
    have hh := hn.2.2.2.2.2
    rw [← he] at hh
    norm_num at hh
  have hs : 0 < Real.sqrt (d n) := Real.sqrt_pos.mpr hd
  have hk : 0 < k n := by
    have hn0 : 0 ≤ k n := Real.sqrt_nonneg _
    change k₀/2 < Real.sqrt (d n)*k n at hl
    nlinarith
  have he : spectralShellNorm (Real.sqrt (d n)*k n)
      (spectralTurningAiryState (r₀ n) (d n) (Real.sqrt (d n)) (q n) (-M)) =
      spectralShellNorm (k n) (q n (r₀ n+d n*M)) := by
    simpa only [spectralTurningAiryState,spectralScalarReflect,spectralTurningState,
      zero_add,zero_sub,neg_neg,neg_mul] using
      spectralShellNorm_scale (Real.sqrt (d n)) (k n) hs hk (q n (r₀ n+d n*M))
  calc
    _ ≤ max (k₀/2)⁻¹ (2*k₀) * spectralShellNorm (Real.sqrt (d n)*k n)
        (spectralTurningAiryState (r₀ n) (d n) (Real.sqrt (d n)) (q n) (-M)) :=
      spectralShellNorm_controls_norm (k₀/2) (2*k₀) _ (half_pos hk₀) hl.le hu.le _
    _ = max (k₀/2)⁻¹ (2*k₀) * spectralShellNorm (k n) (q n (r₀ n+d n*M)) := by rw [he]
    _ ≤ max (k₀/2)⁻¹ (2*k₀)*C := mul_le_mul_of_nonneg_left hb (by positivity)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningAirySubsequence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compact rescaled outgoing data produce one limiting Airy solution and a
single subsequence on all fixed observation intervals. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurningAiry_subsequence
    (h : ℝ) (b eta omega gamma r₀ d : ℕ → ℝ) (M R G C : ℝ) (hM : 0 < M)
    (q : ℕ → ℝ → ℂ × ℂ) (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ eta n ∧ |gamma n| ≤ G ∧
      homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n) = 0 ∧
      (r₀ n/8 + 2*(eta n+99/4)/(r₀ n)^3)*(d n)^3 = 1)
    (hq : ∀ᶠ n in atTop, Continuous (q n) ∧ ∀ r ∈ Icc R (2*r₀ n),
      HasDerivAt (q n) (spectralScalarField
        ((homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) r : ℂ) +
          Complex.I*(gamma n : ℂ)) (q n r)) r)
    (hbound : ∀ᶠ n in atTop, spectralShellNorm
      (Real.sqrt ‖spectralLiouvilleMomentum 1 h (b n) (eta n) (omega n) (gamma n)
        (r₀ n+d n*M)‖) (q n (r₀ n+d n*M)) ≤ C) :
    ∃ (φ : ℕ → ℕ) (p : ℝ → ℂ × ℂ), StrictMono φ ∧ Continuous p ∧
      (∀ t, -M ≤ t → HasDerivAt p (spectralScalarField (-(t : ℂ)) (p t)) t) ∧
      ∀ c : ℝ, TendstoUniformlyOn
        (fun n => spectralTurningAiryState (r₀ (φ n)) (d (φ n))
          (Real.sqrt (d (φ n))) (q (φ n))) p atTop (Icc (-M) c) := by
  obtain ⟨B,hB⟩ := spectralTurning_rescaled_data_bounded h b eta omega gamma r₀ d M G C
    hM q hr₀ hdata hbound
  let v := fun n => spectralTurningAiryState (r₀ n) (d n) (Real.sqrt (d n)) (q n) (-M)
  have hmem : ∀ᶠ n in atTop, v n ∈ Metric.closedBall (0 : ℂ × ℂ) B := by
    filter_upwards [hB] with n hn
    simpa only [Metric.mem_closedBall,dist_zero_right] using hn
  obtain ⟨x,_,φ,hφ,hx⟩ := (isCompact_closedBall (0 : ℂ × ℂ) B).tendsto_subseq' hmem.frequently
  obtain ⟨p,hp,_,hpD,hlim⟩ := spectralTurningAiry_halfLine_limit h
    (fun n => b (φ n)) (fun n => eta (φ n)) (fun n => omega (φ n))
    (fun n => gamma (φ n)) (fun n => r₀ (φ n)) (fun n => d (φ n))
    (-M) R G (fun n => q (φ n)) x (hr₀.comp hφ.tendsto_atTop)
    (hφ.tendsto_atTop.eventually hdata) (hφ.tendsto_atTop.eventually hq) hx
  exact ⟨φ,p,hφ,hp,hpD,hlim⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningDerivativeBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Derivative bounds near and away from the unique Liouville turning point. -/

namespace DefocusingNLS

theorem spectralLiouvilleSlope_near (eta r₀ r : ℝ) (heta : 0≤eta)
    (hr₀ : 0 < r₀) (hr : r₀/2 ≤ r) (hr' : r≤2*r₀) :
    spectralLiouvilleSlope eta r₀/8≤ spectralLiouvilleSlope eta r ∧
      spectralLiouvilleSlope eta r≤8*spectralLiouvilleSlope eta r₀ := by
  have hrp : 0 < r := by linarith
  have hL : 0≤2*(eta+99/4) := by positivity
  have hl := pow_le_pow_left₀ (by positivity : 0 ≤ r₀/2) hr 3
  have hu := pow_le_pow_left₀ hrp.le hr' 3
  norm_num only [div_pow, mul_pow] at hl hu
  have h1 := div_le_div_of_nonneg_left hL (by positivity : 0 < r₀^3/8) hl
  have h2 := div_le_div_of_nonneg_left hL (by positivity : 0 < r^3) hu
  have he1 : 2*(eta+99/4)/(r₀^3/8)=8*(2*(eta+99/4)/r₀^3) := by ring
  have he2 : 2*(eta+99/4)/(8*r₀^3)=(2*(eta+99/4)/r₀^3)/8 := by ring
  rw [he1] at h1
  rw [he2] at h2
  dsimp only [spectralLiouvilleSlope]
  constructor <;> linarith

theorem spectralLiouvilleSecond_relative (eta r : ℝ) (heta : 0≤eta) (hr : 0 < r) :
    |spectralLiouvilleSecond eta r|≤(3/r)*spectralLiouvilleSlope eta r := by
  have hterm : 0≤6*(eta+99/4)/r^4 := by positivity
  have hnorm : |(1/8 : ℝ)-6*(eta+99/4)/r^4|≤|1/8|+|6*(eta+99/4)/r^4| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le (1/8 : ℝ) (6*(eta+99/4)/r^4)
  simp only [abs_of_nonneg hterm,abs_of_nonneg (by norm_num : (0 : ℝ)≤1/8)] at hnorm
  have he : (3/r)*spectralLiouvilleSlope eta r=3/8+6*(eta+99/4)/r^4 := by
    dsimp only [spectralLiouvilleSlope]
    field_simp [hr.ne']
    ring
  dsimp only [spectralLiouvilleSecond]
  rw [he]
  linarith

theorem spectralLiouvilleSecond_near (eta r₀ r : ℝ) (heta : 0≤eta)
    (hr₀ : 0 < r₀) (hr : r₀/2 ≤ r) :
    |spectralLiouvilleSecond eta r|≤(6/r₀)*spectralLiouvilleSlope eta r := by
  have hrp : 0 < r := by linarith
  have hs : 0≤ spectralLiouvilleSlope eta r := by dsimp only [spectralLiouvilleSlope] <;> positivity
  have hd : 3/r≤6/r₀ := (div_le_div_iff₀ hrp hr₀).mpr (by linarith)
  exact (spectralLiouvilleSecond_relative eta r heta hrp).trans (mul_le_mul_of_nonneg_right hd hs)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningFrequencyGrowth
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Linear control of the actual frequency on the fixed-size turning annulus. -/

open Set
namespace DefocusingNLS

theorem spectralTurningFrequency_growth (h b eta omega r₀ r : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hr : r₀ ≤ r) (hr' : r≤2*r₀)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    (spectralLiouvilleSlope eta r₀/8)*(r-r₀)≤
      homogeneousSpectralLocalizationFrequency h b eta omega r ∧
    homogeneousSpectralLocalizationFrequency h b eta omega r≤
      (8*spectralLiouvilleSlope eta r₀)*(r-r₀) := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega
  have hp (t : ℝ) (ht : t ∈ Icc r₀ r) : 0<t := hr₀.trans_le ht.1
  have hd (t : ℝ) (ht : t ∈ Icc r₀ r) :
      HasDerivAt F (spectralLiouvilleSlope eta t) t :=
    homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t (hp t ht)
  have hc : ContinuousOn F (Icc r₀ r) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ F (interior (Icc r₀ r)) :=
    fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hbounds (t : ℝ) (ht : t ∈ Icc r₀ r) :=
    spectralLiouvilleSlope_near eta r₀ t heta hr₀ (by linarith [ht.1]) (ht.2.trans hr')
  have hl := (convex_Icc r₀ r).mul_sub_le_image_sub_of_le_deriv hc hdiff
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact (hbounds t (interior_subset ht)).1)
    r₀ ⟨le_rfl,hr⟩ r ⟨hr,le_rfl⟩ hr
  have hu := (convex_Icc r₀ r).image_sub_le_mul_sub_of_deriv_le hc hdiff
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact (hbounds t (interior_subset ht)).2)
    r₀ ⟨le_rfl,hr⟩ r ⟨hr,le_rfl⟩ hr
  dsimp only [F] at hl hu
  rw [hz,sub_zero] at hl hu
  exact ⟨hl,hu⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningForbiddenGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Quantitative potential bounds on the forbidden side of the turning point. -/

open Set
namespace DefocusingNLS

theorem spectralTurning_forbidden_growth (h b eta omega r₀ r : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hr : r₀/2 ≤ r) (hr' : r ≤ r₀)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    (spectralLiouvilleSlope eta r₀/8)*(r₀-r)≤
      -homogeneousSpectralLocalizationFrequency h b eta omega r ∧
    -homogeneousSpectralLocalizationFrequency h b eta omega r≤
      (8*spectralLiouvilleSlope eta r₀)*(r₀-r) := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega
  have hp (t : ℝ) (ht : t ∈ Icc r r₀) : 0<t := by linarith [ht.1]
  have hd (t : ℝ) (ht : t ∈ Icc r r₀) :
      HasDerivAt F (spectralLiouvilleSlope eta t) t :=
    homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t (hp t ht)
  have hc : ContinuousOn F (Icc r r₀) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ F (interior (Icc r r₀)) :=
    fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hbounds (t : ℝ) (ht : t ∈ Icc r r₀) :=
    spectralLiouvilleSlope_near eta r₀ t heta hr₀ (hr.trans ht.1) (by linarith [ht.2])
  have hl := (convex_Icc r r₀).mul_sub_le_image_sub_of_le_deriv hc hdiff
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact (hbounds t (interior_subset ht)).1)
    r ⟨le_rfl,hr'⟩ r₀ ⟨hr',le_rfl⟩ hr'
  have hu := (convex_Icc r r₀).image_sub_le_mul_sub_of_deriv_le hc hdiff
    (fun t ht => by rw [(hd t (interior_subset ht)).deriv]; exact (hbounds t (interior_subset ht)).2)
    r ⟨le_rfl,hr'⟩ r₀ ⟨hr',le_rfl⟩ hr'
  dsimp only [F] at hl hu
  rw [hz,zero_sub] at hl hu
  exact ⟨hl,hu⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningDerivativeSmall
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The cutoff M ≥ 32 makes the momentum derivative small on both near-turning
outer intervals. No solution estimate is assumed. -/

namespace DefocusingNLS

theorem spectralWKB_scaled_slope_small (d M p g : ℝ)
    (hd : 0<d) (hp : 0<p) (hg : 0≤g) (hM : 32≤M)
    (hscale : g*d^3=1) (hlow : (g/8)*(M*d)≤p^2) :
    8*g≤p^3 := by
  have hm := mul_le_mul_of_nonneg_left hM (show 0≤g*d/8 by positivity)
  have hl : 4*g*d≤p^2 := by nlinarith
  have hpd2 : 4≤(p*d)^2 := by
    have hh := mul_le_mul_of_nonneg_right hl (sq_nonneg d)
    calc
      _ = 4*(g*d^3) := by rw [hscale]; norm_num
      _ ≤ p^2*d^2 := by nlinarith [hh]
      _ = (p*d)^2 := (mul_pow p d 2).symm
  have hpd : 2≤p*d := by nlinarith [mul_pos hp hd]
  have hcube := pow_le_pow_left₀ (by norm_num : (0 : ℝ)≤2) hpd 3
  calc
    _ ≤ g*(p*d)^3 := by nlinarith [mul_le_mul_of_nonneg_left hcube hg]
    _ = p^3*(g*d^3) := by ring
    _ = p^3 := by rw [hscale,mul_one]

theorem spectralTurning_near_derivative_small
    (sign h b eta omega gamma r₀ d M r : ℝ)
    (hs : sign^2=1) (heta : 0≤eta) (hr₀ : 0 < r₀) (hd : 0<d) (hM : 32≤M)
    (hr : r₀/2 ≤ r) (hr' : r≤2*r₀) (hdist : M*d≤|r-r₀|)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : spectralLiouvilleSlope eta r₀*d^3=1) :
    |spectralLiouvilleSlope eta r|≤
      2*‖spectralLiouvilleMomentum sign h b eta omega gamma r‖^3 := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega r
  let g := spectralLiouvilleSlope eta r₀
  let p := ‖spectralLiouvilleMomentum sign h b eta omega gamma r‖
  have hrp : 0 < r := by linarith
  have hg : 0<g := by dsimp only [g,spectralLiouvilleSlope] <;> positivity
  have hMd : 0<M*d := mul_pos (by linarith) hd
  have hlowF : (g/8)*(M*d)≤|F| := by
    rcases le_total r₀ r with hrr | hrr
    · have hh := (spectralTurningFrequency_growth h b eta omega r₀ r heta hr₀ hrr hr' hz).1
      have hdist' : M*d ≤ r-r₀ := by simpa only [abs_of_nonneg (sub_nonneg.2 hrr)] using hdist
      exact (mul_le_mul_of_nonneg_left hdist' (by positivity)).trans (hh.trans (le_abs_self _))
    · have hh := (spectralTurning_forbidden_growth h b eta omega r₀ r heta hr₀ hr hrr hz).1
      have hdist' : M*d ≤ r₀-r := by
        have he : |r-r₀|=r₀-r := by rw [abs_of_nonpos (sub_nonpos.2 hrr)]; ring
        simpa only [he] using hdist
      exact (mul_le_mul_of_nonneg_left hdist' (by positivity)).trans (hh.trans (neg_le_abs _))
  have hn : p^2=‖spectralWKBSquaredMomentum sign F gamma‖ := spectralComplexSqrt_norm_sq _
  have hlow : (g/8)*(M*d)≤p^2 := hlowF.trans (by
    rw [hn]
    exact spectralWKBSquaredMomentum_norm_lower sign F gamma hs)
  have hp : 0<p := by
    have hpos : 0<(g/8)*(M*d) := mul_pos (div_pos hg (by norm_num)) hMd
    have hn0 : 0≤p := norm_nonneg _
    nlinarith
  have hsmall := spectralWKB_scaled_slope_small d M p g hd hp hg.le hM hscale hlow
  have hgr : 0≤ spectralLiouvilleSlope eta r := by dsimp only [spectralLiouvilleSlope] <;> positivity
  have hnear := (spectralLiouvilleSlope_near eta r₀ r heta hr₀ hr hr').2
  rw [abs_of_nonneg hgr]
  exact hnear.trans (hsmall.trans (by nlinarith [pow_nonneg hp.le 3]))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningFarGeometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! On the far oscillatory side, the potential dominates its radial derivative. -/

namespace DefocusingNLS

theorem spectralTurning_far_geometry (h b eta omega r₀ r : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hr : 2*r₀ ≤ r)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    r^2/32≤homogeneousSpectralLocalizationFrequency h b eta omega r ∧
    spectralLiouvilleSlope eta r≤
      4*homogeneousSpectralLocalizationFrequency h b eta omega r/r := by
  have hrp : 0 < r := by linarith
  have hr2 : 0 < r^2 := sq_pos_of_pos hrp
  have hr02 : 0 < r₀^2 := sq_pos_of_pos hr₀
  have hsq : 4*r₀^2 ≤ r^2 := by nlinarith
  let L := eta+99/4
  have hL : 0≤L := by dsimp only [L] <;> positivity
  have hdiv : 4*L/r^2≤L/r₀^2 := by
    apply (div_le_div_iff₀ hr2 hr02).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsq hL]
  have hdiv' : 4*(L/r^2)≤L/r₀^2 := by simpa only [mul_div_assoc] using hdiv
  have hterm : 0≤L/r^2 := div_nonneg hL hr2.le
  have he : homogeneousSpectralLocalizationFrequency h b eta omega r=
      r^2/16-r₀^2/16+L/r₀^2-L/r^2 := by
    rw [spectralTurningFrequency_identity h b eta omega r₀ r hr₀.ne' hrp.ne' hz]
    dsimp only [L]
    field_simp
    ring
  constructor
  · rw [he]
    linarith only [hsq,hdiv',hterm,hr02]
  · apply (le_div_iff₀ hrp).mpr
    have hg : spectralLiouvilleSlope eta r*r=r^2/8+2*L/r^2 := by
      dsimp only [spectralLiouvilleSlope,L]
      field_simp [hrp.ne']
    rw [hg,he]
    simp only [mul_div_assoc]
    linarith only [hsq,hdiv',hterm,hr02]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningOuterDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual momentum satisfies the WKB small-derivative condition throughout
both outer intervals, with explicit cutoffs on the radius and Airy scale. -/

namespace DefocusingNLS

theorem spectralWKB_radial_slope_small (r p g : ℝ) (hr : 0 < r)
    (hprod : 2 ≤ r*p) (hbound : g≤4*p^2/r) : g≤2*p^3 := by
  apply hbound.trans
  apply (div_le_iff₀ hr).mpr
  have hh := mul_le_mul_of_nonneg_left hprod (show 0≤2*p^2 by positivity)
  nlinarith

theorem spectralTurning_positive_derivative_small
    (sign h b eta omega gamma r₀ d M r : ℝ)
    (hs : sign^2=1) (heta : 0≤eta) (hr₀ : 2 ≤ r₀) (hd : 0<d) (hM : 32≤M)
    (hr : r₀+M*d ≤ r)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : spectralLiouvilleSlope eta r₀*d^3=1) :
    |spectralLiouvilleSlope eta r|≤
      2*‖spectralLiouvilleMomentum sign h b eta omega gamma r‖^3 := by
  have hr₀p : 0 < r₀ := by linarith
  have hMd : 0<M*d := mul_pos (by linarith) hd
  have hrr : r₀ < r := by linarith
  by_cases hnear : r≤2*r₀
  · apply spectralTurning_near_derivative_small sign h b eta omega gamma r₀ d M r
      hs heta hr₀p hd hM (by linarith) hnear _ hz hscale
    rw [abs_of_pos (sub_pos.2 hrr)]
    linarith
  · let F := homogeneousSpectralLocalizationFrequency h b eta omega r
    let p := ‖spectralLiouvilleMomentum sign h b eta omega gamma r‖
    have hfar : 2*r₀ ≤ r := le_of_not_ge hnear
    have hrp : 0 < r := hr₀p.trans hrr
    obtain ⟨hFlo,hFg⟩ := spectralTurning_far_geometry h b eta omega r₀ r heta hr₀p hfar hz
    have hn : p^2=‖spectralWKBSquaredMomentum sign F gamma‖ := spectralComplexSqrt_norm_sq _
    have habs : |F|≤p^2 := by rw [hn]; exact spectralWKBSquaredMomentum_norm_lower sign F gamma hs
    have hFp : F≤p^2 := (le_abs_self F).trans habs
    have hp0 : 0≤p := norm_nonneg _
    have hpr : r/8≤p := by nlinarith
    have hprod : 2 ≤ r*p := by
      have hh := mul_le_mul_of_nonneg_left hpr hrp.le
      nlinarith
    have hgr : 0≤ spectralLiouvilleSlope eta r := by dsimp only [spectralLiouvilleSlope] <;> positivity
    rw [abs_of_nonneg hgr]
    exact spectralWKB_radial_slope_small r p _ hrp hprod
      (hFg.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hFp (by norm_num)) hrp.le))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningRemoteScale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The frequency at twice the turning radius controls the remote scale chosen
in the paper, uniformly in angular degree and imaginary spectral parameter. -/

namespace DefocusingNLS

theorem spectralTurning_remote_scale (ell : ℕ) (h b omega r₀ : ℝ)
    (hh : h^2=1) (hb : 0≤b) (hb1 : b≤1) (hr₀ : 0 < r₀)
    (hz : homogeneousSpectralLocalizationFrequency h b
      ((ell : ℝ)*(ell+10)) omega r₀=0) :
    max ((ell : ℝ)+1) omega≤
      4*homogeneousSpectralLocalizationFrequency h b ((ell : ℝ)*(ell+10)) omega (2*r₀) := by
  let L : ℝ := (ell : ℝ)*(ell+10)+99/4
  let A := r₀^2/16
  let H := L/r₀^2
  let K := A+H
  have hell : 0≤(ell : ℝ) := Nat.cast_nonneg ell
  have hL : 99/4≤L := by dsimp only [L] <;> nlinarith
  have hA : 0≤A := by dsimp only [A] <;> positivity
  have hH : 0≤H := by dsimp only [H] <;> positivity
  have hK : 0≤K := add_nonneg hA hH
  have hprod : A*H=L/16 := by dsimp only [A,H]; field_simp [hr₀.ne']
  have hK2 : L≤4*K^2 := by
    dsimp only [K]
    nlinarith [sq_nonneg (A-H)]
  have hK1 : 1≤K := by nlinarith
  have hLell : ((ell : ℝ)+1)^2≤L := by dsimp only [L] <;> nlinarith
  have hellK : (ell : ℝ)+1≤2*K := by nlinarith
  have hroot : A-H=h*omega-b := by
    dsimp only [A,H,L,homogeneousSpectralLocalizationFrequency] at *
    linarith only [hz]
  have homega : omega≤K+1 := by
    rcases sq_eq_one_iff.mp hh with he | he
    · rw [he,one_mul] at hroot
      dsimp only [K]
      linarith
    · rw [he,neg_one_mul] at hroot
      dsimp only [K]
      linarith
  have hSK : max ((ell : ℝ)+1) omega≤2*K := max_le hellK (by linarith)
  have hF : homogeneousSpectralLocalizationFrequency h b ((ell : ℝ)*(ell+10)) omega (2*r₀)=
      3*A+(3/4)*H := by
    rw [spectralTurningFrequency_identity h b ((ell : ℝ)*(ell+10)) omega r₀ (2*r₀)
      hr₀.ne' (mul_ne_zero (by norm_num) hr₀.ne') hz]
    dsimp only [A,H,L]
    field_simp
    ring
  rw [hF]
  dsimp only [K] at hSK
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBPhaseLowerBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A positive lower bound for momentum controls its phase integral. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_phase_of_lower (a b L : ℝ) (hab : a≤b) (hL : 0<L)
    (p : ℝ → ℝ) (hp : ContinuousOn p (Icc a b))
    (hbound : ∀ t ∈ Icc a b, L≤p t) :
    (∫ t in a..b, 1/p t)≤(b-a)/L := by
  have hp0 (t : ℝ) (ht : t ∈ Icc a b) : 0<p t := hL.trans_le (hbound t ht)
  have hi : IntervalIntegrable (fun t => 1/p t) volume a b :=
    (continuousOn_const.div hp (fun t ht => (hp0 t ht).ne')).intervalIntegrable_of_Icc hab
  calc
    _ ≤ ∫ _ in a..b, 1/L := intervalIntegral.integral_mono_on hab hi intervalIntegrable_const
      (fun t ht => by gcongr; exact hbound t ht)
    _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningFarPhase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform phase integrals on both far intervals. The oscillatory bound uses
exactly the remote scale 16 sqrt(max(ell+1,omega)) chosen in the paper. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_positive_far_phase (ell : ℕ) (h b omega r₀ E : ℝ)
    (hh : h^2=1) (hb : 0≤b) (hb1 : b≤1) (hr₀ : 0 < r₀) (hE : 2*r₀≤E)
    (hscale : E^2=256*max ((ell : ℝ)+1) omega)
    (hz : homogeneousSpectralLocalizationFrequency h b ((ell : ℝ)*(ell+10)) omega r₀=0) :
    (∫ t in (2*r₀)..E, 1/Real.sqrt
      (homogeneousSpectralLocalizationFrequency h b ((ell : ℝ)*(ell+10)) omega t))≤32 := by
  let F := homogeneousSpectralLocalizationFrequency h b ((ell : ℝ)*(ell+10)) omega
  let L := Real.sqrt (F (2*r₀))
  have heta : 0≤(ell : ℝ)*(ell+10) := by positivity
  have hFpos : 0<F (2*r₀) := by
    have hd := homogeneousSpectralLocalizationFrequency_strictMono h b _ omega heta
      hr₀ (show 0<2*r₀ by positivity) (show r₀<2*r₀ by linarith)
    simpa only [hz] using hd
  have hL : 0<L := Real.sqrt_pos.2 hFpos
  have hL2 : L^2=F (2*r₀) := Real.sq_sqrt hFpos.le
  have hS := spectralTurning_remote_scale ell h b omega r₀ hh hb hb1 hr₀ hz
  have hEr : E≤32*L := by
    have hE0 : 0≤E := by linarith
    nlinarith
  have hp : ContinuousOn (fun t => Real.sqrt (F t)) (Icc (2*r₀) E) := by
    apply Real.continuous_sqrt.comp_continuousOn
    intro t ht
    exact (homogeneousSpectralLocalizationFrequency_hasDerivAt h b _ omega t
      (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hbound (t : ℝ) (ht : t ∈ Icc (2*r₀) E) : L≤Real.sqrt (F t) := by
    apply Real.sqrt_le_sqrt
    exact (homogeneousSpectralLocalizationFrequency_strictMono h b _ omega heta).monotoneOn
      (by change 0<2*r₀; positivity) (by change 0<t; linarith [ht.1]) ht.1
  have hi := spectralWKB_phase_of_lower (2*r₀) E L hE hL _ hp hbound
  calc
    _ ≤ (E-2*r₀)/L := hi
    _ ≤ E/L := (div_le_div_iff_of_pos_right hL).2 (by linarith)
    _ ≤ 32 := (div_le_iff₀ hL).2 (by nlinarith)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningPotentialBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The frequency height on the fixed turning annulus is controlled by its
slope at the turning point. This bounds the near-turning phase integral. -/

namespace DefocusingNLS

theorem spectralTurning_potential_slope_bound (h b eta omega r₀ r : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hr : r₀/2 ≤ r) (hr' : r≤2*r₀)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    |homogeneousSpectralLocalizationFrequency h b eta omega r|≤
      64*(spectralLiouvilleSlope eta r₀)^2 := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega r
  let g := spectralLiouvilleSlope eta r₀
  have hg : 0<g := by dsimp only [g,spectralLiouvilleSlope] <;> positivity
  have hrp : 0 < r := by linarith
  have hbound : |F|≤8*g*r₀ := by
    rcases le_total r₀ r with hh | hh
    · obtain ⟨hl,hu⟩ := spectralTurningFrequency_growth h b eta omega r₀ r heta hr₀ hh hr' hz
      have hF : 0≤F := (mul_nonneg (div_nonneg hg.le (by norm_num)) (sub_nonneg.2 hh)).trans hl
      rw [abs_of_nonneg hF]
      exact hu.trans (mul_le_mul_of_nonneg_left (by linarith : r-r₀ ≤ r₀) (by positivity))
    · obtain ⟨hl,hu⟩ := spectralTurning_forbidden_growth h b eta omega r₀ r heta hr₀ hr hh hz
      have hF : F≤0 := by
        have hx : 0≤(g/8)*(r₀-r) := mul_nonneg (by positivity) (sub_nonneg.2 hh)
        linarith
      rw [abs_of_nonpos hF]
      exact hu.trans (mul_le_mul_of_nonneg_left (by linarith : r₀-r ≤ r₀) (by positivity))
  have hrg : r₀≤8*g := by
    have ht : 0≤2*(eta+99/4)/r₀^3 := by positivity
    dsimp only [g,spectralLiouvilleSlope]
    linarith
  exact hbound.trans (by nlinarith [mul_le_mul_of_nonneg_left hrg (show 0≤8*g by positivity)])

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningNearPhase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A uniform phase integral over either near-turning outer interval. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_near_phase (sign h b eta omega r₀ a c : ℝ)
    (hs : sign^2=1) (heta : 0≤eta) (hr₀ : 0 < r₀)
    (ha : r₀/2≤a) (hac : a ≤ c) (hc : c≤2*r₀)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hF : ∀ t ∈ Icc a c, 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega t) :
    (∫ t in a..c, 1/Real.sqrt (sign*homogeneousSpectralLocalizationFrequency h b eta omega t))≤256 := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega
  let g := spectralLiouvilleSlope eta r₀
  let p := fun t => Real.sqrt (sign*F t)
  have hg : 0<g := by dsimp only [g,spectralLiouvilleSlope] <;> positivity
  have ht0 (t : ℝ) (ht : t ∈ Icc a c) : 0<t := by linarith [ht.1]
  have hD (t : ℝ) (ht : t ∈ Icc a c) : HasDerivAt F (spectralLiouvilleSlope eta t) t :=
    homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t (ht0 t ht)
  have hFc : ContinuousOn F (Icc a c) := fun t ht => (hD t ht).continuousAt.continuousWithinAt
  have hp : ContinuousOn p (Icc a c) := Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hFc)
  have hp0 (t : ℝ) (ht : t ∈ Icc a c) : 0<p t := Real.sqrt_pos.2 (hF t ht)
  have hgc : ContinuousOn (spectralLiouvilleSlope eta) (Icc a c) := fun t ht =>
    (spectralLiouvilleSlope_hasDerivAt eta t (ht0 t ht)).continuousAt.continuousWithinAt
  have hbound (t : ℝ) (ht : t ∈ Icc a c) : p t≤8*g := by
    have hpot := spectralTurning_potential_slope_bound h b eta omega r₀ t heta hr₀
      (ha.trans ht.1) (ht.2.trans hc) hz
    have hsign : sign*F t≤|F t| := by
      rcases sq_eq_one_iff.mp hs with h | h
      · rw [h,one_mul]; exact le_abs_self _
      · rw [h,neg_one_mul]; exact neg_le_abs _
    have hp2 : (p t)^2=sign*F t := Real.sq_sqrt (hF t ht).le
    have hpn := (hp0 t ht).le
    nlinarith
  have hh := spectralWKB_phase_integral a c (g/8) (8*g) sign hac
    (div_pos hg (by norm_num)) hs p (spectralLiouvilleSlope eta) hp hgc hp0
    (fun t ht => (spectralLiouvilleSlope_near eta r₀ t heta hr₀
      (ha.trans ht.1) (ht.2.trans hc)).1)
    (hbound a ⟨le_rfl,hac⟩) (hbound c ⟨hac,le_rfl⟩)
    (fun t ht => ((hD t ⟨ht.1.le,ht.2.le⟩).const_mul sign).sqrt (hF t ⟨ht.1.le,ht.2.le⟩).ne')
  calc
    _ ≤ 4*(8*g)/(g/8) := hh
    _ = 256 := by field_simp [hg.ne'] <;> norm_num

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningOuterPhase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform real phase integrals on the complete outer intervals. -/

open Set MeasureTheory
namespace DefocusingNLS

private theorem phase_continuous (sign h b eta omega a c : ℝ) (ha : 0<a)
    (hF : ∀ t ∈ Icc a c, 0 < sign*homogeneousSpectralLocalizationFrequency h b eta omega t) :
    ContinuousOn (fun t => 1/Real.sqrt (sign*homogeneousSpectralLocalizationFrequency h b eta omega t))
      (Icc a c) := by
  have hFc : ContinuousOn (homogeneousSpectralLocalizationFrequency h b eta omega) (Icc a c) :=
    fun t ht => (homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t
      (ha.trans_le ht.1)).continuousAt.continuousWithinAt
  exact continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul hFc))
    (fun t ht => (Real.sqrt_pos.2 (hF t ht)).ne')

theorem spectralTurning_positive_outer_phase (ell : ℕ) (h b omega r₀ d M E : ℝ)
    (hh : h^2=1) (hb : 0≤b) (hb1 : b≤1) (hr₀ : 0 < r₀) (hd : 0<d) (hM : 0<M)
    (hMd : M*d ≤ r₀) (hE : 2*r₀≤E) (hscale : E^2=256*max ((ell : ℝ)+1) omega)
    (hz : homogeneousSpectralLocalizationFrequency h b ((ell : ℝ)*(ell+10)) omega r₀=0) :
    (∫ t in (r₀+M*d)..E, 1/Real.sqrt
      (homogeneousSpectralLocalizationFrequency h b ((ell : ℝ)*(ell+10)) omega t))≤288 := by
  let eta : ℝ := (ell : ℝ)*(ell+10)
  let a := r₀+M*d
  let f := fun t => 1/Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega t)
  have heta : 0≤eta := by dsimp only [eta] <;> positivity
  have ha : r₀<a := by dsimp only [a] <;> nlinarith
  have ha0 : 0<a := hr₀.trans ha
  have hac : a≤2*r₀ := by dsimp only [a] <;> linarith
  have hF (t : ℝ) (ht : t ∈ Icc a E) :
      0<homogeneousSpectralLocalizationFrequency h b eta omega t := by
    have hp := homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta
      hr₀ (ha0.trans_le ht.1) (ha.trans_le ht.1)
    simpa only [eta,hz] using hp
  have hf : ContinuousOn f (Icc a E) := by
    simpa only [one_mul] using phase_continuous 1 h b eta omega a E ha0
      (fun t ht => by simpa only [one_mul] using hF t ht)
  have hiL : IntervalIntegrable f volume a (2*r₀) := (hf.mono (Icc_subset_Icc le_rfl hE)).intervalIntegrable_of_Icc hac
  have hiR : IntervalIntegrable f volume (2*r₀) E := (hf.mono (Icc_subset_Icc hac le_rfl)).intervalIntegrable_of_Icc hE
  have hnear := spectralTurning_near_phase 1 h b eta omega r₀ a (2*r₀)
    (by norm_num) heta hr₀ (by linarith) hac le_rfl hz
    (fun t ht => by simpa only [one_mul] using hF t ⟨ht.1,ht.2.trans hE⟩)
  simp only [one_mul] at hnear
  have hfar := spectralTurning_positive_far_phase ell h b omega r₀ E hh hb hb1 hr₀ hE hscale hz
  calc
    _ = (∫ t in a..(2*r₀), f t)+(∫ t in (2*r₀)..E, f t) :=
      (intervalIntegral.integral_add_adjacent_intervals hiL hiR).symm
    _ ≤ 256+32 := add_le_add hnear hfar
    _ = 288 := by norm_num

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBResidualIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Integrated WKB error from exact momentum primitives. The constants only
use derivative bounds and the momentum at the near endpoint. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralWKB_residual_integral (a b A B : ℝ) (hab : a≤b)
    (hA : 0≤A) (hB : 0≤B) (p g e : ℝ → ℝ)
    (hp : ContinuousOn p (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (he : ContinuousOn e (Icc a b)) (hp0 : ∀ t ∈ Icc a b, 0<p t)
    (hg0 : ∀ t ∈ Icc a b, 0≤g t) (hgB : ∀ t ∈ Icc a b, g t≤B)
    (heA : ∀ t ∈ Icc a b, |e t|≤A*g t)
    (hD : ∀ t ∈ Ioo a b, HasDerivAt p (g t/(2*p t)) t) :
    (∫ t in a..b, (5/16 : ℝ)*(g t)^2/(p t)^5+|e t|/(4*(p t)^3))≤
      5*B/(24*(p a)^3)+A/(2*p a) := by
  have hpn (t : ℝ) (ht : t ∈ Icc a b) : p t≠0 := (hp0 t ht).ne'
  have hi3 : IntervalIntegrable (fun t => g t/(p t)^3) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (hg.div (hp.pow 3) (fun t ht => pow_ne_zero _ (hpn t ht)))
  have hi5 : IntervalIntegrable (fun t => g t/(p t)^5) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (hg.div (hp.pow 5) (fun t ht => pow_ne_zero _ (hpn t ht)))
  have hif : IntervalIntegrable
      (fun t => (5/16 : ℝ)*(g t)^2/(p t)^5+|e t|/(4*(p t)^3)) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab
      (((continuousOn_const.mul (hg.pow 2)).div (hp.pow 5)
        (fun t ht => pow_ne_zero _ (hpn t ht))).add
        (he.abs.div (continuousOn_const.mul (hp.pow 3))
          (fun t ht => mul_ne_zero (by norm_num) (pow_ne_zero _ (hpn t ht)))))
  have hbound : (∫ t in a..b, (5/16 : ℝ)*(g t)^2/(p t)^5+|e t|/(4*(p t)^3))≤
      (5*B/16)*(∫ t in a..b, g t/(p t)^5)+(A/4)*(∫ t in a..b, g t/(p t)^3) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi5.const_mul _) (hi3.const_mul _)]
    apply intervalIntegral.integral_mono_on hab hif
      ((hi5.const_mul _).add (hi3.const_mul _))
    intro t ht
    have hp5 : 0≤(p t)^5 := (pow_pos (hp0 t ht) _).le
    have hp3 : 0≤(p t)^3 := (pow_pos (hp0 t ht) _).le
    have hb : (g t)^2≤B*g t := by nlinarith [hg0 t ht,hgB t ht]
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ)≤5/16)) hp5
    have h2 := div_le_div_of_nonneg_right (heA t ht)
      (mul_nonneg (by norm_num : (0 : ℝ)≤4) hp3)
    convert add_le_add h1 h2 using 1
    all_goals try with_reducible_and_instances rfl
    ring
  rw [spectralWKB_integral_fifth a b hab p g hp hg hp0 hD,
    spectralWKB_integral_cube a b hab p g hp hg hp0 hD] at hbound
  have hpa : 0<p a := hp0 a ⟨le_rfl,hab⟩
  have hpb : 0<p b := hp0 b ⟨hab,le_rfl⟩
  have h3 : 0≤2/(3*(p b)^3) := by positivity
  have h1 : 0≤2/p b := by positivity
  have hdrop3 := mul_nonneg (show 0≤5*B/16 by positivity) h3
  have hdrop1 := mul_nonneg (show 0≤A/4 by positivity) h1
  calc
    _ ≤ (5*B/16)*(2/(3*(p a)^3)-2/(3*(p b)^3))+(A/4)*(2/p a-2/p b) := hbound
    _ ≤ (5*B/16)*(2/(3*(p a)^3))+(A/4)*(2/p a) := by nlinarith
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningPositiveIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The near-turning oscillatory WKB error for the actual Liouville potential. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_positive_integral (h b eta omega r₀ a c : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (ha : r₀<a) (hac : a ≤ c) (hc : c≤2*r₀)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    (∫ t in a..c, (5/16 : ℝ)*(spectralLiouvilleSlope eta t)^2/
        (Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega t))^5+
      |spectralLiouvilleSecond eta t|/
        (4*(Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega t))^3))≤
      5*(8*spectralLiouvilleSlope eta r₀)/
        (24*(Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega a))^3)+
      (6/r₀)/(2*Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega a)) := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega
  have ht0 (t : ℝ) (ht : t ∈ Icc a c) : 0<t := hr₀.trans (ha.trans_le ht.1)
  have hF0 (t : ℝ) (ht : t ∈ Icc a c) : 0<F t := by
    have hh := homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta
      hr₀ (ht0 t ht) (ha.trans_le ht.1)
    simpa only [hz] using hh
  have hFD (t : ℝ) (ht : t ∈ Icc a c) : HasDerivAt F (spectralLiouvilleSlope eta t) t :=
    homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t (ht0 t ht)
  have hFc : ContinuousOn F (Icc a c) := fun t ht => (hFD t ht).continuousAt.continuousWithinAt
  have hgc : ContinuousOn (spectralLiouvilleSlope eta) (Icc a c) :=
    fun t ht => (spectralLiouvilleSlope_hasDerivAt eta t (ht0 t ht)).continuousAt.continuousWithinAt
  have hec : ContinuousOn (spectralLiouvilleSecond eta) (Icc a c) := by
    apply continuousOn_const.sub
    apply continuousOn_const.div (continuousOn_id.pow 4)
    exact fun t ht => pow_ne_zero _ (ht0 t ht).ne'
  have hB : 0≤8*spectralLiouvilleSlope eta r₀ := by
    dsimp only [spectralLiouvilleSlope]
    positivity
  exact spectralWKB_residual_integral a c (6/r₀) (8*spectralLiouvilleSlope eta r₀) hac
    (by positivity) hB (fun t => Real.sqrt (F t)) (spectralLiouvilleSlope eta)
    (spectralLiouvilleSecond eta) (Real.continuous_sqrt.comp_continuousOn hFc) hgc hec
    (fun t ht => Real.sqrt_pos.2 (hF0 t ht))
    (fun t ht => by dsimp only [spectralLiouvilleSlope]; have := ht0 t ht; positivity)
    (fun t ht => (spectralLiouvilleSlope_near eta r₀ t heta hr₀
      (by linarith [ht.1]) (ht.2.trans hc)).2)
    (fun t ht => spectralLiouvilleSecond_near eta r₀ t heta hr₀ (by linarith [ht.1]))
    (fun t ht => (hFD t ⟨ht.1.le,ht.2.le⟩).sqrt (hF0 t ⟨ht.1.le,ht.2.le⟩).ne')

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningPositiveScale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A parameter-uniform near-turning error. The first term decays with the
fixed Airy cutoff and the second vanishes as the turning scale shrinks. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_positive_scaled_integral (h b eta omega r₀ d M c : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hd : 0<d) (hM : 0<M)
    (hac : r₀+M*d ≤ c) (hc : c≤2*r₀)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : spectralLiouvilleSlope eta r₀*d^3=1) :
    (∫ t in (r₀+M*d)..c, (5/16 : ℝ)*(spectralLiouvilleSlope eta t)^2/
        (Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega t))^5+
      |spectralLiouvilleSecond eta t|/
        (4*(Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega t))^3))≤
      5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8)) := by
  let a := r₀+M*d
  let p := Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega a)
  let s := Real.sqrt (M/8)
  let g := spectralLiouvilleSlope eta r₀
  have ha : r₀<a := by dsimp only [a] <;> nlinarith
  have har : a≤2*r₀ := hac.trans hc
  have hg : 0<g := by dsimp only [g,spectralLiouvilleSlope] <;> positivity
  have hgs : g*d^3=1 := hscale
  have hlow := (spectralTurningFrequency_growth h b eta omega r₀ a heta hr₀ ha.le har hz).1
  have hF : 0<homogeneousSpectralLocalizationFrequency h b eta omega a :=
    lt_of_lt_of_le (mul_pos (div_pos hg (by norm_num)) (sub_pos.2 ha)) hlow
  have hp : 0<p := Real.sqrt_pos.2 hF
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hpsq : p^2=homogeneousSpectralLocalizationFrequency h b eta omega a := Real.sq_sqrt hF.le
  have hprod : s≤p*d := by
    apply Real.sqrt_le_iff.2
    refine ⟨mul_nonneg hp.le hd.le,?_⟩
    have hl := mul_le_mul_of_nonneg_right hlow (sq_nonneg d)
    have he : (g/8*(a-r₀))*d^2=M/8 := by
      dsimp only [a]
      calc
        _ = M/8*(g*d^3) := by ring
        _ = M/8 := by rw [hgs,mul_one]
    change (g/8*(a-r₀))*d^2≤_ at hl
    rw [he] at hl
    simpa only [mul_pow,hpsq] using hl
  have hcube := pow_le_pow_left₀ hs.le hprod 3
  have hgp : g*s^3≤p^3 := by
    calc
      _ ≤ g*(p*d)^3 := mul_le_mul_of_nonneg_left hcube hg.le
      _ = p^3*(g*d^3) := by ring
      _ = p^3 := by rw [hgs,mul_one]
  have h1 : g/p^3≤1/s^3 := (div_le_div_iff₀ (pow_pos hp 3) (pow_pos hs 3)).mpr (by simpa using hgp)
  have h2 : 1/p≤d/s := (div_le_div_iff₀ hp hs).mpr (by simpa only [one_mul,mul_comm d p] using hprod)
  have hb := spectralTurning_positive_integral h b eta omega r₀ a c heta hr₀ ha hac hc hz
  calc
    _ ≤ 5*(8*g)/(24*p^3)+(6/r₀)/(2*p) := hb
    _ = (5/3)*(g/p^3)+(3/r₀)*(1/p) := by ring
    _ ≤ (5/3)*(1/s^3)+(3/r₀)*(d/s) := add_le_add
      (mul_le_mul_of_nonneg_left h1 (by norm_num))
      (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = _ := by dsimp only [s] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningComplexIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual complex residual has the same parameter-uniform near-turn bound. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_complex_scaled_integral (h b eta omega gamma r₀ d M c : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hd : 0<d) (hM : 0<M)
    (hac : r₀+M*d ≤ c) (hc : c≤2*r₀)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : spectralLiouvilleSlope eta r₀*d^3=1) :
    (∫ t in (r₀+M*d)..c,
      ‖spectralLiouvilleResidual 1 h b eta omega gamma t‖/
        ‖spectralLiouvilleMomentum 1 h b eta omega gamma t‖)≤
      5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8)) := by
  let a := r₀+M*d
  let F := homogeneousSpectralLocalizationFrequency h b eta omega
  have ha : r₀<a := by dsimp only [a] <;> nlinarith
  have ha0 : 0<a := hr₀.trans ha
  have ht0 (t : ℝ) (ht : t ∈ Icc a c) : 0<t := ha0.trans_le ht.1
  have hF0 (t : ℝ) (ht : t ∈ Icc a c) : 0<F t := by
    have hh := homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta
      hr₀ (ht0 t ht) (ha.trans_le ht.1)
    simpa only [hz] using hh
  have hFc : ContinuousOn F (Icc a c) := fun t ht =>
    (homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t
      (ht0 t ht)).continuousAt.continuousWithinAt
  have hp : ContinuousOn (fun t => Real.sqrt (F t)) (Icc a c) :=
    Real.continuous_sqrt.comp_continuousOn hFc
  have hpn (t : ℝ) (ht : t ∈ Icc a c) : Real.sqrt (F t)≠0 :=
    (Real.sqrt_pos.2 (hF0 t ht)).ne'
  have hg : ContinuousOn (spectralLiouvilleSlope eta) (Icc a c) := fun t ht =>
    (spectralLiouvilleSlope_hasDerivAt eta t (ht0 t ht)).continuousAt.continuousWithinAt
  have he : ContinuousOn (spectralLiouvilleSecond eta) (Icc a c) := by
    apply continuousOn_const.sub
    apply continuousOn_const.div (continuousOn_id.pow 4)
    exact fun t ht => pow_ne_zero _ (ht0 t ht).ne'
  have hreal : ContinuousOn (fun t => (5/16 : ℝ)*(spectralLiouvilleSlope eta t)^2/
      (Real.sqrt (F t))^5+|spectralLiouvilleSecond eta t|/(4*(Real.sqrt (F t))^3))
      (Icc a c) := ((continuousOn_const.mul (hg.pow 2)).div (hp.pow 5)
    (fun t ht => pow_ne_zero _ (hpn t ht))).add
    (he.abs.div (continuousOn_const.mul (hp.pow 3))
      (fun t ht => mul_ne_zero (by norm_num) (pow_ne_zero _ (hpn t ht))))
  have hcomplex := (spectralLiouvilleResidual_continuousOn 1 h b eta omega gamma a c
    (by norm_num) ha0 (fun t ht => by simpa only [one_mul] using hF0 t ht)).2
  have hle := intervalIntegral.integral_mono_on (μ := volume) hac
    (hcomplex.intervalIntegrable_of_Icc hac) (hreal.intervalIntegrable_of_Icc hac)
    (fun t ht => by
      have hh := spectralLiouville_weighted_residual_le 1 h b eta omega gamma t
        (by norm_num) (hF0 t ht).ne'
      have hFt : 0<homogeneousSpectralLocalizationFrequency h b eta omega t := hF0 t ht
      simpa only [abs_of_pos hFt] using hh)
  exact hle.trans (spectralTurning_positive_scaled_integral h b eta omega r₀ d M c
    heta hr₀ hd hM hac hc hz hscale)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWKBFarBound
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Radial symbol bounds imply an integrable inverse-cubic residual. -/

namespace DefocusingNLS

theorem spectralWKB_radial_bound (r p g e : ℝ) (hr : 0 < r) (hp : 0<p)
    (hg : 0≤g) (hgp : g≤4*p^2/r) (he : |e|≤(3/r)*g) :
    (5/16 : ℝ)*g^2/p^5+|e|/(4*p^3)≤8/(r^2*p) := by
  have hge : |e|≤(3/r)*(4*p^2/r) :=
    he.trans (mul_le_mul_of_nonneg_left hgp (by positivity))
  have hsq := pow_le_pow_left₀ hg hgp 2
  calc
    _ ≤ (5/16 : ℝ)*(4*p^2/r)^2/p^5+((3/r)*(4*p^2/r))/(4*p^3) := by
      exact add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num))
          (by positivity))
        (div_le_div_of_nonneg_right hge (by positivity))
    _ = 8/(r^2*p) := by field_simp [hr.ne',hp.ne'] <;> ring

theorem spectralWKB_far_bound (r p g e : ℝ) (hr : 0 < r) (hp : 0<p)
    (hpr : r/8≤p) (hg : 0≤g) (hgp : g≤4*p^2/r) (he : |e|≤(3/r)*g) :
    (5/16 : ℝ)*g^2/p^5+|e|/(4*p^3)≤64/r^3 := by
  calc
    _ ≤ 8/(r^2*p) := spectralWKB_radial_bound r p g e hr hp hg hgp he
    _ ≤ 8/(r^2*(r/8)) := by gcongr
    _ = 64/r^3 := by field_simp [hr.ne',hp.ne'] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningFarIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual complex WKB residual is integrable past twice the turning radius. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_far_residual (h b eta omega gamma r₀ r : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hr : 2*r₀ ≤ r)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    ‖spectralLiouvilleResidual 1 h b eta omega gamma r‖/
      ‖spectralLiouvilleMomentum 1 h b eta omega gamma r‖≤64/r^3 := by
  let F := homogeneousSpectralLocalizationFrequency h b eta omega r
  let p := Real.sqrt F
  have hrp : 0 < r := by linarith
  obtain ⟨hFlo,hFg⟩ := spectralTurning_far_geometry h b eta omega r₀ r heta hr₀ hr hz
  have hF : 0<F := lt_of_lt_of_le (by positivity : 0 < r^2/32) hFlo
  have hp : 0<p := Real.sqrt_pos.2 hF
  have hpsq : p^2=F := Real.sq_sqrt hF.le
  have hpr : r/8≤p := by nlinarith
  have hg : 0≤ spectralLiouvilleSlope eta r := by dsimp only [spectralLiouvilleSlope] <;> positivity
  have hgp : spectralLiouvilleSlope eta r≤4*p^2/r := by simpa only [hpsq] using hFg
  have hbound := spectralLiouville_weighted_residual_le 1 h b eta omega gamma r
    (by norm_num) hF.ne'
  have hFt : 0<homogeneousSpectralLocalizationFrequency h b eta omega r := hF
  rw [abs_of_pos hFt] at hbound
  exact hbound.trans (spectralWKB_far_bound r p (spectralLiouvilleSlope eta r)
    (spectralLiouvilleSecond eta r) hrp hp hpr hg hgp
    (spectralLiouvilleSecond_relative eta r heta hrp))

theorem spectralTurning_far_integral (h b eta omega gamma r₀ a c : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (ha : 2*r₀≤a) (hac : a ≤ c)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0) :
    (∫ t in a..c, ‖spectralLiouvilleResidual 1 h b eta omega gamma t‖/
      ‖spectralLiouvilleMomentum 1 h b eta omega gamma t‖)≤32/a^2 := by
  have ha0 : 0<a := by linarith
  have hF (t : ℝ) (ht : t ∈ Icc a c) :
      0<1*homogeneousSpectralLocalizationFrequency h b eta omega t := by
    have hr : 2*r₀≤t := ha.trans ht.1
    have hFlo := (spectralTurning_far_geometry h b eta omega r₀ t heta hr₀ hr hz).1
    have ht0 : 0<t := ha0.trans_le ht.1
    have hh : 0<t^2/32 := by positivity
    simpa only [one_mul] using hh.trans_le hFlo
  exact spectral_inverse_cube_bound a c ha0 hac _
    (spectralLiouvilleResidual_continuousOn 1 h b eta omega gamma a c
      (by norm_num) ha0 hF).2
    (fun t ht => spectralTurning_far_residual h b eta omega gamma r₀ t heta hr₀
      (ha.trans ht.1) hz)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningOuterPositive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Integrated residual on the entire oscillatory side of a turning point. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_outer_positive_error (h b eta omega gamma r₀ d M E : ℝ)
    (heta : 0≤eta) (hr₀ : 0 < r₀) (hd : 0<d) (hM : 0<M)
    (hMd : M*d ≤ r₀) (hE : 2*r₀≤E)
    (hz : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0)
    (hscale : spectralLiouvilleSlope eta r₀*d^3=1) :
    (∫ t in (r₀+M*d)..E,
      ‖spectralLiouvilleResidual 1 h b eta omega gamma t‖/
        ‖spectralLiouvilleMomentum 1 h b eta omega gamma t‖)≤
      5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8))+8/r₀^2 := by
  let a := r₀+M*d
  let f := fun t => ‖spectralLiouvilleResidual 1 h b eta omega gamma t‖/
    ‖spectralLiouvilleMomentum 1 h b eta omega gamma t‖
  have ha : r₀<a := by dsimp only [a] <;> nlinarith
  have ha0 : 0<a := hr₀.trans ha
  have hac : a≤2*r₀ := by dsimp only [a] <;> linarith
  have hFE (t : ℝ) (ht : t ∈ Icc a E) :
      0<1*homogeneousSpectralLocalizationFrequency h b eta omega t := by
    have hh := homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta
      hr₀ (ha0.trans_le ht.1) (ha.trans_le ht.1)
    simpa only [hz,one_mul] using hh
  have hf : ContinuousOn f (Icc a E) :=
    (spectralLiouvilleResidual_continuousOn 1 h b eta omega gamma a E
      (by norm_num) ha0 hFE).2
  have hiL : IntervalIntegrable f volume a (2*r₀) :=
    (hf.mono (Icc_subset_Icc le_rfl hE)).intervalIntegrable_of_Icc hac
  have hiR : IntervalIntegrable f volume (2*r₀) E :=
    (hf.mono (Icc_subset_Icc hac le_rfl)).intervalIntegrable_of_Icc hE
  have hnear := spectralTurning_complex_scaled_integral h b eta omega gamma r₀ d M (2*r₀)
    heta hr₀ hd hM hac le_rfl hz hscale
  have hfar := spectralTurning_far_integral h b eta omega gamma r₀ (2*r₀) E
    heta hr₀ le_rfl hE hz
  calc
    _ = (∫ t in a..(2*r₀), f t)+(∫ t in (2*r₀)..E, f t) :=
      (intervalIntegral.integral_add_adjacent_intervals hiL hiR).symm
    _ ≤ (5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8)))+32/(2*r₀)^2 :=
      add_le_add hnear hfar
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningPositiveTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform transfer for an actual solution on the whole oscillatory outer
interval. All WKB error and orientation assumptions are discharged. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_positive_endpoint_transfer
    (ell : ℕ) (h b omega gamma r₀ d M E : ℝ)
    (hh : h^2=1) (hb : 0≤b) (hb1 : b≤1) (hr₀ : 2 ≤ r₀) (hd : 0<d) (hM : 32≤M)
    (hMd : M*d ≤ r₀) (hE : 2*r₀≤E) (hEscale : E^2=256*max ((ell : ℝ)+1) omega)
    (hz : homogeneousSpectralLocalizationFrequency h b ((ell : ℝ)*(ell+10)) omega r₀=0)
    (hscale : spectralLiouvilleSlope ((ell : ℝ)*(ell+10)) r₀*d^3=1)
    (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc (r₀+M*d) E))
    (hODE : ∀ t ∈ Ioo (r₀+M*d) E, HasDerivAt q
      (spectralScalarField ((homogeneousSpectralLocalizationFrequency h b
        ((ell : ℝ)*(ell+10)) omega t : ℂ)+Complex.I*(gamma : ℂ)) (q t)) t) :
    spectralShellNorm (Real.sqrt ‖spectralLiouvilleMomentum 1 h b
      ((ell : ℝ)*(ell+10)) omega gamma E‖) (q E)≤
      (25/4 : ℝ)*spectralShellNorm (Real.sqrt ‖spectralLiouvilleMomentum 1 h b
        ((ell : ℝ)*(ell+10)) omega gamma (r₀+M*d)‖) (q (r₀+M*d))*
      Real.exp (|gamma| *288+(25/4)*(5/(3*(Real.sqrt (M/8))^3)+
        3*d/(r₀*Real.sqrt (M/8))+8/r₀^2)) := by
  let eta : ℝ := (ell : ℝ)*(ell+10)
  let a := r₀+M*d
  have heta : 0≤eta := by dsimp only [eta] <;> positivity
  have hr₀p : 0 < r₀ := by linarith
  have hMp : 0<M := by linarith
  have ha : r₀<a := by dsimp only [a] <;> nlinarith
  have ha0 : 0<a := hr₀p.trans ha
  have haE : a≤E := by dsimp only [a] <;> linarith
  have hF (t : ℝ) (ht : t ∈ Icc a E) :
      0<1*homogeneousSpectralLocalizationFrequency h b eta omega t := by
    have hf := homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta
      hr₀p (ha0.trans_le ht.1) (ha.trans_le ht.1)
    simpa only [eta,hz,one_mul] using hf
  obtain ⟨chi,hchi,hchi2,hphase⟩ := spectralLiouville_orientation 1 h b eta omega gamma a E
    (by norm_num) (fun t ht => hF t ⟨ht.1.le,ht.2.le⟩)
  have hchiRe : chi.re=0 := by
    have hc2 : chi^2=Complex.I^2 := by simpa only [Complex.ofReal_one,mul_one,Complex.I_sq] using hchi2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hc2 with hc | hc
    · simp only [hc,Complex.I_re]
    · simp only [hc,Complex.neg_re,Complex.I_re,neg_zero]
  have ht := spectralLiouville_endpoint_bound 1 h b eta omega gamma a E 288
    (5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8))+8/r₀^2)
    (by norm_num) ha0 haE chi hchi hchi2 hF
    (fun t ht => spectralTurning_positive_derivative_small 1 h b eta omega gamma r₀ d M t
      (by norm_num) heta hr₀ hd hM ht.1 hz hscale) hphase
    (by
      simpa only [one_mul] using
        spectralTurning_positive_outer_phase ell h b omega r₀ d M E
          hh hb hb1 hr₀p hd hMp hMd hE hEscale hz)
    (spectralTurning_outer_positive_error h b eta omega gamma r₀ d M E
      heta hr₀p hd hMp hMd hE hz hscale) q hq hODE
  simpa only [hchiRe,zero_mul,zero_add] using ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningPositiveReverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A uniform reverse bound for actual outgoing scalar data in the oscillatory
outer interval, obtained from the proved forward estimate by Wronskian duality. -/

open Set
namespace DefocusingNLS

theorem spectralTurning_positive_reverse_transfer
    (ell : ℕ) (h b omega gamma r₀ d M E : ℝ)
    (hh : h^2=1) (hb : 0≤b) (hb1 : b≤1) (hr₀ : 2 ≤ r₀) (hd : 0<d) (hM : 32≤M)
    (hMd : M*d ≤ r₀) (hE : 2*r₀≤E) (hEscale : E^2=256*max ((ell : ℝ)+1) omega)
    (hz : homogeneousSpectralLocalizationFrequency h b ((ell : ℝ)*(ell+10)) omega r₀=0)
    (hscale : spectralLiouvilleSlope ((ell : ℝ)*(ell+10)) r₀*d^3=1)
    (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc (r₀+M*d) E))
    (hODE : ∀ t ∈ Ioo (r₀+M*d) E, HasDerivAt q
      (spectralScalarField ((homogeneousSpectralLocalizationFrequency h b
        ((ell : ℝ)*(ell+10)) omega t : ℂ)+Complex.I*(gamma : ℂ)) (q t)) t) :
    spectralShellNorm (Real.sqrt ‖spectralLiouvilleMomentum 1 h b
      ((ell : ℝ)*(ell+10)) omega gamma (r₀+M*d)‖) (q (r₀+M*d))≤
      ((25/2 : ℝ)*Real.exp (|gamma| * 288+(25/4)*(5/(3*(Real.sqrt (M/8))^3)+
        3*d/(r₀*Real.sqrt (M/8))+8/r₀^2)))*
      spectralShellNorm (Real.sqrt ‖spectralLiouvilleMomentum 1 h b
        ((ell : ℝ)*(ell+10)) omega gamma E‖) (q E) := by
  let eta : ℝ := (ell : ℝ)*(ell+10)
  let a := r₀+M*d
  let V := fun t => (homogeneousSpectralLocalizationFrequency h b eta omega t : ℂ)+Complex.I*(gamma : ℂ)
  let k := fun t => Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma t‖
  let C := (25/4 : ℝ)*Real.exp (|gamma| * 288+(25/4)*(5/(3*(Real.sqrt (M/8))^3)+
    3*d/(r₀*Real.sqrt (M/8))+8/r₀^2))
  have heta : 0≤eta := by dsimp only [eta] <;> positivity
  have hr₀p : 0 < r₀ := by linarith
  have ha : r₀<a := by dsimp only [a] <;> nlinarith
  have ha0 : 0<a := hr₀p.trans ha
  have haE : a≤E := by dsimp only [a] <;> linarith
  have hkp (t : ℝ) (ht : t ∈ Icc a E) : 0<k t := by
    apply spectralLiouville_norm_weight_pos 1 h b eta omega gamma t (by norm_num)
    have hh' := homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta
      hr₀p (ha0.trans_le ht.1) (ha.trans_le ht.1)
    have hz' : homogeneousSpectralLocalizationFrequency h b eta omega r₀=0 := hz
    rw [hz'] at hh'
    exact hh'.ne'
  have hV : ContinuousOn V (Icc a E) := by
    apply ContinuousOn.add _ continuousOn_const
    apply Complex.continuous_ofReal.comp_continuousOn
    intro t ht
    exact (homogeneousSpectralLocalizationFrequency_hasDerivAt h b eta omega t
      (ha0.trans_le ht.1)).continuousAt.continuousWithinAt
  have hfwd (u : ℝ → ℂ × ℂ) (hu : ContinuousOn u (Icc a E))
      (huD : ∀ t ∈ Ioo a E, HasDerivAt u (spectralScalarField (V t) (u t)) t) :
      spectralShellNorm (k E) (u E)≤C*spectralShellNorm (k a) (u a) := by
    have ht := spectralTurning_positive_endpoint_transfer ell h b omega gamma r₀ d M E
      hh hb hb1 hr₀ hd hM hMd hE hEscale hz hscale u hu huD
    convert ht using 1
    all_goals try with_reducible_and_instances rfl
    dsimp only [C]
    ring
  have ht := spectralScalar_reverse_transfer a E (k a) (k E) C haE
    (hkp a ⟨le_rfl,haE⟩) (hkp E ⟨haE,le_rfl⟩) V hV hfwd q hq hODE
  calc
    _ ≤ (2*C)*spectralShellNorm (k E) (q E) := ht
    _ = _ := by dsimp only [C,k,eta] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningOutgoingBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Construct the normalized outgoing scalar solution on the full comparison
interval and bound its Cauchy data just to the right of the turning point. -/

open Set
namespace DefocusingNLS

theorem spectralTurning_outgoing_comparison_bound
    (ell : ℕ) (h b omega gamma r₀ d M R E : ℝ)
    (hh : h^2=1) (hb : 0≤b) (hb1 : b≤1) (hr₀ : 16 ≤ r₀) (hd : 0<d) (hM : 32≤M)
    (hR : 0<R) (hRhalf : R ≤ r₀/2) (hMd : M*d ≤ r₀/2)
    (hE : 2*r₀≤E) (hEscale : E^2=256*max ((ell : ℝ)+1) omega) (hgamma : |gamma|≤8)
    (hz : homogeneousSpectralLocalizationFrequency h b ((ell : ℝ)*(ell+10)) omega r₀=0)
    (hscale : spectralLiouvilleSlope ((ell : ℝ)*(ell+10)) r₀*d^3=1) :
    ∃ q : ℝ → ℂ × ℂ, Continuous q ∧
      q E=spectralOscillatoryData h
        (Real.sqrt (Real.sqrt (homogeneousSpectralLocalizationFrequency h b ((ell : ℝ)*(ell+10)) omega E))) ∧
      spectralScalarFlux (q E)=h ∧
      spectralShellNorm (Real.sqrt ‖spectralLiouvilleMomentum 1 h b
        ((ell : ℝ)*(ell+10)) omega gamma (r₀+M*d)‖) (q (r₀+M*d))≤
        (75/2 : ℝ)*Real.exp (|gamma| * 288+(25/4)*(5/(3*(Real.sqrt (M/8))^3)+
          3*d/(r₀*Real.sqrt (M/8))+8/r₀^2)) ∧
      ∀ t ∈ Icc R E, HasDerivAt q
        (spectralScalarField ((homogeneousSpectralLocalizationFrequency h b
          ((ell : ℝ)*(ell+10)) omega t : ℂ)+Complex.I*(gamma : ℂ)) (q t)) t := by
  let eta : ℝ := (ell : ℝ)*(ell+10)
  have heta : 0≤eta := by dsimp only [eta] <;> positivity
  have hr₀p : 0 < r₀ := by linarith
  have hEpos : 0<E := by linarith
  have hFElo := (spectralTurning_far_geometry h b eta omega r₀ E heta hr₀p hE hz).1
  have hFE : 0<homogeneousSpectralLocalizationFrequency h b eta omega E :=
    (show 0<E^2/32 by positivity).trans_le hFElo
  have hgammaF : |gamma|≤homogeneousSpectralLocalizationFrequency h b eta omega E := by
    nlinarith
  have hRE : R≤E := by linarith
  obtain ⟨q,hq,hqE,hflux,hnorm,hqD⟩ := spectralLiouville_outgoing_exists h b eta omega gamma R E
    hh hR hRE hFE hgammaF
  refine ⟨q,hq,hqE,hflux,?_,hqD⟩
  have hRa : R ≤ r₀+M*d := by nlinarith
  have hbound := spectralTurning_positive_reverse_transfer ell h b omega gamma r₀ d M E
    hh hb hb1 (by linarith) hd hM (by linarith) hE hEscale hz hscale q hq.continuousOn
    (fun t ht => hqD t ⟨hRa.trans ht.1.le,ht.2.le⟩)
  calc
    _ ≤ ((25/2 : ℝ)*Real.exp (|gamma| * 288+(25/4)*(5/(3*(Real.sqrt (M/8))^3)+
        3*d/(r₀*Real.sqrt (M/8))+8/r₀^2)))*
        spectralShellNorm (Real.sqrt ‖spectralLiouvilleMomentum 1 h b eta omega gamma E‖) (q E) := hbound
    _ ≤ ((25/2 : ℝ)*Real.exp (|gamma| * 288+(25/4)*(5/(3*(Real.sqrt (M/8))^3)+
        3*d/(r₀*Real.sqrt (M/8))+8/r₀^2)))*3 := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningOutgoingFamily
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The normalized scalar outgoing solutions can be chosen along an escaping
parameter sequence with one bound at any fixed oscillatory cutoff. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_outgoing_bound_coarse (M r₀ d gamma : ℝ)
    (hM : 32 ≤ M) (hr₀ : 1 ≤ r₀) (_hd : 0 ≤ d) (hd1 : d ≤ 1) (hg : |gamma| ≤ 8) :
    (75/2 : ℝ)*Real.exp (|gamma| *288+(25/4)*(5/(3*(Real.sqrt (M/8))^3)+
      3*d/(r₀*Real.sqrt (M/8))+8/r₀^2)) ≤
    (75/2 : ℝ)*Real.exp (8*288+(25/4)*(5/(3*(Real.sqrt (M/8))^3)+11)) := by
  have hMp : 0 ≤ M/8 := by linarith
  have hs : 1 ≤ Real.sqrt (M/8) := by
    nlinarith [Real.sq_sqrt hMp,Real.sqrt_nonneg (M/8)]
  have hp : 0 < r₀*Real.sqrt (M/8) := by positivity
  have hden : 1 ≤ r₀*Real.sqrt (M/8) := by nlinarith
  have hterm : 3*d/(r₀*Real.sqrt (M/8)) ≤ 3 :=
    (div_le_iff₀ hp).mpr (by nlinarith)
  have hfar : 8/r₀^2 ≤ 8 := div_le_self (by norm_num) (by nlinarith)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  nlinarith

theorem spectralTurning_outgoing_family
    (ell : ℕ → ℕ) (h : ℝ) (b omega gamma r₀ d E : ℕ → ℝ) (M R : ℝ)
    (hh : h^2 = 1) (hM : 32 ≤ M) (hR : 0 < R)
    (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ b n ∧ b n ≤ 1 ∧
      |gamma n| ≤ 8 ∧ 2*r₀ n ≤ E n ∧
      (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n) ∧
      homogeneousSpectralLocalizationFrequency h (b n)
        ((ell n : ℝ)*(ell n+10)) (omega n) (r₀ n) = 0 ∧
      spectralLiouvilleSlope ((ell n : ℝ)*(ell n+10)) (r₀ n)*(d n)^3 = 1) :
    ∃ q : ℕ → ℝ → ℂ × ℂ, ∀ᶠ n in atTop, Continuous (q n) ∧
      q n (E n) = spectralOscillatoryData h
        (Real.sqrt (Real.sqrt (homogeneousSpectralLocalizationFrequency h (b n)
          ((ell n : ℝ)*(ell n+10)) (omega n) (E n)))) ∧
      spectralScalarFlux (q n (E n)) = h ∧
      spectralShellNorm (Real.sqrt ‖spectralLiouvilleMomentum 1 h (b n)
        ((ell n : ℝ)*(ell n+10)) (omega n) (gamma n) (r₀ n+M*d n)‖)
        (q n (r₀ n+M*d n)) ≤
        (75/2 : ℝ)*Real.exp (8*288+(25/4)*(5/(3*(Real.sqrt (M/8))^3)+11)) ∧
      ∀ t ∈ Icc R (E n), HasDerivAt (q n) (spectralScalarField
        ((homogeneousSpectralLocalizationFrequency h (b n)
          ((ell n : ℝ)*(ell n+10)) (omega n) t : ℂ) + Complex.I*(gamma n : ℂ))
        (q n t)) t := by
  have hscale : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧
      0 ≤ (ell n : ℝ)*(ell n+10) ∧
      (r₀ n/8 + 2*((ell n : ℝ)*(ell n+10)+99/4)/(r₀ n)^3)*(d n)^3 = 1 := by
    filter_upwards [hdata] with n hn
    exact ⟨hn.1,hn.2.1,by positivity,hn.2.2.2.2.2.2.2.2⟩
  have hd := spectralTurningScale_tendsto (fun n => (ell n : ℝ)*(ell n+10)) r₀ d hr₀ hscale
  let valid := fun n => 16 ≤ r₀ n ∧ 0 < d n ∧ 0 ≤ b n ∧ b n ≤ 1 ∧ |gamma n| ≤ 8 ∧
    R ≤ r₀ n/2 ∧ M*d n ≤ r₀ n/2 ∧ 2*r₀ n ≤ E n ∧
    (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n) ∧
    homogeneousSpectralLocalizationFrequency h (b n)
      ((ell n : ℝ)*(ell n+10)) (omega n) (r₀ n) = 0 ∧
    spectralLiouvilleSlope ((ell n : ℝ)*(ell n+10)) (r₀ n)*(d n)^3 = 1
  have hevent : ∀ᶠ n in atTop, valid n ∧ d n ≤ 1 := by
    filter_upwards [hdata,hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hr₀.eventually (eventually_ge_atTop (max 16 (max (2*R) (2*M))))] with n hn hdn hrn
    have hdn0 : 0 < d n := by
      apply lt_of_le_of_ne hn.2.1
      intro he
      have hsc := hn.2.2.2.2.2.2.2.2
      rw [← he] at hsc
      norm_num at hsc
    have hr16 := (le_max_left 16 (max (2*R) (2*M))).trans hrn
    have hrRM := (le_max_right 16 (max (2*R) (2*M))).trans hrn
    have hrR := (le_max_left (2*R) (2*M)).trans hrRM
    have hrM := (le_max_right (2*R) (2*M)).trans hrRM
    refine ⟨⟨hr16,hdn0,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2.1,?_,?_,
      hn.2.2.2.2.2.1,hn.2.2.2.2.2.2.1,hn.2.2.2.2.2.2.2.1,hn.2.2.2.2.2.2.2.2⟩,hdn.le⟩
    · linarith
    · nlinarith
  let P := fun n (q : ℝ → ℂ × ℂ) => Continuous q ∧
    q (E n) = spectralOscillatoryData h (Real.sqrt (Real.sqrt
      (homogeneousSpectralLocalizationFrequency h (b n) ((ell n : ℝ)*(ell n+10)) (omega n) (E n)))) ∧
    spectralScalarFlux (q (E n)) = h ∧
    spectralShellNorm (Real.sqrt ‖spectralLiouvilleMomentum 1 h (b n) ((ell n : ℝ)*(ell n+10))
      (omega n) (gamma n) (r₀ n+M*d n)‖) (q (r₀ n+M*d n)) ≤
      (75/2 : ℝ)*Real.exp (|gamma n| *288+(25/4)*(5/(3*(Real.sqrt (M/8))^3)+
        3*d n/(r₀ n*Real.sqrt (M/8))+8/(r₀ n)^2)) ∧
    ∀ t ∈ Icc R (E n), HasDerivAt q (spectralScalarField
      ((homogeneousSpectralLocalizationFrequency h (b n) ((ell n : ℝ)*(ell n+10)) (omega n) t : ℂ) +
        Complex.I*(gamma n : ℂ)) (q t)) t
  have hex (n : ℕ) : ∃ q : ℝ → ℂ × ℂ, valid n → P n q := by
    by_cases hv : valid n
    · obtain ⟨q,hq⟩ := spectralTurning_outgoing_comparison_bound (ell n) h (b n) (omega n)
        (gamma n) (r₀ n) (d n) M R (E n) hh hv.2.2.1 hv.2.2.2.1 hv.1 hv.2.1 hM
        hR hv.2.2.2.2.2.1 hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2.1
        hv.2.2.2.2.2.2.2.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2.2.2.2.2.1
        hv.2.2.2.2.2.2.2.2.2.2
      exact ⟨q,fun _ => hq⟩
    · exact ⟨0,fun hv' => (hv hv').elim⟩
  choose q hq using hex
  refine ⟨q,?_⟩
  filter_upwards [hevent] with n hn
  obtain ⟨hc,hE,hJ,hN,hD⟩ := hq n hn.1
  refine ⟨hc,hE,hJ,hN.trans ?_,hD⟩
  exact spectralTurning_outgoing_bound_coarse M (r₀ n) (d n) (gamma n) hM
    (by linarith [hn.1.1]) hn.1.2.1.le hn.2 hn.1.2.2.2.2.1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningOutgoingAiry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Construct the scalar outgoing comparison family and extract its actual
Airy limit along one subsequence. No compactness hypothesis on the Cauchy
data is supplied: the outgoing transfer bound proves it. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_outgoing_airy_limit
    (ell : ℕ → ℕ) (h : ℝ) (b omega gamma r₀ d E : ℕ → ℝ) (M R : ℝ)
    (hh : h^2 = 1) (hM : 32 ≤ M) (hR : 0 < R)
    (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ b n ∧ b n ≤ 1 ∧
      |gamma n| ≤ 8 ∧ 2*r₀ n ≤ E n ∧
      (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n) ∧
      homogeneousSpectralLocalizationFrequency h (b n)
        ((ell n : ℝ)*(ell n+10)) (omega n) (r₀ n) = 0 ∧
      spectralLiouvilleSlope ((ell n : ℝ)*(ell n+10)) (r₀ n)*(d n)^3 = 1) :
    ∃ (q : ℕ → ℝ → ℂ × ℂ) (φ : ℕ → ℕ) (p : ℝ → ℂ × ℂ),
      StrictMono φ ∧ Continuous p ∧
      (∀ᶠ n in atTop, Continuous (q n) ∧
        q n (E n) = spectralOscillatoryData h (Real.sqrt (Real.sqrt
          (homogeneousSpectralLocalizationFrequency h (b n)
            ((ell n : ℝ)*(ell n+10)) (omega n) (E n)))) ∧
        spectralScalarFlux (q n (E n)) = h ∧
        ∀ t ∈ Icc R (E n), HasDerivAt (q n) (spectralScalarField
          ((homogeneousSpectralLocalizationFrequency h (b n)
            ((ell n : ℝ)*(ell n+10)) (omega n) t : ℂ) + Complex.I*(gamma n : ℂ))
          (q n t)) t) ∧
      (∀ t, -M ≤ t → HasDerivAt p (spectralScalarField (-(t : ℂ)) (p t)) t) ∧
      ∀ c : ℝ, TendstoUniformlyOn
        (fun n => spectralTurningAiryState (r₀ (φ n)) (d (φ n))
          (Real.sqrt (d (φ n))) (q (φ n))) p atTop (Icc (-M) c) := by
  obtain ⟨q,hq⟩ := spectralTurning_outgoing_family ell h b omega gamma r₀ d E M R
    hh hM hR hr₀ hdata
  have hd : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ (ell n : ℝ)*(ell n+10) ∧
      |gamma n| ≤ 8 ∧
      homogeneousSpectralLocalizationFrequency h (b n)
        ((ell n : ℝ)*(ell n+10)) (omega n) (r₀ n) = 0 ∧
      (r₀ n/8 + 2*((ell n : ℝ)*(ell n+10)+99/4)/(r₀ n)^3)*(d n)^3 = 1 := by
    filter_upwards [hdata] with n hn
    exact ⟨hn.1,hn.2.1,by positivity,hn.2.2.2.2.1,
      hn.2.2.2.2.2.2.2.1,hn.2.2.2.2.2.2.2.2⟩
  have hqc : ∀ᶠ n in atTop, Continuous (q n) ∧ ∀ t ∈ Icc R (2*r₀ n),
      HasDerivAt (q n) (spectralScalarField
        ((homogeneousSpectralLocalizationFrequency h (b n)
          ((ell n : ℝ)*(ell n+10)) (omega n) t : ℂ) + Complex.I*(gamma n : ℂ))
        (q n t)) t := by
    filter_upwards [hdata,hq] with n hn hqn
    exact ⟨hqn.1,fun t ht => hqn.2.2.2.2 t ⟨ht.1,ht.2.trans hn.2.2.2.2.2.1⟩⟩
  have hqb : ∀ᶠ n in atTop, spectralShellNorm
      (Real.sqrt ‖spectralLiouvilleMomentum 1 h (b n) ((ell n : ℝ)*(ell n+10))
        (omega n) (gamma n) (r₀ n+d n*M)‖) (q n (r₀ n+d n*M)) ≤
      (75/2 : ℝ)*Real.exp (8*288+(25/4)*(5/(3*(Real.sqrt (M/8))^3)+11)) := by
    filter_upwards [hq] with n hn
    simpa only [mul_comm (d n) M] using hn.2.2.2.1
  obtain ⟨φ,p,hφ,hp,hpD,hlim⟩ := spectralTurningAiry_subsequence h b
    (fun n => (ell n : ℝ)*(ell n+10)) omega gamma r₀ d M R 8
    ((75/2 : ℝ)*Real.exp (8*288+(25/4)*(5/(3*(Real.sqrt (M/8))^3)+11)))
    (by linarith) q hr₀ hd hqc hqb
  refine ⟨q,φ,p,hφ,hp,?_,hpD,hlim⟩
  exact hq.mono (fun n hn => ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.2⟩)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningErrorLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The outer residual vanishes in the order of choices used at the turn:
first the fixed cutoff grows, then the physical turning radius escapes. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralTurningCutoffError_tendsto :
    Tendsto spectralTurningCutoffError atTop (𝓝 0) := by
  have hdiv : Tendsto (fun M : ℝ => M/8) atTop atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num) tendsto_id
  have hs := Real.tendsto_sqrt_atTop.comp hdiv
  have hc := (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp hs
  have hi := tendsto_inv_atTop_zero.comp hc
  have hh := hi.const_mul (5/3 : ℝ)
  change Tendsto (fun M : ℝ => 5/(3*(Real.sqrt (M/8))^3)) atTop (𝓝 0)
  convert hh using 1
  · funext M
    dsimp only [Function.comp_def]
    ring
  · simp only [mul_zero]

theorem spectralTurningOuterError_tendsto (M : ℝ) (r₀ d : ℕ → ℝ)
    (hr₀ : Tendsto r₀ atTop atTop) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => spectralTurningOuterError M (r₀ n) (d n)) atTop
      (𝓝 (spectralTurningCutoffError M)) := by
  have hi := tendsto_inv_atTop_zero.comp hr₀
  have hnear := (hd.mul hi).const_mul (3/Real.sqrt (M/8))
  have hfar := (hi.pow 2).const_mul (8 : ℝ)
  have hlim := (tendsto_const_nhds : Tendsto (fun _ : ℕ => spectralTurningCutoffError M)
    atTop (𝓝 (spectralTurningCutoffError M))).add (hnear.add hfar)
  convert hlim using 1
  · funext n
    dsimp only [spectralTurningOuterError,Function.comp_def]
    ring
  · simp only [mul_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),add_zero]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningCutoffChoice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Choose one finite turning cutoff before passing to the escaping
parameter sequence. All constants are fixed independently of that sequence. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralTurning_cutoff_choice (K L H c : ℝ) (hc : 0 < c)
    (r₀ d E : ℕ → ℝ) (hr₀ : Tendsto r₀ atTop atTop)
    (hd : Tendsto d atTop (𝓝 0)) (hE : Tendsto E atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 ≤ r₀ n ∧ 0 ≤ d n) :
    ∃ M : ℝ, 32 ≤ M ∧ ∀ᶠ n in atTop,
      0 ≤ spectralTurningOuterError M (r₀ n) (d n) ∧
      spectralTurningOuterError M (r₀ n) (d n) ≤ 1 ∧
      c/2 ≤ c-(K*spectralTurningOuterError M (r₀ n) (d n)+L/(E n)^2)*
        (H+(K*spectralTurningOuterError M (r₀ n) (d n)+L/(E n)^2)) := by
  have hj := spectralTurningCutoffError_tendsto
  have hcst : Tendsto (fun _ : ℝ => c) atTop (𝓝 c) := tendsto_const_nhds
  have hHst : Tendsto (fun _ : ℝ => H) atTop (𝓝 H) := tendsto_const_nhds
  have hlim := hcst.sub ((hj.const_mul K).mul (hHst.add (hj.const_mul K)))
  have hsmall : ∀ᶠ M : ℝ in atTop,
      spectralTurningCutoffError M < 1 ∧
      c/2 < c-(K*spectralTurningCutoffError M)*(H+K*spectralTurningCutoffError M) := by
    have hhalf : c/2 < c := by linarith
    have hlim' : Tendsto (fun M : ℝ => c-(K*spectralTurningCutoffError M)*
        (H+K*spectralTurningCutoffError M)) atTop (𝓝 c) := by
      simpa only [mul_zero,add_zero,zero_mul,sub_zero] using hlim
    exact (hj.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
      (hlim'.eventually (lt_mem_nhds hhalf))
  obtain ⟨M,hM,hm⟩ := ((eventually_ge_atTop (32 : ℝ)).and hsmall).exists
  refine ⟨M,hM,?_⟩
  have hJ := spectralTurningOuterError_tendsto M r₀ d hr₀ hd
  have hi := tendsto_inv_atTop_zero.comp hE
  have hrm : Tendsto (fun n => L/(E n)^2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,inv_pow,Function.comp_def,mul_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
      using (hi.pow 2).const_mul L
  have hDel := (hJ.const_mul K).add hrm
  have hcseq : Tendsto (fun _ : ℕ => c) atTop (𝓝 c) := tendsto_const_nhds
  have hHseq : Tendsto (fun _ : ℕ => H) atTop (𝓝 H) := tendsto_const_nhds
  have hf := hcseq.sub (hDel.mul (hHseq.add hDel))
  have hf' : Tendsto (fun n => c-(K*spectralTurningOuterError M (r₀ n) (d n)+L/(E n)^2)*
      (H+(K*spectralTurningOuterError M (r₀ n) (d n)+L/(E n)^2))) atTop
      (𝓝 (c-(K*spectralTurningCutoffError M)*(H+K*spectralTurningCutoffError M))) := by
    simpa only [add_zero] using hf
  filter_upwards [hdata,hJ.eventually (gt_mem_nhds hm.1),hf'.eventually (lt_mem_nhds hm.2)]
    with n hn hjn hfn
  refine ⟨?_,hjn.le,hfn.le⟩
  rcases hn with ⟨hrn,hdn⟩
  dsimp only [spectralTurningOuterError,spectralTurningCutoffError]
  positivity

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningOutgoingBranch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual normalized outgoing comparison solution is close to its one
selected WKB branch on the positive outer interval. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_positive_branch_error
    (ell : ℕ) (h b omega gamma r₀ d M E : ℝ)
    (hh : h^2 = 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hr₀ : 2 ≤ r₀) (hd : 0 < d) (hM : 32 ≤ M)
    (hMd : M*d ≤ r₀) (hE : 2*r₀ ≤ E) (hEscale : E^2 = 256*max ((ell : ℝ)+1) omega)
    (hz : homogeneousSpectralLocalizationFrequency h b ((ell : ℝ)*(ell+10)) omega r₀ = 0)
    (hscale : spectralLiouvilleSlope ((ell : ℝ)*(ell+10)) r₀*d^3 = 1)
    (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc (r₀+M*d) E))
    (hqE : q E = spectralOscillatoryData h (Real.sqrt (Real.sqrt
      (homogeneousSpectralLocalizationFrequency h b ((ell : ℝ)*(ell+10)) omega E))))
    (hODE : ∀ t ∈ Ioo (r₀+M*d) E, HasDerivAt q
      (spectralScalarField ((homogeneousSpectralLocalizationFrequency h b
        ((ell : ℝ)*(ell+10)) omega t : ℂ)+Complex.I*(gamma : ℂ)) (q t)) t) :
    let a := r₀+M*d
    let p := spectralLiouvilleMomentum 1 h b ((ell : ℝ)*(ell+10)) omega gamma
    let v := fun t => (spectralLiouvilleSlope ((ell : ℝ)*(ell+10)) t : ℂ)/(2*p t)
    let D := spectralWKBFrame a ((h : ℂ)*Complex.I) p v
    let C := (5/2 : ℝ)*Real.exp (|gamma| * 288)
    let J := 5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8))+8/r₀^2
    spectralShellNorm (Real.sqrt ‖p a‖) (q a - ((q E).1/(D E).1) • D a) ≤
      (2*(C^2)^2*Real.exp (C^2*J)*J)*spectralShellNorm (Real.sqrt ‖p E‖) (q E) +
        C^2*((32*|gamma|+8)/E^2) := by
  dsimp only
  let eta : ℝ := (ell : ℝ)*(ell+10)
  let a := r₀+M*d
  let chi := (h : ℂ)*Complex.I
  have heta : 0 ≤ eta := by dsimp only [eta] <;> positivity
  have hr₀p : 0 < r₀ := by linarith
  have hMp : 0 < M := by linarith
  have ha : r₀ < a := by dsimp only [a] <;> nlinarith
  have ha0 : 0 < a := hr₀p.trans ha
  have haE : a ≤ E := by dsimp only [a] <;> linarith
  have hF (t : ℝ) (ht : t ∈ Icc a E) :
      0 < 1*homogeneousSpectralLocalizationFrequency h b eta omega t := by
    have hf := homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta
      hr₀p (ha0.trans_le ht.1) (ha.trans_le ht.1)
    simpa only [eta,hz,one_mul] using hf
  have hhabs : |h| = 1 := by nlinarith [sq_abs h,abs_nonneg h]
  have hchi : ‖chi‖ = 1 := by
    simp only [chi,norm_mul,Complex.norm_real,Real.norm_eq_abs,hhabs,Complex.norm_I,mul_one]
  have hchi2 : chi^2*(1 : ℂ) = -1 := by
    have hhC : (h : ℂ)^2 = 1 := by exact_mod_cast hh
    simp only [chi,mul_pow,hhC,Complex.I_sq,one_mul,mul_one]
  have hchiRe : chi.re = 0 := by
    simp only [chi,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      Complex.I_im,mul_zero,zero_mul,sub_zero]
  have hA : (∫ t in a..E, 1/Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega t)) ≤ 288 :=
    spectralTurning_positive_outer_phase ell h b omega r₀ d M E
      hh hb hb1 hr₀p hd hMp hMd hE hEscale hz
  have hp := spectralLiouville_positive_phase_bound h b eta omega gamma a E 288 ha0 haE
    chi hchi hchiRe (fun t ht => by simpa only [one_mul] using hF t ht) hA
  have hj := spectralTurning_outer_positive_error h b eta omega gamma r₀ d M E
    heta hr₀p hd hMp hMd hE hz hscale
  have hFar := spectralTurning_far_geometry h b eta omega r₀ E heta hr₀p hE hz
  have hEpos : 0 < E := by linarith
  have hg0 : 0 ≤ spectralLiouvilleSlope eta E := by
    dsimp only [spectralLiouvilleSlope]
    positivity
  have hgFar : |spectralLiouvilleSlope eta E| ≤
      4*homogeneousSpectralLocalizationFrequency h b eta omega E/E := by
    rw [abs_of_nonneg hg0]
    exact hFar.2
  have he := spectralLiouville_outgoing_branch_error h b eta omega gamma a E
    (|gamma| * 288) (5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8))+8/r₀^2)
    hh ha0 haE hEpos hF
    (fun t ht => spectralTurning_positive_derivative_small 1 h b eta omega gamma r₀ d M t
      (by norm_num) heta hr₀ hd hM ht.1 hz hscale) hp hj hFar.1 hgFar q hq hqE hODE
  exact he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningFluxLower
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! An explicit flux lower bound for the actual normalized outgoing solution
at the positive turning cutoff. The error tends to zero first in the fixed
cutoff and then along the escaping parameter sequence. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralTurning_outgoing_flux_lower
    (ell : ℕ) (h b omega gamma r₀ d M E : ℝ)
    (hh : h^2 = 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hr₀ : 16 ≤ r₀) (hd : 0 < d) (hM : 32 ≤ M)
    (hMd : M*d ≤ r₀) (hE : 2*r₀ ≤ E) (hEscale : E^2 = 256*max ((ell : ℝ)+1) omega)
    (hgamma : |gamma| ≤ 8)
    (hz : homogeneousSpectralLocalizationFrequency h b ((ell : ℝ)*(ell+10)) omega r₀ = 0)
    (hscale : spectralLiouvilleSlope ((ell : ℝ)*(ell+10)) r₀*d^3 = 1)
    (q : ℝ → ℂ × ℂ) (hq : ContinuousOn q (Icc (r₀+M*d) E))
    (hqE : q E = spectralOscillatoryData h (Real.sqrt (Real.sqrt
      (homogeneousSpectralLocalizationFrequency h b ((ell : ℝ)*(ell+10)) omega E))))
    (hODE : ∀ t ∈ Ioo (r₀+M*d) E, HasDerivAt q
      (spectralScalarField ((homogeneousSpectralLocalizationFrequency h b
        ((ell : ℝ)*(ell+10)) omega t : ℂ)+Complex.I*(gamma : ℂ)) (q t)) t) :
    let B := |gamma| * 288
    let C := (5/2 : ℝ)*Real.exp B
    let J := 5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8))+8/r₀^2
    let delta := (6*(C^2)^2*Real.exp (C^2*J)*J)+C^2*((32*|gamma|+8)/E^2)
    (Real.exp (-B))^2/6 - delta*(10*Real.exp B+delta) ≤
      h*spectralScalarFlux (q (r₀+M*d)) := by
  dsimp only
  let eta : ℝ := (ell : ℝ)*(ell+10)
  let a := r₀+M*d
  let p := spectralLiouvilleMomentum 1 h b eta omega gamma
  let v := fun t => (spectralLiouvilleSlope eta t : ℂ)/(2*p t)
  let k := fun t => Real.sqrt ‖p t‖
  let B := |gamma| * 288
  let C := (5/2 : ℝ)*Real.exp B
  let J := 5/(3*(Real.sqrt (M/8))^3)+3*d/(r₀*Real.sqrt (M/8))+8/r₀^2
  let delta := (6*(C^2)^2*Real.exp (C^2*J)*J)+C^2*((32*|gamma|+8)/E^2)
  let D := spectralWKBFrame a ((h : ℂ)*Complex.I) p v
  let z := (q E).1/(D E).1
  have heta : 0 ≤ eta := by dsimp only [eta] <;> positivity
  have hr₀p : 0 < r₀ := by linarith
  have hMp : 0 < M := by linarith
  have ha : r₀ < a := by dsimp only [a] <;> nlinarith
  have ha0 : 0 < a := hr₀p.trans ha
  have haE : a ≤ E := by dsimp only [a] <;> linarith
  have hEpos : 0 < E := by linarith
  have hF (t : ℝ) (ht : t ∈ Icc a E) :
      0 < homogeneousSpectralLocalizationFrequency h b eta omega t := by
    have hf := homogeneousSpectralLocalizationFrequency_strictMono h b eta omega heta
      hr₀p (ha0.trans_le ht.1) (ha.trans_le ht.1)
    simpa only [eta,hz] using hf
  have hsmall (t : ℝ) (ht : t ∈ Icc a E) : |spectralLiouvilleSlope eta t| ≤ 2*‖p t‖^3 :=
    spectralTurning_positive_derivative_small 1 h b eta omega gamma r₀ d M t
      (by norm_num) heta (by linarith) hd hM ht.1 hz hscale
  have hFar := spectralTurning_far_geometry h b eta omega r₀ E heta hr₀p hE hz
  have hgammaFar : |gamma| ≤ homogeneousSpectralLocalizationFrequency h b eta omega E := by
    nlinarith
  have hnormE : spectralShellNorm (k E) (q E) ≤ 3 := by
    rw [hqE]
    simpa only [k,p,spectralLiouvilleMomentum,spectralWKBSquaredMomentum,Complex.ofReal_one,one_mul] using
      spectralOscillatoryData_complex_norm h (homogeneousSpectralLocalizationFrequency h b eta omega E)
        gamma hh (hF E ⟨haE,le_rfl⟩) hgammaFar
  have hA : (∫ t in a..E, 1/Real.sqrt (homogeneousSpectralLocalizationFrequency h b eta omega t)) ≤ 288 :=
    spectralTurning_positive_outer_phase ell h b omega r₀ d M E
      hh hb hb1 hr₀p hd hMp hMd hE hEscale hz
  have hchi : ‖(h : ℂ)*Complex.I‖ = 1 := by
    have hha : |h| = 1 := by nlinarith [sq_abs h,abs_nonneg h]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,hha,Complex.norm_I,mul_one]
  have hchire : ((h : ℂ)*Complex.I).re = 0 := by simp
  have hphase := spectralLiouville_positive_phase_bound h b eta omega gamma a E 288 ha0 haE
    ((h : ℂ)*Complex.I) hchi hchire hF hA
  have hbranch := spectralLiouville_outgoing_branch_margin h b eta omega gamma a E B hh ha0 haE hF
    (hsmall a ⟨le_rfl,haE⟩) (hphase E ⟨haE,le_rfl⟩) hgammaFar
  dsimp only at hbranch
  rw [← hqE] at hbranch
  change (Real.exp (-B))^2/6 ≤ h*spectralScalarFlux (z • D a) ∧
    spectralShellNorm (k a) (z • D a) ≤ 5*Real.exp B at hbranch
  have herr := spectralTurning_positive_branch_error ell h b omega gamma r₀ d M E hh hb hb1
    (by linarith) hd hM hMd hE hEscale hz hscale q hq hqE hODE
  change spectralShellNorm (k a) (q a-z • D a) ≤
    (2*(C^2)^2*Real.exp (C^2*J)*J)*spectralShellNorm (k E) (q E) +
      C^2*((32*|gamma|+8)/E^2) at herr
  have hJ : 0 ≤ J := by dsimp only [J] <;> positivity
  have hclose : spectralShellNorm (k a) (q a-z • D a) ≤ delta := by
    apply herr.trans
    calc
      _ ≤ (2*(C^2)^2*Real.exp (C^2*J)*J)*3 + C^2*((32*|gamma|+8)/E^2) :=
        add_le_add (mul_le_mul_of_nonneg_left hnormE (by positivity)) le_rfl
      _ = delta := by dsimp only [delta] <;> ring
  have hk : 0 < k a := by
    apply Real.sqrt_pos.mpr
    apply lt_of_lt_of_le (Real.sqrt_pos.mpr (hF a ⟨le_rfl,haE⟩))
    simpa only [p,spectralLiouvilleMomentum,abs_of_pos (hF a ⟨le_rfl,haE⟩)] using
      spectralWKBSqrt_frequency_lower 1 (homogeneousSpectralLocalizationFrequency h b eta omega a)
        gamma (by norm_num)
  have hqa : spectralShellNorm (k a) (q a) ≤ delta+5*Real.exp B := by
    have he : q a = (q a-z • D a)+z • D a := by abel
    calc
      _ ≤ spectralShellNorm (k a) (q a-z • D a)+spectralShellNorm (k a) (z • D a) := by
        conv_lhs => rw [he]
        exact spectralShellNorm_add_le (k a) hk.le _ _
      _ ≤ _ := add_le_add hclose hbranch.2
  have hf := spectralScalarFlux_lower_of_close h (k a) ((Real.exp (-B))^2/6)
    (delta+5*Real.exp B) (5*Real.exp B) delta (q a) (z • D a)
    hh hk hbranch.1 hqa hbranch.2 hclose
  convert hf using 1 <;> first | (with_reducible_and_instances rfl) | (dsimp only [B,C,J,delta,a] <;> ring)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningFluxCoarse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniform constants for the outgoing flux estimate when the spectral
imaginary part stays in the prescribed strip. -/

namespace DefocusingNLS

theorem spectralTurningFluxBase_pos : 0 < spectralTurningFluxBase := by
  unfold spectralTurningFluxBase
  positivity

theorem spectralTurning_flux_coarse (gamma J E : ℝ)
    (hg : |gamma| ≤ 8) (hJ : 0 ≤ J) (hJ1 : J ≤ 1) :
    let B := |gamma| * 288
    let C := (5/2 : ℝ)*Real.exp B
    let delta := 6*(C^2)^2*Real.exp (C^2*J)*J+C^2*((32*|gamma|+8)/E^2)
    let D := spectralTurningFluxErrorConstant*J+spectralTurningFluxRemoteConstant/E^2
    spectralTurningFluxBase-D*(spectralTurningFluxNormConstant+D) ≤
      (Real.exp (-B))^2/6-delta*(10*Real.exp B+delta) := by
  dsimp only
  let B := |gamma| * 288
  let C := (5/2 : ℝ)*Real.exp B
  let C₀ := (5/2 : ℝ)*Real.exp (8*288)
  let delta := 6*(C^2)^2*Real.exp (C^2*J)*J+C^2*((32*|gamma|+8)/E^2)
  let D := spectralTurningFluxErrorConstant*J+spectralTurningFluxRemoteConstant/E^2
  have hB : B ≤ 8*288 := mul_le_mul_of_nonneg_right hg (by norm_num)
  have hC : 0 ≤ C := by dsimp only [C] <;> positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀] <;> positivity
  have hCC : C ≤ C₀ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hB) (by norm_num)
  have hsq : C^2 ≤ C₀^2 := pow_le_pow_left₀ hC hCC 2
  have he : C^2*J ≤ C₀^2 := by
    calc
      _ ≤ C₀^2*1 := mul_le_mul hsq hJ1 hJ (sq_nonneg C₀)
      _ = _ := mul_one _
  have hd0 : 0 ≤ delta := by dsimp only [delta] <;> positivity
  have hdD : delta ≤ D := by
    dsimp only [delta,D,spectralTurningFluxErrorConstant,spectralTurningFluxRemoteConstant]
    change 6*(C^2)^2*Real.exp (C^2*J)*J+C^2*((32*|gamma|+8)/E^2) ≤
      6*(C₀^2)^2*Real.exp (C₀^2)*J+(C₀^2*264)/E^2
    apply add_le_add
    · gcongr
    · rw [mul_div_assoc]
      gcongr
      linarith
  have hbase : spectralTurningFluxBase ≤ (Real.exp (-B))^2/6 := by
    unfold spectralTurningFluxBase
    gcongr
  have hnorm : 10*Real.exp B ≤ spectralTurningFluxNormConstant := by
    unfold spectralTurningFluxNormConstant
    gcongr
  have hD0 : 0 ≤ D := hd0.trans hdD
  have hloss : delta*(10*Real.exp B+delta) ≤ D*(spectralTurningFluxNormConstant+D) := by
    gcongr
  exact sub_le_sub hbase hloss

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningOutgoingFlux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A single oscillatory cutoff retains a positive amount of the outgoing
flux for every sufficiently large member of the actual parameter family. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_eventual_outgoing_flux
    (ell : ℕ → ℕ) (h : ℝ) (b omega gamma r₀ d E : ℕ → ℝ) (R : ℝ)
    (hh : h^2 = 1) (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ b n ∧ b n ≤ 1 ∧
      |gamma n| ≤ 8 ∧ 2*r₀ n ≤ E n ∧
      (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n) ∧
      homogeneousSpectralLocalizationFrequency h (b n)
        ((ell n : ℝ)*(ell n+10)) (omega n) (r₀ n) = 0 ∧
      spectralLiouvilleSlope ((ell n : ℝ)*(ell n+10)) (r₀ n)*(d n)^3 = 1) :
    ∃ M : ℝ, 32 ≤ M ∧ ∀ q : ℕ → ℝ → ℂ × ℂ,
      (∀ᶠ n in atTop, Continuous (q n) ∧
        q n (E n) = spectralOscillatoryData h (Real.sqrt (Real.sqrt
          (homogeneousSpectralLocalizationFrequency h (b n)
            ((ell n : ℝ)*(ell n+10)) (omega n) (E n)))) ∧
        ∀ t ∈ Icc R (E n), HasDerivAt (q n) (spectralScalarField
          ((homogeneousSpectralLocalizationFrequency h (b n)
            ((ell n : ℝ)*(ell n+10)) (omega n) t : ℂ)+Complex.I*(gamma n : ℂ))
          (q n t)) t) →
      ∀ᶠ n in atTop, spectralTurningFluxBase/2 ≤
        h*spectralScalarFlux (q n (r₀ n+M*d n)) := by
  have hs : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧
      0 ≤ (ell n : ℝ)*(ell n+10) ∧
      (r₀ n/8+2*((ell n : ℝ)*(ell n+10)+99/4)/(r₀ n)^3)*(d n)^3 = 1 := by
    filter_upwards [hdata] with n hn
    exact ⟨hn.1,hn.2.1,by positivity,hn.2.2.2.2.2.2.2.2⟩
  have hd := spectralTurningScale_tendsto (fun n => (ell n : ℝ)*(ell n+10)) r₀ d hr₀ hs
  have hEt : Tendsto E atTop atTop := by
    rw [tendsto_atTop]
    intro A
    filter_upwards [hdata,hr₀.eventually (eventually_ge_atTop (A/2))] with n hn hrn
    linarith [hn.2.2.2.2.2.1]
  obtain ⟨M,hM,hcut⟩ := spectralTurning_cutoff_choice spectralTurningFluxErrorConstant
    spectralTurningFluxRemoteConstant spectralTurningFluxNormConstant spectralTurningFluxBase
    spectralTurningFluxBase_pos r₀ d E hr₀ hd hEt
    (hdata.mono (fun n hn => ⟨hn.1.le,hn.2.1⟩))
  refine ⟨M,hM,?_⟩
  intro q hq
  filter_upwards [hdata,hq,hcut,hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hr₀.eventually (eventually_ge_atTop (max 16 (max R M)))] with n hn hqn hcn hdn hrn
  rcases hn with ⟨hrp,hdn0,hbn,hbn1,hgn,hEn,hEs,hzn,hscn⟩
  have hr16 : 16 ≤ r₀ n := (le_max_left 16 (max R M)).trans hrn
  have hrRM := (le_max_right 16 (max R M)).trans hrn
  have hrr : R ≤ r₀ n := (le_max_left R M).trans hrRM
  have hrM : M ≤ r₀ n := (le_max_right R M).trans hrRM
  have hdp : 0 < d n := by
    apply lt_of_le_of_ne hdn0
    intro he
    rw [← he] at hscn
    norm_num at hscn
  have hmd : M*d n ≤ r₀ n := by nlinarith
  have hlo := spectralTurning_outgoing_flux_lower (ell n) h (b n) (omega n) (gamma n)
    (r₀ n) (d n) M (E n) hh hbn hbn1 hr16 hdp hM hmd hEn hEs hgn hzn hscn
    (q n) hqn.1.continuousOn hqn.2.1
    (fun t ht => hqn.2.2 t ⟨by nlinarith [ht.1],ht.2.le⟩)
  have hcoarse := spectralTurning_flux_coarse (gamma n)
    (spectralTurningOuterError M (r₀ n) (d n)) (E n) hgn hcn.1 hcn.2.1
  apply hcn.2.2.trans
  apply hcoarse.trans
  simpa only [spectralTurningOuterError,spectralTurningCutoffError] using hlo

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningAiryNonzero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual outgoing comparison has a nonzero Airy limit. The cutoff is
chosen from the explicit WKB error before extracting a subsequence. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_outgoing_airy_nonzero
    (ell : ℕ → ℕ) (h : ℝ) (b omega gamma r₀ d E : ℕ → ℝ) (R : ℝ)
    (hh : h^2 = 1) (hR : 0 < R) (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ b n ∧ b n ≤ 1 ∧
      |gamma n| ≤ 8 ∧ 2*r₀ n ≤ E n ∧
      (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n) ∧
      homogeneousSpectralLocalizationFrequency h (b n)
        ((ell n : ℝ)*(ell n+10)) (omega n) (r₀ n) = 0 ∧
      spectralLiouvilleSlope ((ell n : ℝ)*(ell n+10)) (r₀ n)*(d n)^3 = 1) :
    ∃ (M : ℝ) (q : ℕ → ℝ → ℂ × ℂ) (φ : ℕ → ℕ) (p : ℝ → ℂ × ℂ),
      32 ≤ M ∧ StrictMono φ ∧ Continuous p ∧
      (∀ᶠ n in atTop, Continuous (q n) ∧
        q n (E n) = spectralOscillatoryData h (Real.sqrt (Real.sqrt
          (homogeneousSpectralLocalizationFrequency h (b n)
            ((ell n : ℝ)*(ell n+10)) (omega n) (E n)))) ∧
        spectralScalarFlux (q n (E n)) = h ∧
        ∀ t ∈ Icc R (E n), HasDerivAt (q n) (spectralScalarField
          ((homogeneousSpectralLocalizationFrequency h (b n)
            ((ell n : ℝ)*(ell n+10)) (omega n) t : ℂ)+Complex.I*(gamma n : ℂ))
          (q n t)) t) ∧
      (∀ t, -M ≤ t → HasDerivAt p (spectralScalarField (-(t : ℂ)) (p t)) t) ∧
      spectralTurningFluxBase/2 ≤ -h*spectralScalarFlux (p 1) ∧
      ∀ c : ℝ, TendstoUniformlyOn
        (fun n => spectralTurningAiryState (r₀ (φ n)) (d (φ n))
          (Real.sqrt (d (φ n))) (q (φ n))) p atTop (Icc (-M) c) := by
  obtain ⟨M,hM,hflux⟩ := spectralTurning_eventual_outgoing_flux ell h b omega gamma r₀ d E R
    hh hr₀ hdata
  obtain ⟨q,φ,p,hφ,hp,hq,hpD,hlim⟩ := spectralTurning_outgoing_airy_limit ell h b omega gamma r₀ d E M R
    hh hM hR hr₀ hdata
  have hqflux := hflux q (hq.mono (fun n hn => ⟨hn.1,hn.2.1,hn.2.2.2⟩))
  have hpflux : spectralTurningFluxBase/2 ≤ -h*spectralScalarFlux (p (-M)) := by
    apply ge_of_tendsto ((spectralScalarFlux_continuous.continuousAt.tendsto.comp
      ((hlim (-M)).tendsto_at ⟨le_rfl,le_rfl⟩)).const_mul (-h))
    filter_upwards [hφ.tendsto_atTop.eventually hqflux,hφ.tendsto_atTop.eventually hdata] with n hn hdn
    have hdp : 0 < d (φ n) := by
      apply lt_of_le_of_ne hdn.2.1
      intro he
      have hs := hdn.2.2.2.2.2.2.2.2
      rw [← he] at hs
      norm_num at hs
    dsimp only [Function.comp_def]
    rw [spectralTurningAiryState_flux _ _ _ _ (Real.sqrt_pos.mpr hdp).ne']
    have he : r₀ (φ n)-d (φ n)*(-M) = r₀ (φ n)+M*d (φ n) := by ring
    rw [he]
    nlinarith
  have heq := spectralScalarFlux_const (-M) 1 p (fun t => -t) hp.continuousOn
    (fun t ht => by simpa only [Complex.ofReal_neg] using hpD t ht.1.le)
    1 ⟨by linarith,le_rfl⟩
  refine ⟨M,q,φ,p,hM,hφ,hp,hq,hpD,?_,hlim⟩
  simpa only [heq] using hpflux

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningMomentumLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The complex forbidden-side momentum, after the actual turning scaling,
converges to the positive Airy momentum at every fixed observation point. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_negative_momentum_tendsto
    (h : ℝ) (b eta omega gamma r₀ d : ℕ → ℝ) (T G : ℝ) (hT : 0 < T)
    (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ eta n ∧ |gamma n| ≤ G ∧
      homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n) = 0 ∧
      (r₀ n/8+2*(eta n+99/4)/(r₀ n)^3)*(d n)^3 = 1) :
    Tendsto (fun n => (d n : ℂ)*spectralLiouvilleMomentum (-1) h (b n) (eta n)
      (omega n) (gamma n) (r₀ n-d n*T)) atTop (𝓝 (Real.sqrt T : ℂ)) := by
  let Z := fun n => -spectralTurningCoefficient h (b n) (eta n) (omega n) (gamma n) (r₀ n) (d n) (-T)
  have hu := (spectralTurningCoefficient_uniform_limit h b eta omega gamma r₀ d T G hT.le
    hr₀ hdata).tendsto_at (show -T ∈ Icc (-T) T from ⟨le_rfl,by linarith⟩)
  have hZ : Tendsto Z atTop (𝓝 (T : ℂ)) := by
    simpa only [Z,Complex.ofReal_neg,neg_neg] using hu.neg
  have hroot : Tendsto (fun n => Complex.sqrt (Z n)) atTop (𝓝 (Real.sqrt T : ℂ)) := by
    have hs := (Complex.continuousAt_sqrt (z := (T : ℂ)) (Or.inl (by simpa using hT.le))).tendsto.comp hZ
    have he : Complex.sqrt (T : ℂ) = (Real.sqrt T : ℂ) := by
      apply Complex.sqrt_of_nonneg
      exact_mod_cast hT.le
    simpa only [he,Function.comp_def] using hs
  apply hroot.congr'
  filter_upwards [hdata,((Complex.continuous_re.tendsto (T : ℂ)).comp hZ).eventually
    (lt_mem_nhds hT)] with n hn hre
  have hdp : 0 < d n := by
    apply lt_of_le_of_ne hn.2.1
    intro he
    have hs := hn.2.2.2.2.2
    rw [← he] at hs
    norm_num at hs
  let z := spectralWKBSquaredMomentum (-1)
    (homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n-d n*T)) (gamma n)
  have he : Z n = (d n : ℂ)^2*z := by
    dsimp only [Z,z,spectralTurningCoefficient,spectralWKBSquaredMomentum]
    simp only [mul_neg,sub_eq_add_neg]
    push_cast
    ring
  have hz : 0 < z.re := by
    dsimp only [Function.comp_def] at hre
    rw [he] at hre
    simp only [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero] at hre
    nlinarith [sq_nonneg (d n)]
  rw [he,spectralComplexSqrt_scale (d n) hdp z hz]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningSlopeLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The derivative of the frequency has the Airy normalization at every
fixed rescaled point, uniformly in the angular parameter. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralTurning_scaled_slope_bound (eta r₀ d xi : ℝ)
    (hr₀ : 0 < r₀) (hd : 0 ≤ d) (heta : 0 ≤ eta) (hr : r₀+d*xi ≠ 0)
    (hscale : spectralLiouvilleSlope eta r₀*d^3 = 1) :
    |spectralLiouvilleSlope eta (r₀+d*xi)*d^3-1| ≤
      |d*xi/r₀|+|(r₀/(r₀+d*xi))^3-1| := by
  let A := r₀/8*d^3
  let B := 2*(eta+99/4)/r₀^3*d^3
  have hA : 0 ≤ A := by dsimp only [A] <;> positivity
  have hB : 0 ≤ B := by dsimp only [B] <;> positivity
  have hAB : A+B = 1 := by
    dsimp only [A,B]
    simpa only [spectralLiouvilleSlope,add_mul] using hscale
  have hA1 : A ≤ 1 := by linarith
  have hB1 : B ≤ 1 := by linarith
  have he : spectralLiouvilleSlope eta (r₀+d*xi)*d^3-1 =
      A*(d*xi/r₀)+B*((r₀/(r₀+d*xi))^3-1) := by
    calc
      _ = spectralLiouvilleSlope eta (r₀+d*xi)*d^3-(A+B) := by rw [hAB]
      _ = _ := by
        dsimp only [spectralLiouvilleSlope,A,B]
        field_simp [hr₀.ne',hr]
        ring_nf
  rw [he]
  calc
    _ ≤ |A*(d*xi/r₀)|+|B*((r₀/(r₀+d*xi))^3-1)| := abs_add_le _ _
    _ = A*|d*xi/r₀|+B*|(r₀/(r₀+d*xi))^3-1| := by
      rw [abs_mul A (d*xi/r₀),abs_mul B ((r₀/(r₀+d*xi))^3-1),
        abs_of_nonneg hA,abs_of_nonneg hB]
    _ ≤ _ := add_le_add (mul_le_of_le_one_left (abs_nonneg _) hA1)
      (mul_le_of_le_one_left (abs_nonneg _) hB1)

theorem spectralTurning_scaled_slope_tendsto (eta r₀ d : ℕ → ℝ) (xi : ℝ)
    (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ eta n ∧
      spectralLiouvilleSlope (eta n) (r₀ n)*(d n)^3 = 1) :
    Tendsto (fun n => spectralLiouvilleSlope (eta n) (r₀ n+d n*xi)*(d n)^3)
      atTop (𝓝 1) := by
  have hd := spectralTurningScale_tendsto eta r₀ d hr₀ hdata
  let t := fun n => d n*xi/r₀ n
  have ht : Tendsto t atTop (𝓝 0) := by
    convert (hd.mul (tendsto_inv_atTop_zero.comp hr₀)).mul_const xi using 1
    · funext n
      dsimp only [t,Function.comp_def]
      ring_nf
    · simp only [mul_zero,zero_mul]
  have ht1 : Tendsto (fun n => 1+t n) atTop (𝓝 1) := by
    simpa only [add_zero] using ht.const_add 1
  have hrec : Tendsto (fun n => ((1+t n)⁻¹)^3-1) atTop (𝓝 0) := by
    simpa only [inv_one,one_pow,sub_self] using ((ht1.inv₀ (by norm_num)).pow 3).sub_const 1
  have hrate : Tendsto (fun n => |t n|+|((1+t n)⁻¹)^3-1|) atTop (𝓝 0) := by
    simpa only [abs_zero,zero_add] using ht.abs.add hrec.abs
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) _ hrate
  filter_upwards [hdata,ht1.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn htpos
  have hr : r₀ n+d n*xi ≠ 0 := by
    have he : r₀ n+d n*xi = r₀ n*(1+t n) := by
      dsimp only [t]
      field_simp [hn.1.ne']
    rw [he]
    exact mul_ne_zero hn.1.ne' htpos.ne'
  have hbound := spectralTurning_scaled_slope_bound (eta n) (r₀ n) (d n) xi
    hn.1 hn.2.1 hn.2.2.1 hr hn.2.2.2
  have he : r₀ n/(r₀ n+d n*xi) = (1+t n)⁻¹ := by
    dsimp only [t]
    field_simp [hn.1.ne',hr]
  simpa only [Real.norm_eq_abs,he,t] using hbound

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningProjectionLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual forbidden-side WKB projection converges to the Airy growing
projection, including its amplitude and logarithmic derivative correction. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_growing_projection_margin
    (h : ℝ) (b eta omega gamma r₀ d : ℕ → ℝ) (T G : ℝ) (hT : 0 < T)
    (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ eta n ∧ |gamma n| ≤ G ∧
      homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n) = 0 ∧
      (r₀ n/8+2*(eta n+99/4)/(r₀ n)^3)*(d n)^3 = 1)
    (u : ℂ × ℂ) (un : ℕ → ℂ × ℂ) (hu : spectralScalarFlux u ≠ 0)
    (hun : Tendsto un atTop (𝓝 u))
    (hmargin : (1/4 : ℝ)*spectralShellNorm (Real.sqrt (Real.sqrt T)) u ≤
      ‖spectralGrowingCoefficient (Real.sqrt (Real.sqrt T)) (1/(4*T)) u‖) :
    let P := fun n => (d n : ℂ)*spectralLiouvilleMomentum (-1) h (b n) (eta n)
      (omega n) (gamma n) (r₀ n-d n*T)
    let A := fun n => ((d n)^3*spectralLiouvilleSlope (eta n) (r₀ n-d n*T) : ℝ)
    ∀ᶠ n in atTop, (1/8 : ℝ)*spectralShellNorm (Real.sqrt ‖P n‖) (un n) ≤
      ‖((un n).2+(P n+(A n : ℂ)/(4*(P n)^2))*(un n).1)/(2*Complex.sqrt (P n))‖ := by
  dsimp only
  let P := fun n => (d n : ℂ)*spectralLiouvilleMomentum (-1) h (b n) (eta n)
    (omega n) (gamma n) (r₀ n-d n*T)
  let A := fun n => ((d n)^3*spectralLiouvilleSlope (eta n) (r₀ n-d n*T) : ℝ)
  have hP : Tendsto P atTop (𝓝 (Real.sqrt T : ℂ)) :=
    spectralTurning_negative_momentum_tendsto h b eta omega gamma r₀ d T G hT hr₀ hdata
  have hA : Tendsto A atTop (𝓝 1) := by
    simpa only [A,mul_neg,sub_eq_add_neg,mul_comm] using
      spectralTurning_scaled_slope_tendsto eta r₀ d (-T) hr₀
        (hdata.mono (fun n hn => ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.2.2⟩))
  have hAC := (Complex.continuous_ofReal.tendsto 1).comp hA
  have hroot : Tendsto (fun n => Complex.sqrt (P n)) atTop
      (𝓝 (Real.sqrt (Real.sqrt T) : ℂ)) := by
    have he : Complex.sqrt (Real.sqrt T : ℂ) = (Real.sqrt (Real.sqrt T) : ℂ) :=
      Complex.sqrt_of_nonneg (by exact_mod_cast Real.sqrt_nonneg T)
    simpa only [he,Function.comp_def] using
      (Complex.continuousAt_sqrt (Or.inl (by simp))).tendsto.comp hP
  have hk : Tendsto (fun n => Real.sqrt ‖P n‖) atTop (𝓝 (Real.sqrt (Real.sqrt T))) := by
    simpa only [Function.comp_def,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg T)] using
      (Real.continuous_sqrt.tendsto ‖(Real.sqrt T : ℂ)‖).comp hP.norm
  have hsT : (Real.sqrt T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hT).ne'
  have hsquare : (Real.sqrt T : ℂ)^2 = (T : ℂ) := by exact_mod_cast Real.sq_sqrt hT.le
  have hB : Tendsto (fun n => P n+(A n : ℂ)/(4*(P n)^2)) atTop
      (𝓝 (((Real.sqrt (Real.sqrt T))^2+1/(4*T) : ℝ) : ℂ)) := by
    have hlim := hP.add (hAC.div ((hP.pow 2).const_mul 4) (mul_ne_zero (by norm_num) (pow_ne_zero _ hsT)))
    simpa only [Function.comp_def,Pi.div_apply,hsquare,Real.sq_sqrt (Real.sqrt_nonneg T),
      Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat] using hlim
  exact spectralGrowingCoefficient_eventual_margin (Real.sqrt (Real.sqrt T)) (1/(4*T))
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hT)) u hu hmargin
    (fun n => Real.sqrt ‖P n‖) (fun n => Complex.sqrt (P n))
    (fun n => P n+(A n : ℂ)/(4*(P n)^2)) un hk hroot hB hun

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningAiryProjection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Nonzero limiting flux supplies a fixed growing-mode margin for the
actual rescaled WKB projection at every sufficiently late fixed Airy point. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_eventual_growing_projection
    (h : ℝ) (b eta omega gamma r₀ d : ℕ → ℝ) (a G : ℝ) (ha : a ≤ 1)
    (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ eta n ∧ |gamma n| ≤ G ∧
      homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n) = 0 ∧
      (r₀ n/8+2*(eta n+99/4)/(r₀ n)^3)*(d n)^3 = 1)
    (q : ℕ → ℝ → ℂ × ℂ) (p : ℝ → ℂ × ℂ) (hp : Continuous p)
    (hpD : ∀ t, a ≤ t → HasDerivAt p (spectralScalarField (-(t : ℂ)) (p t)) t)
    (hpJ : spectralScalarFlux (p 1) ≠ 0)
    (hlim : ∀ c : ℝ, TendstoUniformlyOn
      (fun n => spectralTurningAiryState (r₀ n) (d n) (Real.sqrt (d n)) (q n)) p atTop (Icc a c)) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ n in atTop,
      let u := spectralTurningAiryState (r₀ n) (d n) (Real.sqrt (d n)) (q n) T
      let P := (d n : ℂ)*spectralLiouvilleMomentum (-1) h (b n) (eta n)
        (omega n) (gamma n) (r₀ n-d n*T)
      let A := ((d n)^3*spectralLiouvilleSlope (eta n) (r₀ n-d n*T) : ℝ)
      (1/8 : ℝ)*spectralShellNorm (Real.sqrt ‖P‖) u ≤
        ‖(u.2+(P+(A : ℂ)/(4*P^2))*u.1)/(2*Complex.sqrt P)‖ := by
  have hmargin := spectralAiry_eventual_growing_margin p 1 le_rfl hp.continuousOn
    (fun t ht => hpD t (ha.trans ht)) hpJ
  filter_upwards [hmargin,eventually_ge_atTop (1 : ℝ)] with T hTmargin hT
  have hTp : 0 < T := by linarith
  have hJT : spectralScalarFlux (p T) ≠ 0 := by
    rw [spectralScalarFlux_const 1 T p (fun t => -t) hp.continuousOn
      (fun t ht => by simpa only [Complex.ofReal_neg] using hpD t (ha.trans ht.1.le))
      T ⟨hT,le_rfl⟩]
    exact hpJ
  exact spectralTurning_growing_projection_margin h b eta omega gamma r₀ d T G hTp hr₀ hdata
    (p T) (fun n => spectralTurningAiryState (r₀ n) (d n) (Real.sqrt (d n)) (q n) T)
    hJT ((hlim T).tendsto_at ⟨ha.trans hT,le_rfl⟩) hTmargin

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningProjectionIdentity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact identification of the rescaled growing projection with the
physical WKB coefficient at the forbidden endpoint. -/

namespace DefocusingNLS

theorem spectralTurning_sqrt_momentum_scale (d : ℝ) (p : ℂ)
    (hd : 0 < d) (hp : 0 < p.re) :
    Complex.sqrt ((d : ℂ)*p) = (Real.sqrt d : ℂ)*Complex.sqrt p := by
  have hs : (Real.sqrt d : ℂ)^2 = (d : ℂ) := by exact_mod_cast Real.sq_sqrt hd.le
  simpa only [hs] using spectralComplexSqrt_scale (Real.sqrt d) (Real.sqrt_pos.mpr hd) p hp

theorem spectralTurning_projection_identity (d g : ℝ) (p : ℂ) (u : ℂ × ℂ)
    (hd : 0 < d) (hp : 0 < p.re) :
    let v := (u.1/(Real.sqrt d : ℂ),-(Real.sqrt d : ℂ)*u.2)
    (v.2+((d : ℂ)*p+((d^3*g : ℝ) : ℂ)/(4*((d : ℂ)*p)^2))*v.1)/
      (2*Complex.sqrt ((d : ℂ)*p)) =
      spectralScalarWronskian ((Complex.sqrt p)⁻¹,
        (p+(g : ℂ)/(4*p^2))*(Complex.sqrt p)⁻¹) u/(-2) := by
  dsimp only
  have hpn : p ≠ 0 := by intro he; simp only [he,Complex.zero_re] at hp <;> linarith
  have hs : (Real.sqrt d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd).ne'
  have hdn : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hps := spectralComplexSqrt_ne_zero p hpn
  have hsq : (Real.sqrt d : ℂ)^2 = (d : ℂ) := by exact_mod_cast Real.sq_sqrt hd.le
  rw [spectralTurning_sqrt_momentum_scale d p hd hp]
  dsimp only [spectralScalarWronskian]
  push_cast
  rw [← hsq]
  field_simp [hs,hpn,hps] <;> ring

theorem spectralTurning_projection_norm_scale (d : ℝ) (p : ℂ) (u : ℂ × ℂ)
    (hd : 0 < d) (hp : p ≠ 0) :
    spectralShellNorm (Real.sqrt ‖(d : ℂ)*p‖)
      (u.1/(Real.sqrt d : ℂ),-(Real.sqrt d : ℂ)*u.2) =
      spectralShellNorm (Real.sqrt ‖p‖) u := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,Real.sqrt_mul hd.le]
  exact spectralShellNorm_scale (Real.sqrt d) (Real.sqrt ‖p‖)
    (Real.sqrt_pos.mpr hd) (Real.sqrt_pos.mpr (norm_pos_iff.mpr hp)) u

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningPhysicalMargin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The limiting Airy growing mode is exactly the physical outgoing WKB
coefficient at the forbidden edge of the turning interval. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_physical_growing_margin
    (h : ℝ) (b eta omega gamma r₀ d : ℕ → ℝ) (a G : ℝ) (ha : a ≤ 1)
    (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ eta n ∧ |gamma n| ≤ G ∧
      homogeneousSpectralLocalizationFrequency h (b n) (eta n) (omega n) (r₀ n) = 0 ∧
      (r₀ n/8+2*(eta n+99/4)/(r₀ n)^3)*(d n)^3 = 1)
    (q : ℕ → ℝ → ℂ × ℂ) (p : ℝ → ℂ × ℂ) (hp : Continuous p)
    (hpD : ∀ t, a ≤ t → HasDerivAt p (spectralScalarField (-(t : ℂ)) (p t)) t)
    (hpJ : spectralScalarFlux (p 1) ≠ 0)
    (hlim : ∀ c : ℝ, TendstoUniformlyOn
      (fun n => spectralTurningAiryState (r₀ n) (d n) (Real.sqrt (d n)) (q n)) p atTop (Icc a c)) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ n in atTop,
      let c := r₀ n-d n*T
      let P := spectralLiouvilleMomentum (-1) h (b n) (eta n) (omega n) (gamma n) c
      let D := ((Complex.sqrt P)⁻¹,
        (P+(spectralLiouvilleSlope (eta n) c : ℂ)/(4*P^2))*(Complex.sqrt P)⁻¹)
      (1/8 : ℝ)*spectralShellNorm (Real.sqrt ‖P‖) (q n c) ≤
        ‖spectralScalarWronskian D (q n c)/(-2)‖ := by
  have hmargin := spectralTurning_eventual_growing_projection h b eta omega gamma r₀ d a G
    ha hr₀ hdata q p hp hpD hpJ hlim
  filter_upwards [hmargin,eventually_gt_atTop (0 : ℝ)] with T hTm hT
  have hP := spectralTurning_negative_momentum_tendsto h b eta omega gamma r₀ d T G hT hr₀ hdata
  have hre := ((Complex.continuous_re.tendsto (Real.sqrt T : ℂ)).comp hP).eventually
    (lt_mem_nhds (Real.sqrt_pos.mpr hT))
  filter_upwards [hTm,hdata,hre] with n hn hdn hren
  let P := spectralLiouvilleMomentum (-1) h (b n) (eta n) (omega n) (gamma n) (r₀ n-d n*T)
  let u := q n (r₀ n-d n*T)
  have hd : 0 < d n := by
    apply lt_of_le_of_ne hdn.2.1
    intro he
    have hs := hdn.2.2.2.2.2
    rw [← he] at hs
    norm_num at hs
  have hPre : 0 < P.re := by
    change 0 < ((d n : ℂ)*P).re at hren
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hren
    nlinarith
  have hPn : P ≠ 0 := by intro he; rw [he] at hPre; norm_num at hPre
  have hn' : (1/8 : ℝ)*spectralShellNorm (Real.sqrt ‖(d n : ℂ)*P‖)
      (u.1/(Real.sqrt (d n) : ℂ),-(Real.sqrt (d n) : ℂ)*u.2) ≤
      ‖((-(Real.sqrt (d n) : ℂ)*u.2)+((d n : ℂ)*P+
        (((d n)^3*spectralLiouvilleSlope (eta n) (r₀ n-d n*T) : ℝ) : ℂ)/(4*((d n : ℂ)*P)^2))*
          (u.1/(Real.sqrt (d n) : ℂ)))/(2*Complex.sqrt ((d n : ℂ)*P))‖ := by
    simpa only [spectralTurningAiryState,spectralScalarReflect,spectralTurningState,
      zero_add,zero_sub,mul_neg,neg_mul,sub_eq_add_neg,P,u] using hn
  rw [spectralTurning_projection_norm_scale (d n) P u hd hPn,
    spectralTurning_projection_identity (d n) (spectralLiouvilleSlope (eta n) (r₀ n-d n*T)) P u hd hPre] at hn'
  exact hn'

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTurningOutgoingConnection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual normalized outgoing solutions cross the turning region with a
uniformly nonzero physical growing WKB coefficient. No Airy solution or
matching coefficient is assumed as input. -/

open Set Filter Topology
namespace DefocusingNLS

theorem spectralTurning_outgoing_growing_connection_oai
    (ell : ℕ → ℕ) (h : ℝ) (b omega gamma r₀ d E : ℕ → ℝ) (R : ℝ)
    (hh : h^2 = 1) (hR : 0 < R) (hr₀ : Tendsto r₀ atTop atTop)
    (hdata : ∀ᶠ n in atTop, 0 < r₀ n ∧ 0 ≤ d n ∧ 0 ≤ b n ∧ b n ≤ 1 ∧
      |gamma n| ≤ 8 ∧ 2*r₀ n ≤ E n ∧
      (E n)^2 = 256*max ((ell n : ℝ)+1) (omega n) ∧
      homogeneousSpectralLocalizationFrequency h (b n)
        ((ell n : ℝ)*(ell n+10)) (omega n) (r₀ n) = 0 ∧
      spectralLiouvilleSlope ((ell n : ℝ)*(ell n+10)) (r₀ n)*(d n)^3 = 1) :
    ∃ (q : ℕ → ℝ → ℂ × ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ᶠ n in atTop, Continuous (q n) ∧
        q n (E n) = spectralOscillatoryData h (Real.sqrt (Real.sqrt
          (homogeneousSpectralLocalizationFrequency h (b n)
            ((ell n : ℝ)*(ell n+10)) (omega n) (E n)))) ∧
        spectralScalarFlux (q n (E n)) = h ∧
        ∀ t ∈ Icc R (E n), HasDerivAt (q n) (spectralScalarField
          ((homogeneousSpectralLocalizationFrequency h (b n)
            ((ell n : ℝ)*(ell n+10)) (omega n) t : ℂ)+Complex.I*(gamma n : ℂ))
          (q n t)) t) ∧
      ∀ᶠ T : ℝ in atTop, ∀ᶠ n in atTop,
        let c := r₀ (φ n)-d (φ n)*T
        let P := spectralLiouvilleMomentum (-1) h (b (φ n)) ((ell (φ n) : ℝ)*(ell (φ n)+10))
          (omega (φ n)) (gamma (φ n)) c
        let D := ((Complex.sqrt P)⁻¹,
          (P+(spectralLiouvilleSlope ((ell (φ n) : ℝ)*(ell (φ n)+10)) c : ℂ)/(4*P^2))*
            (Complex.sqrt P)⁻¹)
        (1/8 : ℝ)*spectralShellNorm (Real.sqrt ‖P‖) (q (φ n) c) ≤
          ‖spectralScalarWronskian D (q (φ n) c)/(-2)‖ := by
  obtain ⟨M,q,φ,p,hM,hφ,hp,hq,hpD,hflux,hlim⟩ := spectralTurning_outgoing_airy_nonzero
    ell h b omega gamma r₀ d E R hh hR hr₀ hdata
  have hpJ : spectralScalarFlux (p 1) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hflux
    exact (not_le_of_gt (half_pos spectralTurningFluxBase_pos)) hflux
  have hsample : ∀ᶠ n in atTop, 0 < r₀ (φ n) ∧ 0 ≤ d (φ n) ∧
      0 ≤ (ell (φ n) : ℝ)*(ell (φ n)+10) ∧ |gamma (φ n)| ≤ 8 ∧
      homogeneousSpectralLocalizationFrequency h (b (φ n))
        ((ell (φ n) : ℝ)*(ell (φ n)+10)) (omega (φ n)) (r₀ (φ n)) = 0 ∧
      (r₀ (φ n)/8+2*((ell (φ n) : ℝ)*(ell (φ n)+10)+99/4)/(r₀ (φ n))^3)*(d (φ n))^3 = 1 := by
    filter_upwards [hφ.tendsto_atTop.eventually hdata] with n hn
    exact ⟨hn.1,hn.2.1,by positivity,hn.2.2.2.2.1,
      hn.2.2.2.2.2.2.2.1,hn.2.2.2.2.2.2.2.2⟩
  refine ⟨q,φ,hφ,hq,?_⟩
  exact spectralTurning_physical_growing_margin h (fun n => b (φ n))
    (fun n => (ell (φ n) : ℝ)*(ell (φ n)+10)) (fun n => omega (φ n))
    (fun n => gamma (φ n)) (fun n => r₀ (φ n)) (fun n => d (φ n)) (-M) 8
    (by linarith) (hr₀.comp hφ.tendsto_atTop) hsample (fun n => q (φ n)) p hp hpD hpJ hlim

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.spectralTurning_outgoing_growing_connection_oai := @OAI.DefocusingNLS.spectralTurning_outgoing_growing_connection_oai
