-- Prove2me | solution 1 for OAI.DefocusingNLS.radialMatchedSource_second_test
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:41:57.047896+00:00
-- url     : https://prove2.me/submissions/53fa78a3-9141-477e-8398-b761061da9dd

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Basic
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
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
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
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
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
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Contracting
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
import Definitions.hex_6e.hex_47.Def_OAIQ533NLSB009
import Definitions.hex_d1.hex_a7.Def_OAIQ533NLSB010
import Theorems.hex_ef.hex_a8.Thm_OAI_DefocusingNLS_SpectralPenaltyFamily_penaltyComplexForm_second_classical
import Theorems.hex_74.hex_cf.Thm_OAI_DefocusingNLS_spectralLowerOrder_second_classical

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialWeightedFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact weighted velocity divergence identity for the true stationary profile. -/

namespace DefocusingNLS
open ProfileCertificate
open Set
open scoped ContDiff

theorem radialWeightedFlux_hasDerivAt (m : ℕ) (a b r : ℝ) (hr : r ≠ 0)
    (Q : ℝ → ℂ) (hQ : DifferentiableAt ℝ Q r)
    (hD : DifferentiableAt ℝ (deriv Q) r)
    (hEq : deriv (deriv Q) r+(11/r : ℝ)*deriv Q r+
      Complex.I*((r/2 : ℝ)*deriv Q r+(a : ℂ)*Q r)+(b : ℂ)*Q r=
        oddPowerNonlinearity m (Q r)) :
    HasDerivAt (radialWeightedFlux Q)
      ((6-2*a)*Complex.normSq (Q r)-11/r*radialWeightedFlux Q r) r := by
  have hμ : HasDerivAt (fun t => Complex.normSq (Q t))
      (2*(star (Q r)*deriv Q r).re) r := by
    have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r
      (hQ.hasDerivAt.star.mul hQ.hasDerivAt)
    refine (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
    · beta_reduce
      simp [Complex.normSq_apply,Complex.mul_re]
    · simp [Complex.mul_re]
      ring
  have hJ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r
    (hQ.hasDerivAt.star.mul hD.hasDerivAt)
  have hF := (((hasDerivAt_id r).div_const 2).mul hμ).add (hJ.const_mul 2)
  change HasDerivAt (radialWeightedFlux Q) _ r at hF
  apply hF.congr_deriv
  have hi := congrArg Complex.im (congrArg (fun z : ℂ => star (Q r)*z) hEq)
  rw [oddPowerNonlinearity_eq] at hi
  simp only [Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.add_im,
    Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_add,add_zero,sub_zero,zero_sub] at hi
  simp only [radialWeightedFlux,Complex.normSq_apply,Complex.imCLM_apply,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,id_eq]
  field_simp [hr] at hi ⊢
  nlinarith [hi]

theorem radialMatchedWeightedFlux_hasDerivAt (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (radialWeightedFlux (radialMatchedProfile n z))
      ((6-2*radialShootingA n)*Complex.normSq (radialMatchedProfile n z r)-
        11/r*radialWeightedFlux (radialMatchedProfile n z) r) r := by
  have hs := ((radialMatchedProfile_contDiffOn n z hX hz) r hr).contDiffAt
    (Ioi_mem_nhds hr)
  apply radialWeightedFlux_hasDerivAt (n+radialInnerShootingThreshold)
    (radialShootingA n) (radialShootingB (profileMatchingParameter z)) r hr.ne' _
    (hs.differentiableAt (by simp))
    ((hs.derivWithin (m := 1) (by first | simp | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).differentiableAt (by simp))
  exact radialMatchedProfile_stationary n z hX hz r hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialWeightedFluxIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
attribute [-simp] _root_.OAI.DefocusingNLS.schwartzOddPower_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weighted radial velocity is the exact positive mass average. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem radialWeightedFlux_average (m : ℕ) (a b R : ℝ) (hR : 0 < R)
    (Q : ℝ → ℂ) (hQ : ContinuousOn Q (Icc 0 R))
    (hD : ContinuousOn (deriv Q) (Icc 0 R))
    (hQd : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ Q r)
    (hDD : ∀ r ∈ Ioo 0 R, DifferentiableAt ℝ (deriv Q) r)
    (hEq : ∀ r ∈ Ioo 0 R,
      deriv (deriv Q) r+(11/r : ℝ)*deriv Q r+
        Complex.I*((r/2 : ℝ)*deriv Q r+(a : ℂ)*Q r)+(b : ℂ)*Q r=
          oddPowerNonlinearity m (Q r)) :
    radialWeightedFlux Q R=(6-2*a)*R*radialAverage (fun t => Complex.normSq (Q t)) R := by
  let F := fun r : ℝ => r^11*radialWeightedFlux Q r
  have hμ : ContinuousOn (fun t => Complex.normSq (Q t)) (Icc 0 R) :=
    Complex.continuous_normSq.comp_continuousOn hQ
  have hc : ContinuousOn F (Icc 0 R) := by
    dsimp only [F,radialWeightedFlux]
    fun_prop
  have hd (r : ℝ) (hr : r ∈ Ioo 0 R) :
      HasDerivAt F ((6-2*a)*(Complex.normSq (Q r)*r^11)) r := by
    have hh := ((hasDerivAt_id r).pow 11).mul
      (radialWeightedFlux_hasDerivAt m a b r hr.1.ne' Q (hQd r hr) (hDD r hr) (hEq r hr))
    apply hh.congr_deriv
    dsimp only [id_eq,Pi.pow_apply]
    field_simp [hr.1.ne']
    ring
  have hsrc : ContinuousOn (fun r : ℝ => (6-2*a)*(Complex.normSq (Q r)*r^11))
      (Icc 0 R) := continuousOn_const.mul (hμ.mul (continuous_id.pow 11).continuousOn)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hc hd
    (hsrc.intervalIntegrable_of_Icc hR.le)
  have he : R^11*radialWeightedFlux Q R=
      (6-2*a)*(R^12*radialAverage (fun t => Complex.normSq (Q t)) R) := by
    rw [radialAverage_scaling,← intervalIntegral.integral_const_mul]
    simpa only [F,zero_pow (by norm_num : 11 ≠ 0),zero_mul,sub_zero] using hi.symm
  apply mul_left_cancel₀ (pow_ne_zero 11 hR.ne')
  rw [he]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedVelocity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The mass-average velocity formula for the actual matched profile. -/

open Set Filter
open scoped ContDiff
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedProfile_deriv_eq_inner (n : ℕ) (z : ProfileMatchingBall)
    (r : ℝ) (hr : r < innerBoundaryRadius) :
    deriv (radialMatchedProfile n z) r=
      deriv (radialShootingInnerComplex n (profileMatchingParameter z)) r := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Iio_mem_nhds hr] with t ht
  exact ite_eq_left ht.le

theorem radialMatchedProfile_derivative_continuousOn (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) :
    ContinuousOn (deriv (radialMatchedProfile n z)) (Icc 0 R) := by
  intro r hr
  rcases hr.1.eq_or_lt with he | hp
  · subst r
    have hB : 0 < innerBoundaryRadius := by linarith [innerBoundaryRadius_bounds.1]
    have hI := radialShootingInner_derivative_continuousOn n (profileMatchingParameter z)
      0 (show (0 : ℝ) ∈ Icc 0 innerBoundaryRadius from ⟨le_rfl,hB.le⟩)
    have hN : Icc (0 : ℝ) innerBoundaryRadius ∈ nhdsWithin 0 (Icc 0 R) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hB)] with t ht htB
      exact ⟨ht.1,htB.le⟩
    apply (hI.mono_of_mem_nhdsWithin hN).congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hB)] with t ht
      exact radialMatchedProfile_deriv_eq_inner n z t ht
    · exact radialMatchedProfile_deriv_eq_inner n z 0 hB
  · have hs := ((radialMatchedProfile_contDiffOn n z hX hz) r hp).contDiffAt
      (Ioi_mem_nhds hp)
    exact (hs.derivWithin (m := 0) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).continuousAt.continuousWithinAt

theorem radialMatchedWeightedFlux_average (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (hR : 0 < R) :
    radialWeightedFlux (radialMatchedProfile n z) R=
      (6-2*radialShootingA n)*R*
        radialAverage (fun t => Complex.normSq (radialMatchedProfile n z t)) R := by
  apply radialWeightedFlux_average (n+radialInnerShootingThreshold)
    (radialShootingA n) (radialShootingB (profileMatchingParameter z)) R hR
  · exact (radialMatchedProfile_differentiable n z hX hz).continuous.continuousOn
  · exact radialMatchedProfile_derivative_continuousOn n z hX hz R
  · intro r hr
    exact radialMatchedProfile_differentiable n z hX hz r
  · intro r hr
    have hs := ((radialMatchedProfile_contDiffOn n z hX hz) r hr.1).contDiffAt
      (Ioi_mem_nhds hr.1)
    exact (hs.derivWithin (m := 1) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  · intro r hr
    exact radialMatchedProfile_stationary n z hX hz r hr.1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorVelocity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exterior velocity and deformation depend only on the canonical logarithmic jet. -/

namespace DefocusingNLS
open ProfileCertificate

theorem complex_logDerivative_re (q d : ℂ) :
    (d/q).re=(star q*d).re/Complex.normSq q := by
  simp only [Complex.div_re,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

theorem complex_logDerivative_im (q d : ℂ) :
    (d/q).im=(star q*d).im/Complex.normSq q := by
  simp only [Complex.div_im,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialShootingInnerAverage
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual inner profile obeys the regular complex derivative integral. -/

open Set
namespace DefocusingNLS

theorem radialShootingInner_derivative_zero (n : ℕ) (w : RadialShootingDisk) :
    deriv (radialShootingInnerComplex n w) 0=0 := by
  have hH := radialShootingInnerAmplitude_spec n w
  have hh := radial_coupled_polar_deriv (radialShootingInnerData n w)
    (radialShootingInnerAmplitude n w) hH 0
    ⟨le_rfl,by rw [radialShootingInnerData_R]; linarith [innerBoundaryRadius_bounds.1]⟩
  rw [radialShootingInnerData_R] at hh
  change deriv (radialShootingInnerComplex n w) 0=_ at hh
  rw [hh]
  simp [radialPolarSlope,hH.2.2.2.1.deriv,radialPhaseSpeed,radialVelocity]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialPressureContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity of the pressure and its transport, including the regular origin. -/

open Set
namespace DefocusingNLS
open ProfileCertificate

theorem radialComplexNormSq_hasDerivAt (Q : ℝ → ℂ) (r : ℝ)
    (hQ : DifferentiableAt ℝ Q r) :
    HasDerivAt (fun t => Complex.normSq (Q t)) (2*(star (Q r)*deriv Q r).re) r := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r
    (hQ.hasDerivAt.star.mul hQ.hasDerivAt)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    simp [Complex.normSq_apply,Complex.mul_re]
  · simp only [Complex.reCLM_apply,Complex.add_re,Complex.mul_re,
      Complex.star_def,Complex.conj_re,Complex.conj_im]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeightedPairing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact scalar integrands of the completed weighted harmonic form. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralL2ComplexMultiplier_pairing (μ : Measure ℝ) (q : ℝ → ℝ)
    (hq : AEStronglyMeasurable q μ) (M : ℝ) (hb : ∀ᵐ r ∂μ, ‖q r‖ ≤ M)
    (u v : Lp ℂ 2 μ) :
    inner ℂ v (spectralL2ComplexMultiplier μ q hq M hb u)=
      ∫ r, star (v r)*(q r • u r) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spectralL2ComplexMultiplier_ae μ q hq M hb u] with r hr
  rw [RCLike.inner_apply',hr]
  rfl

theorem spectralL2ComplexMultiplier_pairing_test (μ : Measure ℝ) (q : ℝ → ℝ)
    (hq : AEStronglyMeasurable q μ) (M : ℝ) (hb : ∀ᵐ r ∂μ, ‖q r‖ ≤ M)
    (u v : Lp ℂ 2 μ) (f : ℝ → ℂ) (hv : v =ᵐ[μ] f) :
    inner ℂ v (spectralL2ComplexMultiplier μ q hq M hb u)=
      ∫ r, star (f r)*(q r • u r) ∂μ := by
  rw [spectralL2ComplexMultiplier_pairing]
  apply integral_congr_ae
  filter_upwards [hv] with r hr
  rw [hr]

theorem spectralHarmonicValue_smooth_ae (ell : ℕ) (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f)
      =ᵐ[radialPressureMeasure R] f :=
  spectralRadialSmoothValue_ae R f

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedFluxLimit
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The transport coefficient converges by its mass-average identity, including
the origin; no derivative convergence across the pressure layer is used. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedWeightedFlux_average_nonneg (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hm : radialMatchingMap n z=0) (r : ℝ) (hr : 0 ≤ r) :
    radialWeightedFlux (radialMatchedProfile n z) r=
      (6-2*radialShootingA n)*(r*
        radialAverage (fun t => ‖radialMatchedProfile n z t‖^2) r) := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    have hd := radialMatchedProfile_deriv_eq_inner n z 0
      (show 0 < innerBoundaryRadius by linarith [innerBoundaryRadius_bounds.1])
    rw [radialShootingInner_derivative_zero] at hd
    simp [radialWeightedFlux,hd]
  · simpa only [Complex.sq_norm,mul_assoc] using
      radialMatchedWeightedFlux_average n z hX hm r hp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLowerOrderOperator
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The lower-order weak operator from volume and boundary observations.
The two real multipliers are the mass and weighted radial flux. The boundary
operator contains the outgoing Robin matrix and its transport correction. -/

open InnerProductSpace
namespace DefocusingNLS

theorem spectralPairRiesz_inner {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : E →L[ℂ] F × F) (x : E) (y : F × F) :
    inner ℂ x (spectralPairRiesz A y)=
      inner ℂ (A x).1 y.1+inner ℂ (A x).2 y.2 := by
  simp only [spectralPairRiesz,add_apply,
    ContinuousLinearMap.comp_apply,inner_add_right,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralAngularComplexIntegral
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_inner _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The angular term uses r^9 dr while the radial terms use r^11 dr. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectral_angular_complex_integral (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℂ) :
    (∫ r, f r ∂spectralAngularMeasure R)=∫ r in (0 : ℝ)..R, (r : ℂ)^9*f r := by
  unfold spectralAngularMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
    intervalIntegral.integral_of_le hR]
  calc
    _ = ∫ r in Icc (0 : ℝ) R, (r : ℂ)^9*f r := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro r hr
      change (ENNReal.ofReal ((max r 0)^9)).toReal • f r=(r : ℂ)^9*f r
      rw [ENNReal.toReal_ofReal (by positivity),max_eq_left hr.1]
      simp only [Complex.real_smul,Complex.ofReal_pow]
    _ = _ := integral_Icc_eq_integral_Ioc

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSecondTest
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The second scalar equation may be tested across the constrained core boundary. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralSecondTest_values (ell : ℕ) (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicPairValues ell R (spectralSecondTest ell R f)=
      (0,spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f)) := by
  change (spectralHarmonicValue ell R 0,_)=_
  rw [map_zero]
  rfl

theorem spectralSecondTest_traces (ell : ℕ) (R : ℝ) (hR : 0 < R) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicPairTraces ell R hR (spectralSecondTest ell R f)=(0,f R) := by
  change (spectralRadialTrace R hR 0,
    spectralRadialTrace R hR (spectralRadialSmoothEmbedding R f))=_
  rw [map_zero,spectralRadialTrace_smooth]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLogGaugeCoefficients
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The complex logarithmic coefficients equal the real mass and transport coefficients. -/

namespace DefocusingNLS

theorem spectralLogGauge_mass (q dq : ℂ) :
    dq/q+star dq/star q=((2*(star q*dq).re/Complex.normSq q : ℝ) : ℂ) := by
  have hs : star (dq/q)=star dq/star q := by simp only [star_div₀]
  rw [show 2*(star q*dq).re/Complex.normSq q=2*((star q*dq).re/Complex.normSq q) by ring,
    ← hs,← complex_logDerivative_re]
  generalize dq/q=v
  apply Complex.ext <;> simp
  ring

theorem spectralLogGauge_transport (q dq : ℂ) (r : ℝ) :
    (r : ℂ)/2-Complex.I*(dq/q-star dq/star q)=
      ((r/2+2*(star q*dq).im/Complex.normSq q : ℝ) : ℂ) := by
  have hs : star (dq/q)=star dq/star q := by simp only [star_div₀]
  rw [show 2*(star q*dq).im/Complex.normSq q=2*((star q*dq).im/Complex.normSq q) by ring,
    ← hs,← complex_logDerivative_im]
  generalize dq/q=v
  apply Complex.ext <;> simp
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedGaugeCoefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The coefficients of the actual gauge equation are precisely those of the weak pencil. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedGauge_coefficients (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (r : ℝ) (hr : 0 < r) :
    let Q := radialMatchedEvenProfile n z
    let μ := radialMatchedMassFunction n z
    let A := radialMatchedTransportFunction n z
    HasDerivAt μ (2*(star (Q r)*deriv Q r).re) r ∧
    HasDerivAt A ((6-2*radialShootingA n)*μ r-11/r*A r) r ∧
    (deriv Q r/Q r+star (deriv Q r)/star (Q r)=
      ((2*(star (Q r)*deriv Q r).re : ℝ) : ℂ)/(μ r : ℂ)) ∧
    ((r : ℂ)/2-Complex.I*(deriv Q r/Q r-star (deriv Q r)/star (Q r))=
      (A r : ℂ)/(μ r : ℂ)) := by
  dsimp only
  have he := radialMatchedEvenProfile_eventuallyEq n z r hr
  have hμ : HasDerivAt (radialMatchedMassFunction n z)
      (2*(star (radialMatchedProfile n z r)*deriv (radialMatchedProfile n z) r).re) r := by
    have h := radialComplexNormSq_hasDerivAt (radialMatchedProfile n z) r
      (radialMatchedProfile_differentiable n z hX hz r)
    apply h.congr_of_eventuallyEq
    exact Eventually.of_forall (fun t => Complex.sq_norm (radialMatchedProfile n z t))
  have hAeq (t : ℝ) (ht : 0 < t) : radialMatchedTransportFunction n z t=
      radialWeightedFlux (radialMatchedProfile n z) t :=
    (radialMatchedWeightedFlux_average_nonneg n z hX hz t ht.le).symm
  have hA := (radialMatchedWeightedFlux_hasDerivAt n z hX hz r hr).congr_of_eventuallyEq
    (show radialMatchedTransportFunction n z =ᶠ[𝓝 r] radialWeightedFlux (radialMatchedProfile n z) from by
      filter_upwards [Ioi_mem_nhds hr] with t ht
      exact hAeq t ht)
  have hm : radialMatchedMassFunction n z r=Complex.normSq (radialMatchedEvenProfile n z r) := by
    rw [he.eq_of_nhds]
    exact Complex.sq_norm _
  have hmn : radialMatchedMassFunction n z r ≠ 0 := by
    rw [hm]
    exact (Complex.normSq_pos.mpr (radialMatchedEvenProfile_ne_zero n z hX r)).ne'
  have hAvalue : radialMatchedTransportFunction n z r=
      r/2*Complex.normSq (radialMatchedEvenProfile n z r)+
        2*(star (radialMatchedEvenProfile n z r)*deriv (radialMatchedEvenProfile n z) r).im := by
    rw [hAeq r hr]
    simp only [radialWeightedFlux,he.eq_of_nhds,he.deriv_eq]
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [he.eq_of_nhds,he.deriv_eq] using hμ
  · simpa only [← hAeq r hr,radialMatchedMassFunction,Complex.sq_norm] using hA
  · rw [spectralLogGauge_mass,← hm]
    push_cast
    rfl
  · rw [spectralLogGauge_transport,hAvalue,← hm]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hmn]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClassicalFluxTesting
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The radial divergence equation yields its weak identity including the outer trace. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralClassicalFlux_test (R : ℝ) (hR : 0 ≤ R) (F H : ℝ → ℂ)
    (hF : ContinuousOn F (Icc 0 R)) (hH : ContinuousOn H (Icc 0 R))
    (hD : ∀ r ∈ Ioo 0 R, HasDerivAt F (H r) r) (h0 : F 0=0)
    (φ : 𝓢(ℝ,ℂ)) :
    (∫ r in (0 : ℝ)..R, star (deriv φ r)*F r)+
      (∫ r in (0 : ℝ)..R, star (φ r)*H r)=star (φ R)*F R := by
  have he : (∫ r in (0 : ℝ)..R, star (φ r)*H r)=
      star (φ R)*F R-star (φ 0)*F 0-
        ∫ r in (0 : ℝ)..R, star (deriv φ r)*F r := by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    · simpa only [uIcc_of_le hR] using φ.continuous.star.continuousOn (s := Icc 0 R)
    · simpa only [uIcc_of_le hR] using hF
    · intro r _
      exact (φ.hasDerivAt r).star
    · intro r hr
      exact hD r (by simpa only [min_eq_left hR,max_eq_right hR] using hr)
    · exact ((SchwartzMap.derivCLM ℂ ℂ φ).continuous.star).intervalIntegrable 0 R
    · exact hH.intervalIntegrable_of_Icc hR
  rw [h0,mul_zero,sub_zero] at he
  linear_combination he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRepresentativeTrace
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The positive-radius representative agrees with the completed outer trace. -/

namespace DefocusingNLS

theorem spectralRadialRepresentative_trace (R : ℝ) (hR : 0 < R)
    (u : SpectralRadialEnergy R) :
    spectralRadialRepresentative R hR u R=spectralRadialTrace R hR u := by
  have hnorm : ‖spectralPrimitiveKernel R R hR‖^2=0 := by
    simpa only [intervalIntegral.integral_same] using spectralPrimitiveKernel_norm_sq R R hR le_rfl
  have hz : spectralPrimitiveKernel R R hR=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  rw [spectralRadialRepresentative,dite_eq_left hR]
  change spectralRadialTrace R hR u-inner ℂ (spectralPrimitiveKernel R R hR)
    (spectralRadialDerivative R u)=spectralRadialTrace R hR u
  rw [hz,inner_zero_left,sub_zero]

theorem spectralHarmonicRepresentative_trace (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicPair ell R) :
    (spectralHarmonicRepresentative ell R hR u.fst R,
      spectralHarmonicRepresentative ell R hR u.snd R)=spectralHarmonicPairTraces ell R hR u := by
  change (spectralRadialRepresentative R hR (spectralHarmonicRadialForget ell R u.fst) R,
    spectralRadialRepresentative R hR (spectralHarmonicRadialForget ell R u.snd) R)=_
  rw [spectralRadialRepresentative_trace,spectralRadialRepresentative_trace]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralObservationZero
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Vanishing positive-radius representatives annihilate the compact observation. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralHarmonicObservation_coordinates (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicPair ell R) :
    spectralHarmonicObservation ell R hR u=
      ((spectralHarmonicValue ell R u.fst,spectralHarmonicValue ell R u.snd),
        (spectralHarmonicRepresentative ell R hR u.fst R,
          spectralHarmonicRepresentative ell R hR u.snd R)) := by
  rw [spectralHarmonicRepresentative_trace]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClassicalPairing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Classical representatives and their exact completed-space test pairings. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralHarmonicValue_classical_ae (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicEnergy ell R) (f : ℝ → ℂ)
    (hf : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u r=f r) :
    spectralHarmonicValue ell R u =ᵐ[radialPressureMeasure R] f := by
  filter_upwards [spectralRadialRepresentative_ae R hR (spectralHarmonicRadialForget ell R u),
    radialPressureMeasure_ae_positive R] with r he hr
  exact he.symm.trans (hf r hr)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClassicalTestForms
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact scalar test forms for classical representatives of energy vectors. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralClassicalMultiplier_pairing (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w : SpectralHarmonicWeight R) (u : SpectralHarmonicEnergy ell R) (f : ℝ → ℂ)
    (hf : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u r=f r)
    (φ : ℝ → ℂ) (v : SpectralRadialL2 R)
    (hv : v =ᵐ[radialPressureMeasure R] φ) :
    inner ℂ v (spectralRadialWeightMultiplier R w (spectralHarmonicValue ell R u))=
      spectralClassicalRadialPairing R w.density f φ := by
  unfold spectralRadialWeightMultiplier
  rw [spectralL2ComplexMultiplier_pairing_test _ _ _ _ _ _ _ _ hv]
  apply integral_congr_ae
  filter_upwards [spectralHarmonicValue_classical_ae ell R hR u f hf] with r hr
  rw [hr]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeightedFluxBalance
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The dimension-twelve classical flux identity in the exact weighted test form. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralClassicalRadialPairing_interval (R : ℝ) (hR : 0 ≤ R)
    (q : ℝ → ℝ) (f φ : ℝ → ℂ) :
    spectralClassicalRadialPairing R q f φ=
      ∫ r in (0 : ℝ)..R, (r : ℂ)^11*star (φ r)*(q r : ℂ)*f r := by
  rw [spectralClassicalRadialPairing,spectral_radial_complex_integral R hR]
  apply intervalIntegral.integral_congr
  intro r _
  simp only [Complex.real_smul]
  ring

theorem spectralClassicalAngularPairing_interval (R : ℝ) (hR : 0 ≤ R)
    (q : ℝ → ℝ) (f φ : ℝ → ℂ) :
    spectralClassicalAngularPairing R q f φ=
      ∫ r in (0 : ℝ)..R, (r : ℂ)^9*star (φ r)*(q r : ℂ)*f r := by
  rw [spectralClassicalAngularPairing,spectral_angular_complex_integral R hR]
  apply intervalIntegral.integral_congr
  intro r _
  simp only [Complex.real_smul]
  ring

theorem spectralClassicalRadialPairing_neg_weight (R : ℝ) (q : ℝ → ℝ)
    (f φ : ℝ → ℂ) :
    spectralClassicalRadialPairing R (fun r => -q r) f φ=
      -spectralClassicalRadialPairing R q f φ := by
  unfold spectralClassicalRadialPairing
  simp only [neg_smul,mul_neg,integral_neg]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedGaugeBalance
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual matched-profile eigenmode satisfies both weighted weak balances. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS
open ProfileCertificate

theorem spectralClassicalRadialPairing_const_weight (R k : ℝ) (q : ℝ → ℝ)
    (f φ : ℝ → ℂ) :
    spectralClassicalRadialPairing R (fun r => k*q r) f φ=
      (k : ℂ)*spectralClassicalRadialPairing R q f φ := by
  unfold spectralClassicalRadialPairing
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun r => by
    simp only [Complex.real_smul,Complex.ofReal_mul]
    ring)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeClassicalSourceFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Flux derivatives for a radial source pair, including its first-chain forcing. -/

namespace DefocusingNLS

theorem spectralGaugeClassicalSourceFlux (μ A : ℝ → ℝ) (f g F G : ℝ → ℂ)
    (r dμ c : ℝ) (η lam pressure : ℂ) (hr : r ≠ 0) (hμn : μ r ≠ 0)
    (hμ : HasDerivAt μ dμ r)
    (hA : HasDerivAt A (c*μ r-11/r*A r) r)
    (hf : DifferentiableAt ℝ f r) (hg : DifferentiableAt ℝ g r)
    (hdf : DifferentiableAt ℝ (deriv f) r) (hdg : DifferentiableAt ℝ (deriv g) r)
    (heF : lam*f r+F r=-(deriv (deriv g) r+
      (11/(r : ℂ)+(dμ : ℂ)/(μ r : ℂ))*deriv g r-η/(r : ℂ)^2*g r)-
        (A r : ℂ)/(μ r : ℂ)*deriv f r)
    (heG : lam*g r+G r=deriv (deriv f) r+
      (11/(r : ℂ)+(dμ : ℂ)/(μ r : ℂ))*deriv f r-η/(r : ℂ)^2*f r-
        (A r : ℂ)/(μ r : ℂ)*deriv g r-pressure*f r) :
    HasDerivAt (spectralGaugeFirstFlux μ A f g)
      (η*(r : ℂ)^9*(μ r : ℂ)*f r+
        (r : ℂ)^11*(μ r : ℂ)*(pressure*f r+(lam-(c : ℂ))*g r+G r)) r ∧
    HasDerivAt (spectralGaugeSecondFlux μ A f g)
      (η*(r : ℂ)^9*(μ r : ℂ)*g r+
        (r : ℂ)^11*(μ r : ℂ)*(((c : ℂ)-lam)*f r-F r)) r := by
  have hpow := ((hasDerivAt_id r).ofReal_comp).pow 11
  have hfirst := hpow.mul ((hμ.ofReal_comp.mul hdf.hasDerivAt).sub
    (hA.ofReal_comp.mul hg.hasDerivAt))
  have hsecond := hpow.mul ((hμ.ofReal_comp.mul hdg.hasDerivAt).add
    (hA.ofReal_comp.mul hf.hasDerivAt))
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hμC : (μ r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμn
  constructor
  · apply hfirst.congr_deriv
    dsimp only [id_eq,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
    push_cast
    linear_combination (norm := (field_simp [hrC,hμC] <;> ring_nf))
      -(r : ℂ)^11*(μ r : ℂ)*heG
  · apply hsecond.congr_deriv
    dsimp only [id_eq,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
    push_cast
    linear_combination (norm := (field_simp [hrC,hμC] <;> ring_nf))
      (r : ℂ)^11*(μ r : ℂ)*heF

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedSourceFlux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Weighted flux equations and integration by parts for the actual Jordan source. -/

open Set
open scoped SchwartzMap
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedSource_flux (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (η lam : ℂ) (f g F G : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsRadialLogGaugeSourcePair (n+radialInnerShootingThreshold)
      (radialMatchedEvenProfile n z) η lam f g F G) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (spectralGaugeFirstFlux (radialMatchedMassFunction n z)
      (radialMatchedTransportFunction n z) f g)
      (radialMatchedForcedFirstSource n z η lam f g F G r) r ∧
    HasDerivAt (spectralGaugeSecondFlux (radialMatchedMassFunction n z)
      (radialMatchedTransportFunction n z) f g)
      (radialMatchedForcedSecondSource n z η lam f g F G r) r := by
  obtain ⟨hμ,hA,hlog,hvel⟩ := radialMatchedGauge_coefficients n z hX hz r hr
  obtain ⟨hF,hG⟩ := he r hr
  simp only [add_assoc,hlog,hvel] at hF hG
  have hμn : radialMatchedMassFunction n z r ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (radialMatchedProfile_ne_zero n z hX r hr.le))
  have h := spectralGaugeClassicalSourceFlux (radialMatchedMassFunction n z)
    (radialMatchedTransportFunction n z) f g F G r
    (2*(star (radialMatchedEvenProfile n z r)*deriv (radialMatchedEvenProfile n z) r).re)
    (6-2*radialShootingA n) η lam
    (2*((n+radialInnerShootingThreshold : ℕ) : ℂ)*
      ((‖radialMatchedEvenProfile n z r‖^(2*(n+radialInnerShootingThreshold)) : ℝ) : ℂ))
    hr.ne' hμn hμ hA
    (hf.differentiable (by norm_num) r) (hg.differentiable (by norm_num) r)
    ((hf.deriv' (n := 1)).differentiable (by norm_num) r)
    ((hg.deriv' (n := 1)).differentiable (by norm_num) r) hF hG
  simpa only [radialMatchedForcedFirstSource,radialMatchedForcedSecondSource,
    radialMatchedEvenProfile_nonneg n z r hr.le] using h

theorem radialMatchedSource_test (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (hR : 0 < R) (η lam : ℂ) (f g F G : ℝ → ℂ)
    (hF : Continuous F) (hG : Continuous G)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsRadialLogGaugeSourcePair (n+radialInnerShootingThreshold)
      (radialMatchedEvenProfile n z) η lam f g F G) (φ : 𝓢(ℝ,ℂ)) :
    (∫ r in (0 : ℝ)..R, star (deriv φ r)*spectralGaugeFirstFlux
      (radialMatchedMassFunction n z) (radialMatchedTransportFunction n z) f g r)+
      (∫ r in (0 : ℝ)..R, star (φ r)*radialMatchedForcedFirstSource n z η lam f g F G r)=
      star (φ R)*spectralGaugeFirstFlux
        (radialMatchedMassFunction n z) (radialMatchedTransportFunction n z) f g R ∧
    (∫ r in (0 : ℝ)..R, star (deriv φ r)*spectralGaugeSecondFlux
      (radialMatchedMassFunction n z) (radialMatchedTransportFunction n z) f g r)+
      (∫ r in (0 : ℝ)..R, star (φ r)*radialMatchedForcedSecondSource n z η lam f g F G r)=
      star (φ R)*spectralGaugeSecondFlux
        (radialMatchedMassFunction n z) (radialMatchedTransportFunction n z) f g R := by
  have hμ := radialMatchedMassFunction_continuous n z hX hz
  have hA := radialMatchedTransportFunction_continuous n z hX hz
  have hQ := (radialMatchedProfile_differentiable n z hX hz).continuous
  have hfc := hf.continuous
  have hgc := hg.continuous
  have hDf := hf.continuous_deriv (by norm_num)
  have hDg := hg.continuous_deriv (by norm_num)
  constructor
  · apply spectralClassicalFlux_test R hR.le _ _ _ _ _ _ φ
    · apply Continuous.continuousOn
      unfold spectralGaugeFirstFlux
      fun_prop
    · apply Continuous.continuousOn
      unfold radialMatchedForcedFirstSource
      fun_prop
    · intro r hr
      exact (radialMatchedSource_flux n z hX hz η lam f g F G hf hg he r hr.1).1
    · simp [spectralGaugeFirstFlux]
  · apply spectralClassicalFlux_test R hR.le _ _ _ _ _ _ φ
    · apply Continuous.continuousOn
      unfold spectralGaugeSecondFlux
      fun_prop
    · apply Continuous.continuousOn
      unfold radialMatchedForcedSecondSource
      fun_prop
    · intro r hr
      exact (radialMatchedSource_flux n z hX hz η lam f g F G hf hg he r hr.1).2
    · simp [spectralGaugeSecondFlux]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeightedSourceBalance
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weak flux balance retains exactly the volume forcing of a first chain. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

private theorem integral_linear_six (R : ℝ) (f₁ f₂ f₃ f₄ f₅ f₆ : ℝ → ℂ)
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃)
    (h₄ : Continuous f₄) (h₅ : Continuous f₅) (h₆ : Continuous f₆) (a b : ℂ) :
    (∫ r in (0 : ℝ)..R, f₁ r-f₂ r+a*f₃ r+f₄ r+b*f₅ r+f₆ r)=
      (∫ r in (0 : ℝ)..R, f₁ r)-(∫ r in (0 : ℝ)..R, f₂ r)+
      a*(∫ r in (0 : ℝ)..R, f₃ r)+(∫ r in (0 : ℝ)..R, f₄ r)+
      b*(∫ r in (0 : ℝ)..R, f₅ r)+(∫ r in (0 : ℝ)..R, f₆ r) := by
  rw [intervalIntegral.integral_add,intervalIntegral.integral_add,intervalIntegral.integral_add,
    intervalIntegral.integral_add,intervalIntegral.integral_sub,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem spectralWeightedFlux_first_source_balance (R : ℝ) (hR : 0 ≤ R)
    (μ A P : ℝ → ℝ) (hμ : Continuous μ) (hA : Continuous A) (hP : Continuous P)
    (f g G : ℝ → ℂ) (hG : Continuous G) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (η c lam : ℂ) (φ : 𝓢(ℝ,ℂ))
    (hflux :
      (∫ r in (0 : ℝ)..R, star (deriv φ r)*spectralGaugeFirstFlux μ A f g r)+
      (∫ r in (0 : ℝ)..R, star (φ r)*
        (η*(r : ℂ)^9*(μ r : ℂ)*f r+
          (r : ℂ)^11*(μ r : ℂ)*((P r : ℂ)*f r+(lam-c)*g r+G r)))=
      star (φ R)*spectralGaugeFirstFlux μ A f g R) :
    spectralClassicalRadialPairing R μ (deriv f) (deriv φ)+
      η*spectralClassicalAngularPairing R μ f φ+
      spectralClassicalRadialPairing R (fun r => μ r*P r) f φ+
      spectralClassicalRadialPairing R μ G φ=
      (c-lam)*spectralClassicalRadialPairing R μ g φ+
      spectralClassicalRadialPairing R A g (deriv φ)+
      star (φ R)*spectralGaugeFirstFlux μ A f g R := by
  have hfc := hf.continuous
  have hgc := hg.continuous
  have hdf := hf.continuous_deriv (by norm_num)
  have hdφ : Continuous (deriv (φ : ℝ → ℂ)) :=
    (SchwartzMap.derivCLM ℂ ℂ φ).continuous
  have hsplit := intervalIntegral.integral_add (μ := volume)
    (a := (0 : ℝ)) (b := R)
    (f := fun r => star (deriv φ r)*spectralGaugeFirstFlux μ A f g r)
    (g := fun r => star (φ r)*(η*(r : ℂ)^9*(μ r : ℂ)*f r+
      (r : ℂ)^11*(μ r : ℂ)*((P r : ℂ)*f r+(lam-c)*g r+G r)))
    (Continuous.intervalIntegrable (by unfold spectralGaugeFirstFlux; fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [← hsplit] at hflux
  have heq : (∫ r in (0 : ℝ)..R,
      star (deriv φ r)*spectralGaugeFirstFlux μ A f g r+
      star (φ r)*(η*(r : ℂ)^9*(μ r : ℂ)*f r+
        (r : ℂ)^11*(μ r : ℂ)*((P r : ℂ)*f r+(lam-c)*g r+G r)))=
      spectralClassicalRadialPairing R μ (deriv f) (deriv φ)-
      spectralClassicalRadialPairing R A g (deriv φ)+
      η*spectralClassicalAngularPairing R μ f φ+
      spectralClassicalRadialPairing R (fun r => μ r*P r) f φ+
      (lam-c)*spectralClassicalRadialPairing R μ g φ+
      spectralClassicalRadialPairing R μ G φ := by
    rw [spectralClassicalRadialPairing_interval R hR,
      spectralClassicalRadialPairing_interval R hR,
      spectralClassicalAngularPairing_interval R hR,
      spectralClassicalRadialPairing_interval R hR,
      spectralClassicalRadialPairing_interval R hR,
      spectralClassicalRadialPairing_interval R hR]
    rw [← integral_linear_six]
    · apply intervalIntegral.integral_congr
      intro r _
      simp only [spectralGaugeFirstFlux,Complex.ofReal_mul]
      ring
    all_goals fun_prop
  rw [heq] at hflux
  linear_combination hflux

theorem spectralWeightedFlux_second_source_balance (R : ℝ) (hR : 0 ≤ R)
    (μ A : ℝ → ℝ) (hμ : Continuous μ) (hA : Continuous A)
    (f g F : ℝ → ℂ) (hF : Continuous F) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (η c lam : ℂ) (φ : 𝓢(ℝ,ℂ))
    (hflux :
      (∫ r in (0 : ℝ)..R, star (deriv φ r)*spectralGaugeSecondFlux μ A f g r)+
      (∫ r in (0 : ℝ)..R, star (φ r)*
        (η*(r : ℂ)^9*(μ r : ℂ)*g r+
          (r : ℂ)^11*(μ r : ℂ)*((c-lam)*f r-F r)))=
      star (φ R)*spectralGaugeSecondFlux μ A f g R) :
    spectralClassicalRadialPairing R μ (deriv g) (deriv φ)+
      η*spectralClassicalAngularPairing R μ g φ+
      (c-lam)*spectralClassicalRadialPairing R μ f φ+
      spectralClassicalRadialPairing R A f (deriv φ)-
      spectralClassicalRadialPairing R μ F φ=
      star (φ R)*spectralGaugeSecondFlux μ A f g R := by
  have hflip : spectralGaugeFirstFlux μ (fun r => -A r) g f=
      spectralGaugeSecondFlux μ A f g := by
    funext r
    simp only [spectralGaugeFirstFlux,spectralGaugeSecondFlux,Complex.ofReal_neg,
      neg_mul,sub_neg_eq_add]
  have ht := spectralWeightedFlux_first_source_balance R hR μ (fun r => -A r) (fun _ => 0)
    hμ hA.neg continuous_const g f (fun r => -F r) hF.neg hg hf η (-c) (-lam) φ (by
      rw [hflip]
      simpa only [Complex.ofReal_zero,zero_mul,zero_add,neg_sub_neg,mul_assoc,sub_eq_add_neg,neg_neg,add_assoc,add_left_comm,add_comm,add_zero] using hflux)
  rw [hflip,spectralClassicalRadialPairing_neg_weight] at ht
  have hz : spectralClassicalRadialPairing R (fun r => μ r*0) g φ=0 := by
    simp only [spectralClassicalRadialPairing,mul_zero,zero_smul,integral_zero]
  rw [hz,add_zero] at ht
  have hn : spectralClassicalRadialPairing R μ (fun r => -F r) φ =
      -spectralClassicalRadialPairing R μ F φ := by
    simp only [spectralClassicalRadialPairing,smul_neg,mul_neg,integral_neg]
  rw [hn] at ht
  linear_combination ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedSourceBalance
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual generalized radial mode satisfies the completed weak source balance. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedSource_balance (n : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R : ℝ) (hR : 0 < R) (η lam : ℂ) (f g F G : ℝ → ℂ)
    (hF : Continuous F) (hG : Continuous G)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsRadialLogGaugeSourcePair (n+radialInnerShootingThreshold)
      (radialMatchedEvenProfile n z) η lam f g F G) (φ : 𝓢(ℝ,ℂ)) :
    (spectralClassicalRadialPairing R (radialMatchedMassFunction n z) (deriv f) (deriv φ)+
      η*spectralClassicalAngularPairing R (radialMatchedMassFunction n z) f φ+
      ((radialShootingA n)⁻¹ : ℝ)*spectralClassicalRadialPairing R
        (fun r => radialMatchedMassFunction n z r*
          ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold))) f φ+
      spectralClassicalRadialPairing R (radialMatchedMassFunction n z) G φ=
      (((6-2*radialShootingA n : ℝ) : ℂ)-lam)*
        spectralClassicalRadialPairing R (radialMatchedMassFunction n z) g φ+
      spectralClassicalRadialPairing R (radialMatchedTransportFunction n z) g (deriv φ)+
      star (φ R)*spectralGaugeFirstFlux (radialMatchedMassFunction n z)
        (radialMatchedTransportFunction n z) f g R) ∧
    (spectralClassicalRadialPairing R (radialMatchedMassFunction n z) (deriv g) (deriv φ)+
      η*spectralClassicalAngularPairing R (radialMatchedMassFunction n z) g φ+
      (((6-2*radialShootingA n : ℝ) : ℂ)-lam)*
        spectralClassicalRadialPairing R (radialMatchedMassFunction n z) f φ+
      spectralClassicalRadialPairing R (radialMatchedTransportFunction n z) f (deriv φ)-
      spectralClassicalRadialPairing R (radialMatchedMassFunction n z) F φ=
      star (φ R)*spectralGaugeSecondFlux (radialMatchedMassFunction n z)
        (radialMatchedTransportFunction n z) f g R) := by
  have hμ := radialMatchedMassFunction_continuous n z hX hz
  have hA := radialMatchedTransportFunction_continuous n z hX hz
  have hQ := (radialMatchedProfile_differentiable n z hX hz).continuous
  obtain ⟨hfirst,hsecond⟩ := radialMatchedSource_test n z hX hz R hR η lam f g F G hF hG hf hg he φ
  constructor
  · have hp : Continuous (fun r => 2*((n+radialInnerShootingThreshold : ℕ) : ℝ)*
        ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold))) := by fun_prop
    have ht := spectralWeightedFlux_first_source_balance R hR.le
      (radialMatchedMassFunction n z) (radialMatchedTransportFunction n z)
      (fun r => 2*((n+radialInnerShootingThreshold : ℕ) : ℝ)*
        ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold)))
      hμ hA hp f g G hG hf hg η ((6-2*radialShootingA n : ℝ) : ℂ) lam φ (by
        simpa only [radialMatchedForcedFirstSource,Complex.ofReal_mul,Complex.ofReal_ofNat,
          Complex.ofReal_natCast]
          using hfirst)
    have hfactor : (radialShootingA n)⁻¹=2*((n+radialInnerShootingThreshold : ℕ) : ℝ) := by
      simp [radialShootingA,one_div]
    have hpEq : (fun r => radialMatchedMassFunction n z r*
        (2*((n+radialInnerShootingThreshold : ℕ) : ℝ)*
          ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold))))=
        (fun r => (radialShootingA n)⁻¹*(radialMatchedMassFunction n z r*
          ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold)))) := by
      funext r
      rw [hfactor]
      ring
    rw [hpEq,spectralClassicalRadialPairing_const_weight] at ht
    exact ht
  · exact spectralWeightedFlux_second_source_balance R hR.le
      (radialMatchedMassFunction n z) (radialMatchedTransportFunction n z) hμ hA
      f g F hF hf hg η ((6-2*radialShootingA n : ℝ) : ℂ) lam φ (by
        simpa only [radialMatchedForcedSecondSource] using hsecond)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralChainScalarEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The derivative load in the second radial equation is precisely the
leading first channel, together with the differentiated boundary flux. -/

namespace DefocusingNLS
open scoped SchwartzMap

theorem spectralWeakOperatorSlope_inner {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V : E →L[ℂ] F × F) (T : E →L[ℂ] ℂ × ℂ)
    (Q : F →L[ℂ] F) (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (θ : E) (z : (F × F) × (ℂ × ℂ)) :
    inner ℂ θ (spectralWeakOperatorSlope V T Q B z) =
      -(inner ℂ (V θ).1 (Q z.1.2) - inner ℂ (V θ).2 (Q z.1.1)) +
        (inner ℂ (T θ).1 (B z.2).1 + inner ℂ (T θ).2 (B z.2).2) := by
  change inner ℂ θ (-spectralPairRiesz V (Q z.1.2, Q (-z.1.1)) +
    spectralPairRiesz T (B z.2)) = _
  rw [inner_add_right, inner_neg_right, spectralPairRiesz_inner, spectralPairRiesz_inner,
    map_neg, inner_neg_right]
  ring

theorem spectralLowerOrderSlope_inner (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (Q : SpectralRadialL2 R →L[ℂ] SpectralRadialL2 R)
    (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (θ : SpectralHarmonicPair ell R) (z : SpectralRadialObservationSpace R) :
    inner ℂ θ (spectralLowerOrderSlope ell R hR Q B z) =
      -(inner ℂ (spectralHarmonicPairValues ell R θ).1 (Q z.1.2) -
        inner ℂ (spectralHarmonicPairValues ell R θ).2 (Q z.1.1)) +
      (inner ℂ (spectralHarmonicPairTraces ell R hR θ).1 (B z.2).1 +
        inner ℂ (spectralHarmonicPairTraces ell R hR θ).2 (B z.2).2) :=
  spectralWeakOperatorSlope_inner _ _ _ _ _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClassicalSlopePairing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact source and boundary terms of the differentiated weak operator. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralLowerOrderSlope_second_classical (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w : SpectralHarmonicWeight R) (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (u : SpectralHarmonicPair ell R) (f g : ℝ → ℂ)
    (hf : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.fst r=f r)
    (hg : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.snd r=g r)
    (φ : 𝓢(ℝ,ℂ)) :
    inner ℂ (spectralSecondTest ell R φ)
      (spectralLowerOrderSlope ell R hR (spectralRadialWeightMultiplier R w) B
        (spectralHarmonicObservation ell R hR u))=
      spectralClassicalRadialPairing R w.density f φ+
      star (φ R)*(B (f R,g R)).2 := by
  rw [spectralLowerOrderSlope_inner,spectralSecondTest_values,spectralSecondTest_traces,
    spectralHarmonicObservation_coordinates]
  simp only [inner_zero_left,zero_sub,zero_add,RCLike.inner_apply',starRingEnd_apply,
    star_zero,zero_mul,neg_neg]
  rw [spectralClassicalMultiplier_pairing ell R hR w u.fst f hf _ _
    (spectralHarmonicValue_smooth_ae ell R φ),hf R ⟨hR,le_rfl⟩,hg R ⟨hR,le_rfl⟩]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedClassicalSourceTests
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Classical Jordan sources give the exact two differentiated pencil test equations. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedSource_second_test_oai (n ell i : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hz : radialMatchingMap n z=0) (R l : ℝ) (hR : 0 < R)
    (s : SpectralPenaltyFamily R l)
    (hw : (s.weight i).density=radialMatchedMassFunction n z)
    (_hp : s.pressure i=fun r => ‖radialMatchedProfile n z r‖^(2*(n+radialInnerShootingThreshold)))
    (_ha : s.scale i=radialShootingA n) (lam : ℂ) (f g f₀ g₀ : ℝ → ℂ)
    (hf₀ : Continuous f₀) (hg₀ : Continuous g₀)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : IsRadialLogGaugeSourcePair (n+radialInnerShootingThreshold)
      (radialMatchedEvenProfile n z) (((ell : ℝ)*(ell+10) : ℝ) : ℂ) lam f g f₀ g₀)
    (u : SpectralHarmonicPair ell R)
    (huf : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.fst r=f r)
    (hug : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.snd r=g r)
    (_hudf : spectralHarmonicDerivative ell R u.fst =ᵐ[radialPressureMeasure R] deriv f)
    (hudg : spectralHarmonicDerivative ell R u.snd =ᵐ[radialPressureMeasure R] deriv g)
    (u₀ : SpectralHarmonicPair ell R)
    (huf₀ : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u₀.fst r=f₀ r)
    (hug₀ : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u₀.snd r=g₀ r)
    (B B' : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hb : (spectralGaugeFirstFlux (radialMatchedMassFunction n z)
      (radialMatchedTransportFunction n z) f g R,
      spectralGaugeSecondFlux (radialMatchedMassFunction n z)
        (radialMatchedTransportFunction n z) f g R)=B (f R,g R)+B' (f₀ R,g₀ R)) (φ : 𝓢(ℝ,ℂ)) :
    star (s.penaltyComplexForm ell i u (spectralSecondTest ell R φ))=
      inner ℂ (spectralSecondTest ell R φ)
        (radialMatchedWeakOperator n ell z hX hz R hR lam B
          (spectralHarmonicObservation ell R hR u)+
          spectralLowerOrderSlope ell R hR (spectralRadialWeightMultiplier R (s.weight i)) B'
            (spectralHarmonicObservation ell R hR u₀)) := by
  let w := spectralContinuousCoefficient R (radialMatchedMassFunction n z)
    (radialMatchedMassFunction_continuous n z hX hz)
  let a := spectralContinuousCoefficient R (radialMatchedTransportFunction n z)
    (radialMatchedTransportFunction_continuous n z hX hz)
  have hb₂ := congrArg Prod.snd hb
  change spectralGaugeSecondFlux _ _ _ _ _=(B (f R,g R)).2+(B' (f₀ R,g₀ R)).2 at hb₂
  rw [s.penaltyComplexForm_second_classical ell i hR u g hug hudg φ]
  change _ = inner ℂ (spectralSecondTest ell R φ)
    (spectralLowerOrderOperator ell R hR (spectralRadialWeightMultiplier R w)
      (spectralRadialWeightMultiplier R a) ((6-2*radialShootingA n : ℝ) : ℂ) lam B
      (spectralHarmonicObservation ell R hR u)+
        spectralLowerOrderSlope ell R hR (spectralRadialWeightMultiplier R (s.weight i)) B'
          (spectralHarmonicObservation ell R hR u₀))
  rw [inner_add_right (𝕜 := ℂ) (E := SpectralHarmonicPair ell R),spectralLowerOrder_second_classical ell R hR w a _ lam B u f g huf hug φ,
    spectralLowerOrderSlope_second_classical ell R hR (s.weight i) B' u₀ f₀ g₀ huf₀ hug₀ φ,hw]
  have ht := (radialMatchedSource_balance n z hX hz R hR
    (((ell : ℝ)*(ell+10) : ℝ) : ℂ) lam f g f₀ g₀ hf₀ hg₀ hf hg he φ).2
  rw [hb₂] at ht
  have hw' : w.density=radialMatchedMassFunction n z := rfl
  have ha' : a.density=radialMatchedTransportFunction n z := rfl
  rw [hw',ha']
  linear_combination ht

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.radialMatchedSource_second_test_oai := @OAI.DefocusingNLS.radialMatchedSource_second_test_oai
