-- Prove2me | solution 1 for OAI.DefocusingNLS.radialMatchedWeak_chain_core
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:42:02.46317+00:00
-- url     : https://prove2.me/submissions/a6bc6505-5000-49f1-9880-8933a61fa362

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
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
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
import Mathlib.Analysis.Complex.RealDeriv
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
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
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
import Definitions.hex_d1.hex_a7.Def_OAIQ533NLSB010
import Theorems.hex_ba.hex_dc.Thm_OAI_DefocusingNLS_spectralSecondChain_core_power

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedProfileLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual matched profiles converge on each fixed ball, including their mass weights. -/

open Set Filter Topology
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedFreeProfile_inner_lower (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀)) (r : ℝ) (hr : r ∈ Icc 0 innerBoundaryRadius) :
    (999/1000 : ℝ) ≤ ‖radialMatchedFreeProfile z₀ r‖ := by
  have h := (radialMatchedProfile_uniform_limit s hs z z₀ hz innerBoundaryRadius).tendsto_at hr
  exact ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp h)
    (Eventually.of_forall (fun i => (radialMatchedAmplitude_inner_bounds (s i) (z i) r hr).1.1))

theorem radialMatchedFreeProfile_ne_zero (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀)) (r : ℝ) (hr : 0 ≤ r) :
    radialMatchedFreeProfile z₀ r ≠ 0 := by
  by_cases hi : r ≤ innerBoundaryRadius
  · exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num)
      (radialMatchedFreeProfile_inner_lower s hs z z₀ hz r ⟨hr,hi⟩))
  · obtain ⟨δ,ρ,hδ,_,_,_,_,hlower⟩ := radialShooting_free_annulus z₀
    rw [radialMatchedFreeProfile,ite_eq_right hi,radialShootingFreeExterior]
    apply mul_ne_zero (Complex.exp_ne_zero _)
    exact norm_pos_iff.mp (hδ.trans (hlower (Real.log r)
      (Real.log_le_log (by linarith [innerBoundaryRadius_bounds.1]) (lt_of_not_ge hi).le)))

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

theorem spectralWeakOperator_inner {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V D : E →L[ℂ] F × F) (T : E →L[ℂ] ℂ × ℂ)
    (Q A : F →L[ℂ] F) (c ζ : ℂ) (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (θ : E) (z : (F × F) × (ℂ × ℂ)) :
    inner ℂ θ (spectralWeakOperator V D T Q A c ζ B z)=
      spectralWeakPairing V D T Q A c ζ B θ z := by
  change inner ℂ θ
    (spectralPairRiesz V (Q z.1.1,Q z.1.2)+
      (c-ζ) • spectralPairRiesz V (Q z.1.2,Q (-z.1.1))+
      spectralPairRiesz D (A z.1.2,A (-z.1.1))+
      spectralPairRiesz T (B z.2))=_
  simp only [inner_add_right,inner_smul_right,spectralPairRiesz_inner,
    map_neg,inner_neg_right,sub_eq_add_neg,spectralWeakPairing]

theorem spectralLowerOrderOperator_inner (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (Q A : SpectralRadialL2 R →L[ℂ] SpectralRadialL2 R)
    (c ζ : ℂ) (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (θ : SpectralHarmonicPair ell R) (z : SpectralRadialObservationSpace R) :
    inner ℂ θ (spectralLowerOrderOperator ell R hR Q A c ζ B z)=
      spectralWeakPairing (spectralHarmonicPairValues ell R)
        (spectralHarmonicPairDerivatives ell R) (spectralHarmonicPairTraces ell R hR)
        Q A c ζ B θ z := by
  unfold spectralLowerOrderOperator
  exact spectralWeakOperator_inner _ _ _ _ _ _ _ _ _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTestPrimitive
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compactly supported primitives for the radial weak-flux equation. -/

open Set MeasureTheory
open scoped ContDiff
namespace DefocusingNLS

theorem spectralTestPrimitive (a b : ℝ) (ψ : ℝ → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hs : Function.support ψ ⊆ Ioo a b)
    (hz : ∫ x, ψ x = 0) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧
      tsupport Φ ⊆ Icc a b ∧ ∀ x, deriv Φ x = ψ x := by
  let Φ := fun t => ∫ x in a..t, ψ x
  have hd (t : ℝ) : HasDerivAt Φ (ψ t) t :=
    intervalIntegral.integral_hasDerivAt_right (hψ.continuous.intervalIntegrable a t)
      hψ.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hψ.continuous.continuousAt
  have he : deriv Φ=ψ := funext (fun t => (hd t).deriv)
  have hc : ContDiff ℝ ∞ Φ := contDiff_infty_iff_deriv.mpr
    ⟨fun t => (hd t).differentiableAt,by simpa only [he] using hψ⟩
  have hzero (t : ℝ) (ht : t ∉ Icc a b) : Φ t=0 := by
    rcases not_and_or.mp ht with ht | ht
    · have hta : t < a := lt_of_not_ge ht
      change (∫ x in a..t, ψ x)=0
      rw [intervalIntegral.integral_symm]
      have hi : (∫ x in t..a, ψ x)=0 := by
        calc
          (∫ x in t..a, ψ x) = ∫ _ in t..a, (0 : ℝ) := by
            apply intervalIntegral.integral_congr_Ioo_of_le hta.le
            intro x hx
            apply Function.notMem_support.mp
            intro hxs
            exact (not_lt_of_ge (hs hxs).1.le) hx.2
          _ = 0 := intervalIntegral.integral_zero
      rw [hi,neg_zero]
    · have hbt : b < t := lt_of_not_ge ht
      change (∫ x in a..t, ψ x)=0
      rw [intervalIntegral.integral_eq_integral_of_support_subset
        (fun x hx => ⟨(hs hx).1,(hs hx).2.le.trans hbt.le⟩),hz]
  have hsup : Function.support Φ ⊆ Icc a b := by
    intro t ht
    by_contra h
    exact ht (hzero t h)
  exact ⟨Φ,hc,HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsup,
    closure_minimal hsup isClosed_Icc,fun t => (hd t).deriv⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralUnitTest
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A unit-integral smooth test strictly inside each nonempty radial interval. -/

open Set MeasureTheory
open scoped ContDiff
namespace DefocusingNLS

theorem spectralUnitTest (a b : ℝ) (hab : a < b) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧
      tsupport β ⊆ Ioo a b ∧ ∫ x, β x = 1 := by
  let f : ContDiffBump ((a+b)/2) :=
    { rIn := (b-a)/8
      rOut := (b-a)/4
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith }
  refine ⟨f.normed volume,f.contDiff_normed,f.hasCompactSupport_normed,?_,f.integral_normed⟩
  rw [f.tsupport_normed_eq]
  intro x hx
  have hx' : |x-(a+b)/2| ≤ (b-a)/4 := by
    simpa only [Metric.mem_closedBall,Real.dist_eq,f] using hx
  constructor <;> linarith [(abs_le.mp hx').1,(abs_le.mp hx').2]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeakFluxConstant
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A locally integrable flux with zero weak derivative is constant on an interval. -/

open Set MeasureTheory
open scoped ContDiff
namespace DefocusingNLS

theorem spectralWeakFlux_constant (a b : ℝ) (hab : a < b) (F : ℝ → ℂ)
    (hF : LocallyIntegrable F)
    (hw : ∀ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      tsupport Φ ⊆ Icc a b → ∫ x, deriv Φ x • F x = 0) :
    ∃ c : ℂ, ∀ᵐ x, x ∈ Ioo a b → F x=c := by
  obtain ⟨β,hβ,hβc,hβs,hβi⟩ := spectralUnitTest a b hab
  let c : ℂ := ∫ x, β x • F x
  refine ⟨c,?_⟩
  have hfc : LocallyIntegrable (fun x => F x-c) := hF.sub (locallyIntegrable_const c)
  have hz := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hfc.locallyIntegrableOn (Ioo a b))
  have ha : ∀ᵐ x, x ∈ Ioo a b → F x-c=0 := by
    apply hz
    intro φ hφ hφc hφs
    let d : ℝ := ∫ x, φ x
    let ψ := fun x => φ x-d*β x
    have hd : ContDiff ℝ ∞ ψ := hφ.sub (contDiff_const.mul hβ)
    have hψs : Function.support ψ ⊆ Ioo a b := by
      intro x hx
      by_contra h
      have h1 : φ x=0 := Function.notMem_support.mp (fun hx => h (hφs (subset_tsupport _ hx)))
      have h2 : β x=0 := Function.notMem_support.mp (fun hx => h (hβs (subset_tsupport _ hx)))
      exact hx (by simp [ψ,h1,h2])
    have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
    have hβi' : Integrable β := hβ.continuous.integrable_of_hasCompactSupport hβc
    have hψi : ∫ x, ψ x=0 := by
      simp only [ψ]
      rw [integral_sub hφi (hβi'.const_mul d),integral_const_mul,hβi,mul_one]
      exact sub_self d
    obtain ⟨Φ,hΦ,hΦc,hΦs,hΦd⟩ := spectralTestPrimitive a b ψ hd hψs hψi
    have hp : ∫ x, ψ x • F x=0 := by
      simpa only [hΦd] using hw Φ hΦ hΦc hΦs
    have hφF := hF.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
    have hβF := hF.integrable_smul_left_of_hasCompactSupport hβ.continuous hβc
    have hrel : (∫ x, φ x • F x)=d • c := by
      have he : (∫ x, ψ x • F x)=(∫ x, φ x • F x)-d • c := by
        have heq : (fun x => ψ x • F x)=
            (fun x => φ x • F x-d • (β x • F x)) := by
          funext x
          dsimp only [ψ]
          rw [sub_smul,smul_smul]
        rw [heq,integral_sub,integral_smul]
        · exact hφF
        · exact hβF.smul d
      rw [he] at hp
      exact sub_eq_zero.mp hp
    simp only [smul_sub]
    rw [integral_sub hφF (hφi.smul_const c),integral_smul_const,hrel,sub_self]
  filter_upwards [ha] with x hx hxab
  exact sub_eq_zero.mp (hx hxab)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeakFluxPrimitive
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The continuous primitive represented by an inhomogeneous weak flux. -/

open Set MeasureTheory
open scoped ContDiff
namespace DefocusingNLS

theorem spectralCompactTest_integrationByParts (φ : ℝ → ℝ) (P G : ℝ → ℂ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hP : ∀ x, HasDerivAt P (G x) x) (hG : Continuous G) :
    (∫ x, deriv φ x • P x) = -(∫ x, φ x • G x) := by
  have hPc : Continuous P := (show Differentiable ℝ P from fun x => (hP x).differentiableAt).continuous
  have hφd : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hp := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := ContinuousLinearMap.lsmul ℝ ℝ)
    (fun x _ => (hφ.differentiable (by simp) x).hasDerivAt)
    (fun x _ => hP x)
    (hG.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc)
    (hPc.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφd hφc.deriv)
    (hPc.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc)
  simpa only [neg_neg,ContinuousLinearMap.lsmul_apply] using congrArg Neg.neg hp.symm

theorem spectralWeakFlux_primitive (a b : ℝ) (hab : a < b) (F G : ℝ → ℂ)
    (hF : LocallyIntegrable F) (hG : Continuous G)
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Icc a b → (∫ x, deriv φ x • F x) = -(∫ x, φ x • G x)) :
    ∃ P : ℝ → ℂ, (∀ x, HasDerivAt P (G x) x) ∧
      ∀ᵐ x, x ∈ Ioo a b → F x=P x := by
  let P := fun t => ∫ x in a..t, G x
  have hd (x : ℝ) : HasDerivAt P (G x) x :=
    intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable a x)
      hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have hc : Continuous P := (show Differentiable ℝ P from fun x => (hd x).differentiableAt).continuous
  obtain ⟨c,he⟩ := spectralWeakFlux_constant a b hab (fun x => F x-P x)
    (hF.sub (hc.locallyIntegrable (μ := volume))) (by
      intro φ hφ hφc hφs
      have h1 := hF.integrable_smul_left_of_hasCompactSupport
        (hφ.continuous_deriv (by simp)) hφc.deriv
      have h2 := (hc.locallyIntegrable (μ := volume)).integrable_smul_left_of_hasCompactSupport
        (hφ.continuous_deriv (by simp)) hφc.deriv
      simp only [smul_sub]
      rw [integral_sub h1 h2,hw φ hφ hφc hφs,
        spectralCompactTest_integrationByParts φ P G hφ hφc hd hG,sub_self])
  refine ⟨fun x => P x+c,fun x => (hd x).add_const c,?_⟩
  filter_upwards [he] with x hx hxab
  have heq : F x=c+P x := sub_eq_iff_eq_add.mp (hx hxab)
  simpa only [add_comm] using heq

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialDerivativeUpgrade
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_inner _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Recover a classical derivative from the continuous representative of the weak radial derivative. -/

open Set MeasureTheory Filter Topology
namespace DefocusingNLS

theorem spectralRadialRepresentative_hasDerivAt (R a b : ℝ) (hR : 0 < R)
    (ha : 0 < a) (hbR : b ≤ R) (u : SpectralRadialEnergy R)
    (F : ℝ → ℂ) (hF : Continuous F)
    (hD : ∀ᵐ t, t ∈ Icc a b → spectralRadialDerivative R u t=F t)
    (x : ℝ) (hx : x ∈ Ioo a b) :
    HasDerivAt (spectralRadialRepresentative R hR u) (F x) x := by
  let P := fun t => spectralRadialPointValue R hR a ha u + ∫ s in a..t, F s
  have hd : HasDerivAt P (F x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable a x)
      hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt).const_add _
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  have he := spectralRadialPointValue_integral R a t hR ha ht.1.le
    (ht.2.le.trans hbR) u
  have hi : (∫ s in a..t, spectralRadialDerivative R u s)=∫ s in a..t, F s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hD] with s hs hst
    rw [uIoc_of_le ht.1.le] at hst
    exact hs ⟨hst.1.le,hst.2.trans ht.2.le⟩
  rw [hi] at he
  rw [spectralRadialRepresentative,dite_eq_left (ha.trans ht.1)]
  have heq := sub_eq_iff_eq_add.mp he
  simpa only [P,add_comm] using heq

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialLocalDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_inner _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A locally continuous weak derivative is the classical derivative of the radial representative. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralRadialRepresentative_hasDerivAt_local (R a b : ℝ) (hR : 0 < R)
    (ha : 0 < a) (hbR : b ≤ R) (u : SpectralRadialEnergy R)
    (F : ℝ → ℂ) (hF : ContinuousOn F (Ioo a b))
    (hD : ∀ᵐ t, t ∈ Ioo a b → spectralRadialDerivative R u t=F t)
    (x : ℝ) (hx : x ∈ Ioo a b) :
    HasDerivAt (spectralRadialRepresentative R hR u) (F x) x := by
  let a' := (a+x)/2
  let b' := (x+b)/2
  have hax : a < a' ∧ a' < x := by dsimp only [a']; constructor <;> linarith [hx.1]
  have hxb : x < b' ∧ b' < b := by dsimp only [b']; constructor <;> linarith [hx.2]
  have hab' : a' ≤ b' := le_of_lt (hax.2.trans hxb.1)
  let clamp := fun t : ℝ => max a' (min b' t)
  have hc (t : ℝ) : clamp t ∈ Icc a' b' :=
    ⟨le_max_left _ _,max_le hab' (min_le_left _ _)⟩
  have hs : Icc a' b' ⊆ Ioo a b := fun t ht => ⟨hax.1.trans_le ht.1,ht.2.trans_lt hxb.2⟩
  have hfix (t : ℝ) (ht : t ∈ Icc a' b') : clamp t=t := by
    dsimp only [clamp]
    rw [min_eq_right ht.2,max_eq_right ht.1]
  have hd := spectralRadialRepresentative_hasDerivAt R a' b' hR (ha.trans hax.1)
    (hxb.2.le.trans hbR) u (fun t => F (clamp t))
    (hF.comp_continuous (by fun_prop) (fun t => hs (hc t))) (by
      filter_upwards [hD] with t ht htab
      simpa only [hfix t htab] using ht (hs htab)) x ⟨hax.2,hxb.1⟩
  simpa only [hfix x ⟨hax.2.le,hxb.1.le⟩] using hd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCompactRadialTest
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Real compact tests as Schwartz functions and as full-line radial integrals. -/

open Set MeasureTheory
open scoped SchwartzMap ContDiff
namespace DefocusingNLS

theorem spectralRealSchwartzTest_apply (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (r : ℝ) :
    spectralRealSchwartzTest φ hφ hc r=(φ r : ℂ) := rfl

theorem spectralRealSchwartzTest_deriv (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (r : ℝ) :
    deriv (spectralRealSchwartzTest φ hφ hc) r=((deriv φ r : ℝ) : ℂ) :=
  ((hφ.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) r).hasDerivAt.ofReal_comp).deriv

theorem spectralCompactTest_integral (R : ℝ) (φ : ℝ → ℝ) (F : ℝ → ℂ)
    (hs : tsupport φ ⊆ Ioo 0 R) :
    (∫ r in (0 : ℝ)..R, φ r • F r)=∫ r, φ r • F r := by
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro r hr
  have hn : φ r ≠ 0 := by
    intro hz
    exact hr (by simp only [hz,zero_smul])
  have h := hs (subset_tsupport φ hn)
  exact ⟨h.1,h.2.le⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLocalFluxPrimitive
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Localize the weak-flux primitive strictly inside the radial domain. -/

open Set MeasureTheory
open scoped ContDiff
namespace DefocusingNLS

theorem spectralLocalFlux_primitive (R a b : ℝ) (ha : 0 < a) (hab : a < b) (hb : b < R)
    (F G : ℝ → ℂ) (hF : LocallyIntegrableOn F (Ioo 0 R))
    (hG : ContinuousOn G (Ioo 0 R))
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 R → (∫ x, deriv φ x • F x)=-(∫ x, φ x • G x)) :
    ∃ P : ℝ → ℂ, (∀ x ∈ Ioo a b, HasDerivAt P (G x) x) ∧
      ∀ᵐ x, x ∈ Ioo a b → F x=P x := by
  have hsub : Icc a b ⊆ Ioo 0 R := fun x hx => ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
  let clamp := fun x : ℝ => max a (min b x)
  have hclamp (x : ℝ) : clamp x ∈ Icc a b :=
    ⟨le_max_left _ _,max_le hab.le (min_le_left _ _)⟩
  have hfix (x : ℝ) (hx : x ∈ Icc a b) : clamp x=x := by
    dsimp only [clamp]
    rw [min_eq_right hx.2,max_eq_right hx.1]
  let F₀ := (Icc a b).indicator F
  let G₀ := fun x => G (clamp x)
  have hF₀ : LocallyIntegrable F₀ := by
    apply Integrable.locallyIntegrable
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      (hF.integrableOn_compact_subset hsub isCompact_Icc)
  have hG₀ : Continuous G₀ :=
    hG.comp_continuous (by fun_prop) (fun x => hsub (hclamp x))
  obtain ⟨P,hP,he⟩ := spectralWeakFlux_primitive a b hab F₀ G₀ hF₀ hG₀ (by
    intro φ hφ hφc hφs
    have hFtest : (fun x => deriv φ x • F₀ x)=(fun x => deriv φ x • F x) := by
      funext x
      by_cases hx : x ∈ Icc a b
      · simp only [F₀,indicator_of_mem hx]
      · have hzero : deriv φ x=0 := image_eq_zero_of_notMem_tsupport
          (fun h => hx (hφs (tsupport_deriv_subset h)))
        simp only [hzero,zero_smul]
    have hGtest : (fun x => φ x • G₀ x)=(fun x => φ x • G x) := by
      funext x
      by_cases hx : x ∈ Icc a b
      · simp only [G₀,hfix x hx]
      · have hzero : φ x=0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hφs h))
        simp only [hzero,zero_smul]
    rw [hFtest,hGtest]
    exact hw φ hφ hφc (hφs.trans hsub))
  refine ⟨P,fun x hx => ?_,?_⟩
  · simpa only [G₀,hfix x ⟨hx.1.le,hx.2.le⟩] using hP x
  · filter_upwards [he] with x hx hxab
    have h := hx hxab
    simpa only [F₀,indicator_of_mem (show x ∈ Icc a b from ⟨hxab.1.le,hxab.2.le⟩)] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialOpenContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_inner _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The completed radial representative is continuous throughout the positive-radius domain. -/

open Set
namespace DefocusingNLS

theorem spectralRadialRepresentative_continuousOn_open (R : ℝ) (hR : 0 < R)
    (u : SpectralRadialEnergy R) :
    ContinuousOn (spectralRadialRepresentative R hR u) (Ioo 0 R) := by
  intro x hx
  have ha : 0 < x/2 := by linarith [hx.1]
  have hax : x/2 < x := by linarith [hx.1]
  exact ((spectralRadialRepresentative_continuousOn R (x/2) hR ha u).continuousAt
    (Icc_mem_nhds hax hx.2)).continuousWithinAt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicRepresentative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuous positive-radius representatives of the completed harmonic coordinates. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralHarmonicRepresentative_continuousOn (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicEnergy ell R) :
    ContinuousOn (spectralHarmonicRepresentative ell R hR u) (Ioo 0 R) :=
  spectralRadialRepresentative_continuousOn_open R hR _

theorem spectralHarmonicRepresentative_ae (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicEnergy ell R) :
    spectralHarmonicRepresentative ell R hR u =ᵐ[volume.restrict (Icc 0 R)]
      spectralHarmonicValue ell R u :=
  (spectralRadialVolume_absolutelyContinuous R).ae_le
    (spectralRadialRepresentative_ae R hR (spectralHarmonicRadialForget ell R u))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialLocalIntegrable
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_inner _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Completed radial values and weak derivatives are locally integrable away from the origin. -/

open Set MeasureTheory Filter Topology
namespace DefocusingNLS

theorem spectralRadialL2_locallyIntegrableOn (R : ℝ) (u : SpectralRadialL2 R) :
    LocallyIntegrableOn (fun r => u r) (Ioo 0 R) := by
  intro x hx
  rcases hx with ⟨hx0,hxR⟩
  have hlo : 0 < x/2 := by linarith
  have hlx : x/2 < x := by linarith
  have hxu : x < (x+R)/2 := by linarith
  have huR : (x+R)/2 ≤ R := by linarith
  refine ⟨Icc (x/2) ((x+R)/2),mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hlx hxu),?_⟩
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (hlx.trans hxu).le).mp
    (spectralRadialL2_intervalIntegrable R (x/2) ((x+R)/2) hlo
      (hlx.trans hxu).le huR u)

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralMeasureIntegrability
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicCore_complete _root_.OAI.DefocusingNLS.spectralHarmonicCore_inner _root_.OAI.DefocusingNLS.spectralHarmonicCore_normedSpace _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_complete _root_.OAI.DefocusingNLS.spectralHarmonicEnergy_realInner _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner _root_.OAI.DefocusingNLS.spectralRadialEnergy_complete _root_.OAI.DefocusingNLS.spectralRadialEnergy_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Turn integrability in the radial measures into ordinary weighted integrability. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralRadial_integrableOn (R : ℝ) (f : ℝ → ℂ)
    (hf : Integrable f (radialPressureMeasure R)) :
    IntegrableOn (fun r : ℝ => (r : ℂ)^11*f r) (Icc 0 R) := by
  have h := (integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp hf
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  change (ENNReal.ofReal ((max r 0)^11)).toReal • f r=(r : ℂ)^11*f r
  rw [ENNReal.toReal_ofReal (by positivity),max_eq_left hr.1]
  simp only [Complex.real_smul,Complex.ofReal_pow]

theorem spectralAngular_integrableOn (R : ℝ) (f : ℝ → ℂ)
    (hf : Integrable f (spectralAngularMeasure R)) :
    IntegrableOn (fun r : ℝ => (r : ℂ)^9*f r) (Icc 0 R) := by
  have h := (integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp hf
  apply h.congr
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  change (ENNReal.ofReal ((max r 0)^9)).toReal • f r=(r : ℂ)^9*f r
  rw [ENNReal.toReal_ofReal (by positivity),max_eq_left hr.1]
  simp only [Complex.real_smul,Complex.ofReal_pow]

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

theorem spectralHarmonicDerivative_smooth_ae (ell : ℕ) (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicDerivative ell R (spectralHarmonicSmoothEmbedding ell R f)
      =ᵐ[radialPressureMeasure R] deriv f := by
  have h := spectralRadialSmoothValue_ae R (SchwartzMap.derivCLM ℂ ℂ f)
  change spectralRadialSmoothValue R (SchwartzMap.derivCLM ℂ ℂ f)
    =ᵐ[radialPressureMeasure R] deriv (f : ℝ → ℂ)
  filter_upwards [h] with r hr
  exact hr.trans (SchwartzMap.derivCLM_apply ℂ f r)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHarmonicScalarPairing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The scalar test identity of the weighted harmonic form, including its angular term. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectral_star_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) : star (inner ℂ u v)=inner ℂ v u := by
  exact inner_conj_symm v u

theorem spectralHarmonicAngular_smooth_ae (ell : ℕ) (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicAngularValue ell R (spectralHarmonicSmoothEmbedding ell R f)
      =ᵐ[spectralAngularMeasure R]
        fun r => (Real.sqrt ((ell : ℝ)*(ell+10)) : ℂ)*f r := by
  rw [spectralHarmonicAngularValue_smooth]
  filter_upwards [Lp.coeFn_smul (Real.sqrt ((ell : ℝ)*(ell+10)) : ℂ)
      (spectralSmoothAngularValue R f),
    BoundedContinuousFunction.coeFn_toLp 2 (spectralAngularMeasure R) ℂ
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ ℝ ℂ f)] with r hs hf
  rw [hs,Pi.smul_apply]
  change spectralSmoothAngularValue R f r=f r at hf
  rw [hf]
  rfl

theorem spectralHarmonicScalar_pairing (ell : ℕ) (R : ℝ) (w : SpectralHarmonicWeight R)
    (u : SpectralHarmonicEnergy ell R) (f : 𝓢(ℝ,ℂ)) :
    star (spectralHarmonicComplexForm ell R w u (spectralHarmonicSmoothEmbedding ell R f))=
      (∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u r)
        ∂radialPressureMeasure R) +
      (∫ r, star (deriv f r)*(w.density r • spectralHarmonicDerivative ell R u r)
        ∂radialPressureMeasure R) +
      (((ell : ℝ)*(ell+10) : ℝ) : ℂ)*
        (∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u r)
          ∂spectralAngularMeasure R) := by
  let P := spectralL2ComplexMultiplier (radialPressureMeasure R) w.density
    w.radial_measurable w.bound w.radial_bound
  let A := spectralL2ComplexMultiplier (spectralAngularMeasure R) w.density
    w.angular_measurable w.bound w.angular_bound
  have hangle : inner ℂ
      (spectralHarmonicAngularValue ell R (spectralHarmonicSmoothEmbedding ell R f))
      (A (spectralHarmonicAngularValue ell R u))=
      (((ell : ℝ)*(ell+10) : ℝ) : ℂ)*
        (∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u r)
          ∂spectralAngularMeasure R) := by
    rw [spectralL2ComplexMultiplier_pairing,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [spectralHarmonicAngular_smooth_ae ell R f,
      spectralHarmonicAngularValue_ae ell R u] with r hf hu
    rw [hf,hu]
    have hη : (Real.sqrt ((ell : ℝ)*(ell+10)) : ℂ)^2=
        (((ell : ℝ)*(ell+10) : ℝ) : ℂ) := by
      norm_cast
      exact Real.sq_sqrt (by positivity)
    simp only [Complex.real_smul,star_mul,Complex.star_def,Complex.conj_ofReal]
    calc
      _ = (Real.sqrt ((ell : ℝ)*(ell+10)) : ℂ)^2 *
          (star (f r)*(w.density r • spectralHarmonicValue ell R u r)) := by
        simp only [Complex.real_smul,Complex.star_def]
        ring
      _ = _ := by
        rw [hη]
        rfl
  change star (inner ℂ (P (spectralHarmonicValue ell R u))
      (spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f))+
    inner ℂ (P (spectralHarmonicDerivative ell R u))
      (spectralHarmonicDerivative ell R (spectralHarmonicSmoothEmbedding ell R f))+
    inner ℂ (A (spectralHarmonicAngularValue ell R u))
      (spectralHarmonicAngularValue ell R (spectralHarmonicSmoothEmbedding ell R f)))=_
  rw [star_add,star_add,spectral_star_inner,spectral_star_inner,spectral_star_inner,hangle]
  rw [spectralL2ComplexMultiplier_pairing_test _ _ _ _ _ _ _ _
    (spectralHarmonicValue_smooth_ae ell R f),
    spectralL2ComplexMultiplier_pairing_test _ _ _ _ _ _ _ _
    (spectralHarmonicDerivative_smooth_ae ell R f)]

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

theorem spectralSecondTest_core (ell : ℕ) (R l : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralSecondTest ell R f ∈ spectralHarmonicCoreSubspace ell R l := by
  rw [spectralHarmonicCore_mem]
  change (fun r => spectralHarmonicValue ell R 0 r)=ᵐ[_] 0
  simp only [map_zero]
  exact ae_restrict_of_ae (Lp.coeFn_zero ℂ 2 (radialPressureMeasure R))

theorem spectralSecondTest_values (ell : ℕ) (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicPairValues ell R (spectralSecondTest ell R f)=
      (0,spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f)) := by
  change (spectralHarmonicValue ell R 0,_)=_
  rw [map_zero]
  rfl

theorem spectralSecondTest_derivatives (ell : ℕ) (R : ℝ) (f : 𝓢(ℝ,ℂ)) :
    spectralHarmonicPairDerivatives ell R (spectralSecondTest ell R f)=
      (0,spectralHarmonicDerivative ell R (spectralHarmonicSmoothEmbedding ell R f)) := by
  change (spectralHarmonicDerivative ell R 0,_)=_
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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeightedTestIntegrable
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Integrability of the exact scalar test integrands. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralWeightedTest_integrable (μ : Measure ℝ) (q : ℝ → ℝ)
    (hq : AEStronglyMeasurable q μ) (M : ℝ) (hb : ∀ᵐ r ∂μ, ‖q r‖ ≤ M)
    (u v : Lp ℂ 2 μ) (f : ℝ → ℂ) (hv : v =ᵐ[μ] f) :
    Integrable (fun r => star (f r)*(q r • u r)) μ := by
  apply (L2.integrable_inner (𝕜 := ℂ) v
    (spectralL2ComplexMultiplier μ q hq M hb u)).congr
  filter_upwards [hv,spectralL2ComplexMultiplier_ae μ q hq M hb u] with r hr hp
  rw [RCLike.inner_apply',hr,hp]
  rfl

theorem spectralAngularTest_integrable (ell : ℕ) (R : ℝ) (w : SpectralHarmonicWeight R)
    (u : SpectralHarmonicEnergy ell R) (f : 𝓢(ℝ,ℂ)) :
    Integrable (fun r => (((ell : ℝ)*(ell+10) : ℝ) : ℂ)*
      (star (f r)*(w.density r • spectralHarmonicValue ell R u r)))
      (spectralAngularMeasure R) := by
  let A := spectralL2ComplexMultiplier (spectralAngularMeasure R) w.density
    w.angular_measurable w.bound w.angular_bound
  apply (L2.integrable_inner (𝕜 := ℂ)
    (spectralHarmonicAngularValue ell R (spectralHarmonicSmoothEmbedding ell R f))
    (A (spectralHarmonicAngularValue ell R u))).congr
  filter_upwards [spectralHarmonicAngular_smooth_ae ell R f,
    spectralHarmonicAngularValue_ae ell R u,
    spectralL2ComplexMultiplier_ae (spectralAngularMeasure R) w.density
      w.angular_measurable w.bound w.angular_bound (spectralHarmonicAngularValue ell R u)]
    with r hf hu hA
  rw [RCLike.inner_apply',hf,hA,hu]
  have hη : (Real.sqrt ((ell : ℝ)*(ell+10)) : ℂ)^2=
      (((ell : ℝ)*(ell+10) : ℝ) : ℂ) := by
    norm_cast
    exact Real.sq_sqrt (by positivity)
  rw [← hη]
  rw [map_mul,Complex.conj_ofReal]
  simp only [Complex.real_smul,Complex.star_def]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSecondFluxRegularity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weak flux is locally integrable and its source has a continuous representative. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralSecondContinuousSource_continuousOn (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (hw : ContinuousOn w.density (Ioo 0 R)) :
    ContinuousOn (spectralSecondContinuousSource ell R hR w u c ζ) (Ioo 0 R) := by
  have hf := spectralHarmonicRepresentative_continuousOn ell R hR u.fst
  have hg := spectralHarmonicRepresentative_continuousOn ell R hR u.snd
  exact ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 9)).mul
    (hw.smul hg)).add
      ((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow 11)).mul (hw.smul hf))

theorem spectralSecondSource_ae (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ) :
    spectralSecondSource ell R w u c ζ =ᵐ[volume.restrict (Icc 0 R)]
      spectralSecondContinuousSource ell R hR w u c ζ := by
  filter_upwards [spectralHarmonicRepresentative_ae ell R hR u.fst,
    spectralHarmonicRepresentative_ae ell R hR u.snd] with r hf hg
  simp only [spectralSecondSource,spectralSecondContinuousSource,hf,hg]

theorem spectralSecondFlux_locallyIntegrableOn (ell : ℕ) (R : ℝ)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R)
    (hw : ContinuousOn w.density (Ioo 0 R)) (ha : ContinuousOn a.density (Ioo 0 R)) :
    LocallyIntegrableOn (spectralSecondFlux ell R w a u) (Ioo 0 R) := by
  have hd := spectralRadialL2_locallyIntegrableOn R (spectralHarmonicDerivative ell R u.snd)
  have hv := spectralRadialL2_locallyIntegrableOn R (spectralHarmonicValue ell R u.fst)
  have h1 := hd.continuousOn_smul isOpen_Ioo.isLocallyClosed hw
  have h2 := hv.continuousOn_smul isOpen_Ioo.isLocallyClosed ha
  exact (h1.add h2).continuousOn_smul isOpen_Ioo.isLocallyClosed
    (Complex.continuous_ofReal.continuousOn.pow 11)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSecondFluxDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Recover the classical second derivative coordinate from its continuous weighted flux. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralSecondFlux_hasDerivAt (ell : ℕ) (R l r : ℝ) (hR : 0 < R)
    (hl : 0 < l) (hr : r ≤ R) (w a : SpectralHarmonicWeight R)
    (u : SpectralHarmonicPair ell R) (P : ℝ → ℂ)
    (hw : ContinuousOn w.density (Ioo l r)) (ha : ContinuousOn a.density (Ioo l r))
    (hpos : ∀ x ∈ Ioo l r, 0 < w.density x) (hP : ContinuousOn P (Ioo l r))
    (hflux : ∀ᵐ x, x ∈ Ioo l r → spectralSecondFlux ell R w a u x=P x)
    (x : ℝ) (hx : x ∈ Ioo l r) :
    HasDerivAt (spectralHarmonicRepresentative ell R hR u.snd)
      (spectralSecondDerivativeValue ell R hR w a u P x) x := by
  have hs : Ioo l r ⊆ Ioo 0 R := fun t ht => ⟨hl.trans ht.1,ht.2.trans_le hr⟩
  have hn (t : ℝ) (ht : t ∈ Ioo l r) : (t : ℂ)^11 ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (hl.trans ht.1).ne')
  have hm (t : ℝ) (ht : t ∈ Ioo l r) : (w.density t : ℂ) ≠ 0 :=
    by exact_mod_cast (hpos t ht).ne'
  have hF : ContinuousOn (spectralSecondDerivativeValue ell R hR w a u P) (Ioo l r) :=
    ((hP.div (Complex.continuous_ofReal.continuousOn.pow 11) hn).sub
      ((Complex.continuous_ofReal.comp_continuousOn ha).mul
        ((spectralHarmonicRepresentative_continuousOn ell R hR u.fst).mono hs))).div
          (Complex.continuous_ofReal.comp_continuousOn hw) hm
  have hf := (ae_restrict_iff' measurableSet_Icc).mp
    (spectralHarmonicRepresentative_ae ell R hR u.fst)
  apply spectralRadialRepresentative_hasDerivAt_local R l r hR hl hr
    (spectralHarmonicRadialForget ell R u.snd) _ hF _ x hx
  filter_upwards [hflux,hf] with t ht hf htmem
  have hft := hf (Ioo_subset_Icc_self (hs htmem))
  change spectralHarmonicDerivative ell R u.snd t = _
  apply (eq_div_iff (hm t htmem)).mpr
  have he : (w.density t : ℂ)*spectralHarmonicDerivative ell R u.snd t +
      (a.density t : ℂ)*spectralHarmonicRepresentative ell R hR u.fst t = P t/(t : ℂ)^11 := by
    apply (eq_div_iff (hn t htmem)).mpr
    simpa only [spectralSecondFlux,Complex.real_smul,← hft,mul_comm] using ht htmem
  linear_combination he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSecondClassicalFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weak flux equals the flux of the classical radial representative. -/

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralSecondDerivativeValue_continuousOn (ell : ℕ) (R l r : ℝ) (hR : 0 < R)
    (hl : 0 < l) (hr : r ≤ R) (w a : SpectralHarmonicWeight R)
    (u : SpectralHarmonicPair ell R) (P : ℝ → ℂ)
    (hw : ContinuousOn w.density (Ioo l r)) (ha : ContinuousOn a.density (Ioo l r))
    (hpos : ∀ x ∈ Ioo l r, 0 < w.density x) (hP : ContinuousOn P (Ioo l r)) :
    ContinuousOn (spectralSecondDerivativeValue ell R hR w a u P) (Ioo l r) := by
  have hs : Ioo l r ⊆ Ioo 0 R := fun t ht => ⟨hl.trans ht.1,ht.2.trans_le hr⟩
  exact ((hP.div (Complex.continuous_ofReal.continuousOn.pow 11)
    (fun t ht => pow_ne_zero _ (by exact_mod_cast (hl.trans ht.1).ne'))).sub
      ((Complex.continuous_ofReal.comp_continuousOn ha).mul
        ((spectralHarmonicRepresentative_continuousOn ell R hR u.fst).mono hs))).div
          (Complex.continuous_ofReal.comp_continuousOn hw)
          (fun t ht => by exact_mod_cast (hpos t ht).ne')

theorem spectralSecondClassicalFlux_eq (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (P : ℝ → ℂ)
    (x : ℝ) (hx : x ≠ 0) (hw : w.density x ≠ 0)
    (hd : HasDerivAt (spectralHarmonicRepresentative ell R hR u.snd)
      (spectralSecondDerivativeValue ell R hR w a u P x) x) :
    spectralSecondClassicalFlux ell R hR w a u x=P x := by
  unfold spectralSecondClassicalFlux
  rw [hd.deriv]
  dsimp only [spectralSecondDerivativeValue]
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hw' : (w.density x : ℂ) ≠ 0 := by exact_mod_cast hw
  field_simp
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSecondCorePower
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A limiting weak kernel is a regular harmonic power inside the constrained core. -/

open Set MeasureTheory Filter Topology
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralHarmonicCore_representative_zero (ell : ℕ) (R l : ℝ) (hR : 0 < R)
    (hlR : l ≤ R) (u : SpectralHarmonicPair ell R)
    (hu : u ∈ spectralHarmonicCoreSubspace ell R l) (x : ℝ) (hx : x ∈ Ioc 0 l) :
    spectralHarmonicRepresentative ell R hR u.fst x=0 := by
  rw [spectralHarmonicCore_mem] at hu
  change spectralRadialRepresentative R hR (spectralHarmonicRadialForget ell R u.fst) x=0
  rw [spectralRadialRepresentative,dite_eq_left hx.1]
  exact spectralRadialCore_point_zero_of_le R l x hR hx.1 hx.2 hlR _ hu

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralWeightExt
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The coefficient multiplier depends only on the density. -/

open MeasureTheory
namespace DefocusingNLS

theorem spectralRadialWeightMultiplier_eq_of_density (R : ℝ)
    (w v : SpectralHarmonicWeight R) (h : w.density=v.density) :
    spectralRadialWeightMultiplier R w=spectralRadialWeightMultiplier R v := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [spectralL2ComplexMultiplier_ae (radialPressureMeasure R) w.density
    w.radial_measurable w.bound w.radial_bound f,
    spectralL2ComplexMultiplier_ae (radialPressureMeasure R) v.density
      v.radial_measurable v.bound v.radial_bound f] with r hw hv
  dsimp only [spectralRadialWeightMultiplier]
  rw [hw,hv,h]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedCoreBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual matched-profile limiting pencil satisfies the regular core interface conditions. -/

open Set Filter Topology
open scoped SchwartzMap
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedFreeMass_core (z : ProfileMatchingBall) (r : ℝ)
    (hr : r ≤ radialShootingR (profileMatchingParameter z)) :
    radialMatchedFreeMassFunction z r=1 := by
  have hb := (radialShooting_geometry (profileMatchingParameter z)).2.2.2.1
  simp only [radialMatchedFreeMassFunction,radialMatchedFreeProfile,
    ite_eq_left (hr.trans hb),ite_eq_left hr,norm_one,one_pow]

theorem radialMatchedFreeMass_pos (z : ProfileMatchingBall) (r : ℝ) (hr : 0 ≤ r) :
    0 < radialMatchedFreeMassFunction z r :=
  sq_pos_of_pos (norm_pos_iff.mpr
    (radialMatchedFreeProfile_ne_zero (fun n => n) strictMono_id (fun _ => z) z
      tendsto_const_nhds r hr))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedWeakCoefficients
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Equality of the actual limiting operator and its density-based weak form. -/

namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedLimitWeakOperator_eq (ell : ℕ) (z : ProfileMatchingBall)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R)
    (hw : w.density=radialMatchedFreeMassFunction z)
    (ha : a.density=radialMatchedFreeTransportFunction z)
    (ζ : ℂ) (B : ℂ × ℂ →L[ℂ] ℂ × ℂ) :
    radialMatchedLimitWeakOperator ell z hc R hR ζ B=
      spectralLowerOrderOperator ell R hR (spectralRadialWeightMultiplier R w)
        (spectralRadialWeightMultiplier R a) 6 ζ B := by
  have hm := spectralRadialWeightMultiplier_eq_of_density R w
    (spectralContinuousCoefficient R (radialMatchedFreeMassFunction z) hc) hw
  have ht := spectralRadialWeightMultiplier_eq_of_density R a
    (spectralContinuousCoefficient R (radialMatchedFreeTransportFunction z)
      (continuous_const.mul (continuous_id.mul (continuous_radialAverage _ hc)))) ha
  change spectralLowerOrderOperator ell R hR _ _ 6 ζ B=_
  rw [← hm,← ht]


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedWeakForcedEquation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact coefficient identification also preserves the first-chain load. -/

namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedWeak_forced_equation (ell : ℕ) (z : ProfileMatchingBall)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R L : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R)
    (hw : w.density=radialMatchedFreeMassFunction z)
    (ha : a.density=radialMatchedFreeTransportFunction z)
    (F : SpectralHarmonicPair ell R) (ζ : ℂ) (B : ℂ × ℂ →L[ℂ] ℂ × ℂ) (u : SpectralHarmonicPair ell R)
    (he : ∀ v : spectralHarmonicCoreSubspace ell R L,
      spectralHarmonicPairComplexForm ell R w u v=
        inner ℂ (radialMatchedLimitWeakOperator ell z hc R hR ζ B
          (spectralHarmonicObservation ell R hR u)+F) v) :
    ∀ v : spectralHarmonicCoreSubspace ell R L,
      spectralHarmonicPairComplexForm ell R w u v=
        inner ℂ (spectralLowerOrderOperator ell R hR
          (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) 6 ζ B
          (spectralHarmonicObservation ell R hR u)+F) v := by
  intro v
  exact (he v).trans (congrArg
    (fun (K : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R) =>
      inner ℂ (K (spectralHarmonicObservation ell R hR u)+F) (v : SpectralHarmonicPair ell R))
    (radialMatchedLimitWeakOperator_eq ell z hc R hR w a hw ha ζ B))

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

theorem spectralSecondTest_chain_equation (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R)
    (Q A : SpectralRadialL2 R →L[ℂ] SpectralRadialL2 R) (c ζ : ℂ)
    (B B' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (z₀ z₁ : SpectralRadialObservationSpace R)
    (f : 𝓢(ℝ,ℂ))
    (he : spectralHarmonicPairComplexForm ell R w u (spectralSecondTest ell R f) =
      inner ℂ (spectralLowerOrderOperator ell R hR Q A c ζ B z₁ +
        spectralLowerOrderSlope ell R hR Q B' z₀) (spectralSecondTest ell R f)) :
    star (spectralHarmonicComplexForm ell R w u.snd (spectralHarmonicSmoothEmbedding ell R f)) =
      inner ℂ (spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f)) (Q z₁.1.2) -
      (c-ζ) * inner ℂ (spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f)) (Q z₁.1.1) -
      inner ℂ (spectralHarmonicDerivative ell R (spectralHarmonicSmoothEmbedding ell R f)) (A z₁.1.1) +
      star (f R) * (B z₁.2).2 +
      inner ℂ (spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f)) (Q z₀.1.1) +
      star (f R) * (B' z₀.2).2 := by
  have hs := congrArg star he
  rw [spectral_star_inner, inner_add_right, spectralLowerOrderOperator_inner,
    spectralLowerOrderSlope_inner] at hs
  change star (spectralHarmonicComplexForm ell R w u.fst 0 +
    spectralHarmonicComplexForm ell R w u.snd (spectralHarmonicSmoothEmbedding ell R f)) = _ at hs
  have hz : spectralHarmonicComplexForm ell R w u.fst 0 = 0 := by
    simp only [spectralHarmonicComplexForm, map_zero, inner_zero_right, add_zero]
  rw [hz, zero_add] at hs
  unfold spectralWeakPairing at hs
  rw [spectralSecondTest_values, spectralSecondTest_derivatives, spectralSecondTest_traces] at hs
  simpa only [inner_zero_left, zero_add, zero_sub, add_zero, RCLike.inner_apply',
    sub_eq_add_neg, mul_neg, neg_mul, zero_mul, star_zero, starRingEnd_apply,
    neg_neg, add_assoc] using hs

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
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRadialFluxIdentity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact conversion between the radial weak pairing and the ordinary
weighted-flux pairing, also when an inhomogeneous load is present. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralSecondFlux_pairing (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (f : 𝓢(ℝ,ℂ)) :
    (∫ r in (0 : ℝ)..R, star (deriv f r)*spectralSecondFlux ell R w a u r) +
      (∫ r in (0 : ℝ)..R, star (f r)*spectralSecondSource ell R w u c ζ r) =
      (∫ r, star (deriv f r)*(w.density r • spectralHarmonicDerivative ell R u.snd r)
        ∂radialPressureMeasure R) +
      (((ell : ℝ)*(ell+10) : ℝ) : ℂ)*
        (∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.snd r)
          ∂spectralAngularMeasure R) +
      (c-ζ)*(∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u.fst r)
        ∂radialPressureMeasure R) +
      (∫ r, star (deriv f r)*(a.density r • spectralHarmonicValue ell R u.fst r)
        ∂radialPressureMeasure R) := by
  let J₁ := fun r => star (deriv f r)*(w.density r • spectralHarmonicDerivative ell R u.snd r)
  let J₂ := fun r => star (deriv f r)*(a.density r • spectralHarmonicValue ell R u.fst r)
  let J₃ := fun r => star (f r)*(w.density r • spectralHarmonicValue ell R u.snd r)
  let J₄ := fun r => star (f r)*(w.density r • spectralHarmonicValue ell R u.fst r)
  let η : ℂ := (((ell : ℝ)*(ell+10) : ℝ) : ℂ)
  have hd (v : SpectralRadialL2 R) (b : SpectralHarmonicWeight R) :
      Integrable (fun r => star (deriv f r)*(b.density r • v r)) (radialPressureMeasure R) :=
    spectralWeightedTest_integrable _ _ b.radial_measurable b.bound b.radial_bound v
      (spectralHarmonicDerivative ell R (spectralHarmonicSmoothEmbedding ell R f))
      (deriv f) (spectralHarmonicDerivative_smooth_ae ell R f)
  have hv (v : SpectralRadialL2 R) :
      Integrable (fun r => star (f r)*(w.density r • v r)) (radialPressureMeasure R) :=
    spectralWeightedTest_integrable _ _ w.radial_measurable w.bound w.radial_bound v
      (spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f))
      f (spectralHarmonicValue_smooth_ae ell R f)
  have hi₁ : IntervalIntegrable (fun r => (r : ℂ)^11*J₁ r) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mpr
      (spectralRadial_integrableOn R J₁ (hd _ w))
  have hi₂ : IntervalIntegrable (fun r => (r : ℂ)^11*J₂ r) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mpr
      (spectralRadial_integrableOn R J₂ (hd _ a))
  have hi₄ : IntervalIntegrable (fun r => (r : ℂ)^11*J₄ r) volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mpr
      (spectralRadial_integrableOn R J₄ (hv _))
  have hi₃ : IntervalIntegrable (fun r => η*((r : ℂ)^9*J₃ r)) volume 0 R := by
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).mpr
      (spectralAngular_integrableOn R _ (spectralAngularTest_integrable ell R w u.snd f))
    convert hi using 1
    all_goals try with_reducible_and_instances rfl
    funext r
    dsimp only [η,J₃]
    ring
  have hflux : (∫ r in (0 : ℝ)..R, star (deriv f r)*spectralSecondFlux ell R w a u r)=
      (∫ r in (0 : ℝ)..R, (r : ℂ)^11*J₁ r)+
        ∫ r in (0 : ℝ)..R, (r : ℂ)^11*J₂ r := by
    rw [← intervalIntegral.integral_add hi₁ hi₂]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [spectralSecondFlux,J₁,J₂]
    ring
  have hsource : (∫ r in (0 : ℝ)..R, star (f r)*spectralSecondSource ell R w u c ζ r)=
      η*(∫ r in (0 : ℝ)..R, (r : ℂ)^9*J₃ r)+
        (c-ζ)*(∫ r in (0 : ℝ)..R, (r : ℂ)^11*J₄ r) := by
    rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hi₃ (hi₄.const_mul (c-ζ))]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only [spectralSecondSource,J₃,J₄,η]
    ring
  rw [hflux, hsource]
  change _ = (∫ r, J₁ r ∂radialPressureMeasure R) +
    η * (∫ r, J₃ r ∂spectralAngularMeasure R) +
    (c-ζ) * (∫ r, J₄ r ∂radialPressureMeasure R) +
    (∫ r, J₂ r ∂radialPressureMeasure R)
  rw [spectral_radial_complex_integral R hR.le,
    spectral_angular_complex_integral R hR.le,
    spectral_radial_complex_integral R hR.le,
    spectral_radial_complex_integral R hR.le]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralChainFluxBalance
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact weak first-chain equation has the expected inhomogeneous
weighted flux balance. -/

open MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralSecondTest_chain_balance (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (u₀ u₁ : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (B B' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (f : 𝓢(ℝ,ℂ)) (hfR : f R = 0)
    (he : spectralHarmonicPairComplexForm ell R w u₁ (spectralSecondTest ell R f) =
      inner ℂ (spectralLowerOrderOperator ell R hR
        (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ B
        (spectralHarmonicObservation ell R hR u₁) +
        spectralLowerOrderSlope ell R hR (spectralRadialWeightMultiplier R w) B'
          (spectralHarmonicObservation ell R hR u₀)) (spectralSecondTest ell R f)) :
    (∫ r, star (deriv f r)*(w.density r • spectralHarmonicDerivative ell R u₁.snd r)
      ∂radialPressureMeasure R) +
    (((ell : ℝ)*(ell+10) : ℝ) : ℂ)*
      (∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u₁.snd r)
        ∂spectralAngularMeasure R) +
    (c-ζ)*(∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u₁.fst r)
      ∂radialPressureMeasure R) +
    (∫ r, star (deriv f r)*(a.density r • spectralHarmonicValue ell R u₁.fst r)
      ∂radialPressureMeasure R) =
    ∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u₀.fst r)
      ∂radialPressureMeasure R := by
  have h := spectralSecondTest_chain_equation ell R hR w u₁
    (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a)
    c ζ B B' (spectralHarmonicObservation ell R hR u₀)
    (spectralHarmonicObservation ell R hR u₁) f he
  rw [spectralHarmonicScalar_pairing, spectralHarmonicObservation_coordinates ell R hR u₁,
    spectralHarmonicObservation_coordinates ell R hR u₀] at h
  have hv (v : SpectralRadialL2 R) :
      inner ℂ (spectralHarmonicValue ell R (spectralHarmonicSmoothEmbedding ell R f))
        (spectralRadialWeightMultiplier R w v) =
      ∫ r, star (f r)*(w.density r • v r) ∂radialPressureMeasure R :=
    spectralL2ComplexMultiplier_pairing_test _ _ _ _ _ _ _ _
      (spectralHarmonicValue_smooth_ae ell R f)
  have hd (v : SpectralRadialL2 R) :
      inner ℂ (spectralHarmonicDerivative ell R (spectralHarmonicSmoothEmbedding ell R f))
        (spectralRadialWeightMultiplier R a v) =
      ∫ r, star (deriv f r)*(a.density r • v r) ∂radialPressureMeasure R :=
    spectralL2ComplexMultiplier_pairing_test _ _ _ _ _ _ _ _
      (spectralHarmonicDerivative_smooth_ae ell R f)
  rw [hv (spectralHarmonicValue ell R u₁.snd)] at h
  rw [hv (spectralHarmonicValue ell R u₁.fst)] at h
  rw [hd (spectralHarmonicValue ell R u₁.fst)] at h
  rw [hv (spectralHarmonicValue ell R u₀.fst)] at h
  simp only [hfR, star_zero, zero_mul, add_zero] at h
  change _ =
    (∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u₁.snd r)
      ∂radialPressureMeasure R) -
    (c-ζ)*(∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u₁.fst r)
      ∂radialPressureMeasure R) -
    (∫ r, star (deriv f r)*(a.density r • spectralHarmonicValue ell R u₁.fst r)
      ∂radialPressureMeasure R) +
    (∫ r, star (f r)*(w.density r • spectralHarmonicValue ell R u₀.fst r)
      ∂radialPressureMeasure R) at h
  linear_combination h

theorem spectralSecondChain_flux_balance (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (u₀ u₁ : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (B B' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (f : 𝓢(ℝ,ℂ)) (hfR : f R = 0)
    (he : spectralHarmonicPairComplexForm ell R w u₁ (spectralSecondTest ell R f) =
      inner ℂ (spectralLowerOrderOperator ell R hR
        (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ B
        (spectralHarmonicObservation ell R hR u₁) +
        spectralLowerOrderSlope ell R hR (spectralRadialWeightMultiplier R w) B'
          (spectralHarmonicObservation ell R hR u₀)) (spectralSecondTest ell R f)) :
    (∫ r in (0 : ℝ)..R, star (deriv f r)*spectralSecondFlux ell R w a u₁ r) =
      -(∫ r in (0 : ℝ)..R, star (f r)*spectralSecondSource ell R w u₁ c ζ r) +
        (∫ r in (0 : ℝ)..R, (r : ℂ)^11 *
          (star (f r)*(w.density r • spectralHarmonicValue ell R u₀.fst r))) := by
  have h := spectralSecondFlux_pairing ell R hR w a u₁ c ζ f
  rw [spectralSecondTest_chain_balance ell R hR w a u₀ u₁ c ζ B B' f hfR he,
    spectral_radial_complex_integral R hR.le] at h
  linear_combination h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralForcedClassicalFlux
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Recovering a classical radial flux from its inhomogeneous weak equation.
This applies directly to the derivative load of a pencil chain. -/

open Set MeasureTheory
open scoped ContDiff
namespace DefocusingNLS

theorem spectralSecond_forced_classical (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (u : SpectralHarmonicPair ell R) (G : ℝ → ℂ)
    (hw : ContinuousOn w.density (Ioo 0 R)) (ha : ContinuousOn a.density (Ioo 0 R))
    (hpos : ∀ x ∈ Ioo 0 R, 0 < w.density x) (hG : ContinuousOn G (Ioo 0 R))
    (he : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 R →
        (∫ x, deriv φ x • spectralSecondFlux ell R w a u x) = -(∫ x, φ x • G x)) :
    DifferentiableOn ℝ (spectralHarmonicRepresentative ell R hR u.snd) (Ioo 0 R) ∧
      ContinuousOn (deriv (spectralHarmonicRepresentative ell R hR u.snd)) (Ioo 0 R) ∧
      ∀ x ∈ Ioo 0 R, HasDerivAt (spectralSecondClassicalFlux ell R hR w a u) (G x) x := by
  have hlocal (x : ℝ) (hx : x ∈ Ioo 0 R) :
      DifferentiableAt ℝ (spectralHarmonicRepresentative ell R hR u.snd) x ∧
      ContinuousAt (deriv (spectralHarmonicRepresentative ell R hR u.snd)) x ∧
      HasDerivAt (spectralSecondClassicalFlux ell R hR w a u)
        (G x) x := by
    let l := x/2
    let r := (x+R)/2
    have hl : 0 < l := by dsimp only [l] <;> linarith [hx.1]
    have hxl : l < x := by dsimp only [l] <;> linarith [hx.1]
    have hxr : x < r := by dsimp only [r] <;> linarith [hx.2]
    have hr : r < R := by dsimp only [r] <;> linarith [hx.2]
    have hs : Ioo l r ⊆ Ioo 0 R := fun t ht => ⟨hl.trans ht.1,ht.2.trans hr⟩
    obtain ⟨P,hP,hflux⟩ := spectralLocalFlux_primitive R l r hl (hxl.trans hxr) hr
      (spectralSecondFlux ell R w a u) G
      (spectralSecondFlux_locallyIntegrableOn ell R w a u hw ha) hG he
    have hPc : ContinuousOn P (Ioo l r) := fun t ht => (hP t ht).continuousAt.continuousWithinAt
    have hd (t : ℝ) (ht : t ∈ Ioo l r) := spectralSecondFlux_hasDerivAt ell R l r hR
      hl hr.le w a u P (hw.mono hs) (ha.mono hs) (fun s hs' => hpos s (hs hs')) hPc hflux t ht
    have heq (t : ℝ) (ht : t ∈ Ioo l r) :
        spectralSecondClassicalFlux ell R hR w a u t=P t :=
      spectralSecondClassicalFlux_eq ell R hR w a u P t (hl.trans ht.1).ne'
        (hpos t (hs ht)).ne' (hd t ht)
    refine ⟨(hd x ⟨hxl,hxr⟩).differentiableAt,?_,?_⟩
    · have hDc := spectralSecondDerivativeValue_continuousOn ell R l r hR hl hr.le
        w a u P (hw.mono hs) (ha.mono hs) (fun s hs' => hpos s (hs hs')) hPc
      exact (hDc.congr (fun t ht => (hd t ht).deriv)).continuousAt
        (Ioo_mem_nhds hxl hxr)
    · apply (hP x ⟨hxl,hxr⟩).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hxl hxr] with t ht
      exact heq t ht
  exact ⟨fun x hx => (hlocal x hx).1.differentiableWithinAt,
    fun x hx => (hlocal x hx).2.1.continuousWithinAt,fun x hx => (hlocal x hx).2.2⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralChainFluxPrimitive
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weak first-chain load has a continuous radial source and therefore
produces classical fluxes across the core interface. -/

open Set MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
namespace DefocusingNLS

theorem spectralCompactTest_integrable (R : ℝ) (φ : ℝ → ℝ)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hS : tsupport φ ⊆ Ioo 0 R)
    (G : ℝ → ℂ) (hG : ContinuousOn G (Ioo 0 R)) :
    Integrable (fun (x : ℝ) => φ x • G x) := by
  have hi : IntegrableOn (fun (x : ℝ) => φ x • G x) (tsupport φ) :=
    (hφ.continuousOn.smul (hG.mono hS)).integrableOn_compact hc
  have he : (tsupport φ).indicator (fun (x : ℝ) => φ x • G x) = (fun (x : ℝ) => φ x • G x) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, zero_smul]
  rw [← he]
  exact (integrable_indicator_iff hc.isClosed.measurableSet).mpr hi

theorem spectralSecondChainSource_continuousOn (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w : SpectralHarmonicWeight R) (u₀ u₁ : SpectralHarmonicPair ell R)
    (c ζ : ℂ) (hw : ContinuousOn w.density (Ioo 0 R)) :
    ContinuousOn (spectralSecondChainSource ell R hR w u₀ u₁ c ζ) (Ioo 0 R) :=
  (spectralSecondContinuousSource_continuousOn ell R hR w u₁ c ζ hw).sub
    ((Complex.continuous_ofReal.continuousOn.pow 11).mul
      (hw.smul (spectralHarmonicRepresentative_continuousOn ell R hR u₀.fst)))

theorem spectralSecondChain_weak_flux (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (u₀ u₁ : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (B B' : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hw : ContinuousOn w.density (Ioo 0 R))
    (he : ∀ f : 𝓢(ℝ,ℂ),
      spectralHarmonicPairComplexForm ell R w u₁ (spectralSecondTest ell R f) =
      inner ℂ (spectralLowerOrderOperator ell R hR
        (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ B
        (spectralHarmonicObservation ell R hR u₁) +
        spectralLowerOrderSlope ell R hR (spectralRadialWeightMultiplier R w) B'
          (spectralHarmonicObservation ell R hR u₀)) (spectralSecondTest ell R f))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo 0 R) :
    (∫ x, deriv φ x • spectralSecondFlux ell R w a u₁ x) =
      -(∫ x, φ x • spectralSecondChainSource ell R hR w u₀ u₁ c ζ x) := by
  let f := spectralRealSchwartzTest φ hφ hφc
  have hφR : φ R = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => (lt_irrefl R) (hφs h).2)
  have hfR : f R = 0 := by simp only [f, spectralRealSchwartzTest_apply, hφR, Complex.ofReal_zero]
  have hb := spectralSecondChain_flux_balance ell R hR w a u₀ u₁ c ζ B B' f hfR (he f)
  simp only [f, spectralRealSchwartzTest_deriv, spectralRealSchwartzTest_apply,
    Complex.star_def, Complex.conj_ofReal] at hb
  have hreorder : (fun (x : ℝ) => (x : ℂ)^11 * ((φ x : ℂ) *
      (w.density x • spectralHarmonicValue ell R u₀.fst x))) =
      (fun (x : ℝ) => φ x • ((x : ℂ)^11 *
        (w.density x • spectralHarmonicValue ell R u₀.fst x))) := by
    funext x
    simp only [Complex.real_smul]
    ring
  rw [hreorder] at hb
  simp only [← Complex.real_smul] at hb
  rw [spectralCompactTest_integral R (deriv φ) _ (tsupport_deriv_subset.trans hφs),
    spectralCompactTest_integral R φ _ hφs, spectralCompactTest_integral R φ _ hφs] at hb
  have hsrc : (∫ x, φ x • spectralSecondSource ell R w u₁ c ζ x) =
      ∫ x, φ x • spectralSecondContinuousSource ell R hR w u₁ c ζ x := by
    apply integral_congr_ae
    have hae := (ae_restrict_iff' measurableSet_Icc).mp (spectralSecondSource_ae ell R hR w u₁ c ζ)
    filter_upwards [hae] with x hx
    by_cases hm : x ∈ Icc (0 : ℝ) R
    · rw [hx hm]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hm (Ioo_subset_Icc_self (hφs h)))]
      simp only [zero_smul]
  have hforce : (∫ x, φ x • ((x : ℂ)^11 *
      (w.density x • spectralHarmonicValue ell R u₀.fst x))) =
      ∫ x, φ x • ((x : ℂ)^11 *
        (w.density x • spectralHarmonicRepresentative ell R hR u₀.fst x)) := by
    apply integral_congr_ae
    have hae := (ae_restrict_iff' measurableSet_Icc).mp
      (spectralHarmonicRepresentative_ae ell R hR u₀.fst)
    filter_upwards [hae] with x hx
    by_cases hm : x ∈ Icc (0 : ℝ) R
    · rw [hx hm]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hm (Ioo_subset_Icc_self (hφs h)))]
      simp only [zero_smul]
  rw [hsrc, hforce] at hb
  have hSc := spectralSecondContinuousSource_continuousOn ell R hR w u₁ c ζ hw
  have hFc : ContinuousOn (fun (x : ℝ) => (x : ℂ)^11 *
      (w.density x • spectralHarmonicRepresentative ell R hR u₀.fst x)) (Ioo 0 R) :=
    (Complex.continuous_ofReal.continuousOn.pow 11).mul
    (hw.smul (spectralHarmonicRepresentative_continuousOn ell R hR u₀.fst))
  have hiS := spectralCompactTest_integrable R φ hφ.continuous hφc hφs _ hSc
  have hiF := spectralCompactTest_integrable R φ hφ.continuous hφc hφs _ hFc
  have hsplit : (fun (x : ℝ) => φ x • spectralSecondChainSource ell R hR w u₀ u₁ c ζ x) =
      (fun (x : ℝ) => φ x • spectralSecondContinuousSource ell R hR w u₁ c ζ x) -
      (fun (x : ℝ) => φ x • ((x : ℂ)^11 *
        (w.density x • spectralHarmonicRepresentative ell R hR u₀.fst x))) := by
    funext x
    exact smul_sub _ _ _
  rw [hsplit]
  change (∫ x, deriv φ x • spectralSecondFlux ell R w a u₁ x) =
    -(∫ x, φ x • spectralSecondContinuousSource ell R hR w u₁ c ζ x -
      φ x • ((x : ℂ)^11 * (w.density x • spectralHarmonicRepresentative ell R hR u₀.fst x)))
  rw [integral_sub hiS hiF]
  linear_combination hb

theorem spectralSecondChain_classical (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (u₀ u₁ : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (B B' : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hw : ContinuousOn w.density (Ioo 0 R)) (ha : ContinuousOn a.density (Ioo 0 R))
    (hpos : ∀ x ∈ Ioo 0 R, 0 < w.density x)
    (he : ∀ f : 𝓢(ℝ,ℂ),
      spectralHarmonicPairComplexForm ell R w u₁ (spectralSecondTest ell R f) =
      inner ℂ (spectralLowerOrderOperator ell R hR
        (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ B
        (spectralHarmonicObservation ell R hR u₁) +
        spectralLowerOrderSlope ell R hR (spectralRadialWeightMultiplier R w) B'
          (spectralHarmonicObservation ell R hR u₀)) (spectralSecondTest ell R f)) :
    DifferentiableOn ℝ (spectralHarmonicRepresentative ell R hR u₁.snd) (Ioo 0 R) ∧
      ContinuousOn (deriv (spectralHarmonicRepresentative ell R hR u₁.snd)) (Ioo 0 R) ∧
      ∀ x ∈ Ioo 0 R, HasDerivAt (spectralSecondClassicalFlux ell R hR w a u₁)
        (spectralSecondChainSource ell R hR w u₀ u₁ c ζ x) x := by
  exact spectralSecond_forced_classical ell R hR w a u₁ _ hw ha hpos
    (spectralSecondChainSource_continuousOn ell R hR w u₀ u₁ c ζ hw)
    (spectralSecondChain_weak_flux ell R hR w a u₀ u₁ c ζ B B' hw he)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedWeakChainCore
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Core information for the same weak vector used in exterior propagation. -/

open Set
open scoped SchwartzMap
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedWeak_chain_core_oai (ell : ℕ) (z : ProfileMatchingBall)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ)
    (hLR : radialShootingR (profileMatchingParameter z) < R)
    (w : SpectralHarmonicWeight R) (hw : w.density=radialMatchedFreeMassFunction z)
    (ζ : ℂ) (B B' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (u₀ u : SpectralHarmonicPair ell R)
    (hu₀ : u₀ ∈ spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)))
    (hu : u ∈ spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)))
    (he : ∀ v : spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)),
      spectralHarmonicPairComplexForm ell R w u v=
        inner ℂ (radialMatchedLimitWeakOperator ell z hc R
          ((radialMatchedCore_radius_pos z).trans hLR) ζ B
          (spectralHarmonicObservation ell R ((radialMatchedCore_radius_pos z).trans hLR) u) +
          spectralLowerOrderSlope ell R ((radialMatchedCore_radius_pos z).trans hLR)
            (spectralRadialWeightMultiplier R w) B'
            (spectralHarmonicObservation ell R ((radialMatchedCore_radius_pos z).trans hLR) u₀)) v) :
    let hR := (radialMatchedCore_radius_pos z).trans hLR
    (∀ r ∈ Ioc 0 (radialShootingR (profileMatchingParameter z)),
      spectralHarmonicRepresentative ell R hR u.fst r=0) ∧
    ContinuousOn (deriv (spectralHarmonicRepresentative ell R hR u.snd)) (Ioo 0 R) ∧
    ∃ C : ℂ, (∀ r ∈ Ioc 0 (radialShootingR (profileMatchingParameter z)),
      spectralHarmonicRepresentative ell R hR u.snd r=C*(r : ℂ)^ell) ∧
      deriv (spectralHarmonicRepresentative ell R hR u.snd)
        (radialShootingR (profileMatchingParameter z))=
        (ell : ℂ)*spectralHarmonicRepresentative ell R hR u.snd
          (radialShootingR (profileMatchingParameter z))/
          (radialShootingR (profileMatchingParameter z) : ℂ) := by
  dsimp only
  let L := radialShootingR (profileMatchingParameter z)
  let hR := (radialMatchedCore_radius_pos z).trans hLR
  let a := spectralContinuousCoefficient R (radialMatchedFreeTransportFunction z)
    (continuous_const.mul (continuous_id.mul (continuous_radialAverage _ hc)))
  let F : SpectralHarmonicPair ell R := spectralLowerOrderSlope ell R hR
    (spectralRadialWeightMultiplier R w) B' (spectralHarmonicObservation ell R hR u₀)
  have heF : ∀ v : spectralHarmonicCoreSubspace ell R L,
      spectralHarmonicPairComplexForm ell R w u v =
        inner ℂ (radialMatchedLimitWeakOperator ell z hc R hR ζ B
          (spectralHarmonicObservation ell R hR u)+F) v := by
    simpa only [F,L,hR] using he
  have heq := radialMatchedWeak_forced_equation ell z hc R L hR w a hw rfl F ζ B u heF
  have he' := fun (f : 𝓢(ℝ,ℂ)) => heq ⟨spectralSecondTest ell R f,spectralSecondTest_core ell R L f⟩
  have hwc : ContinuousOn w.density (Ioo 0 R) := by rw [hw]; exact hc.continuousOn
  have hac : ContinuousOn a.density (Ioo 0 R) :=
    (continuous_const.mul (continuous_id.mul (continuous_radialAverage _ hc))).continuousOn
  have hp (r : ℝ) (hr : r ∈ Ioo 0 R) : 0 < w.density r := by
    rw [hw]
    exact radialMatchedFreeMass_pos z r hr.1.le
  have hc0 (r : ℝ) (hr : r ∈ Ioc 0 L) : w.density r=1 := by
    rw [hw]
    exact radialMatchedFreeMass_core z r hr.2
  exact ⟨(fun r hr => spectralHarmonicCore_representative_zero ell R L hR hLR.le u hu r hr),
    (spectralSecondChain_classical ell R hR w a u₀ u 6 ζ B B' hwc hac hp he').2.1,
    spectralSecondChain_core_power ell R L hR (radialMatchedCore_radius_pos z) hLR w a u₀ u
      6 ζ B B' hu₀ hu hwc hac hp hc0 he'⟩

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.radialMatchedWeak_chain_core_oai := @OAI.DefocusingNLS.radialMatchedWeak_chain_core_oai
